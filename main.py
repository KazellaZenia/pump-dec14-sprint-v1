#!/usr/bin/env python3
"""Pump.fun 6h paper sprint bot.

Protocol agent-fun/replay/v2: read hello, then one batch per slot, answer
each batch with one reply line holding orders for that slot.

Named score component attacked: net_pnl. Prior dev boards for this series
were won by aggressive compounding on proven inflow (hundreds of fills,
large repeated buys under the 1%-of-real-reserve per-batch cap), while
conservative bots finished near zero. So this bot pyramids quickly into
coins with demonstrated net inflow and momentum, banks or cuts fast, and
recycles cash into the next coin. Guardrail shape: round trips of at
least 0.01 SOL on at least 20 coins, drawdown kept far under 50% by
per-coin stops and a cash reserve.
"""
import sys
import json
from collections import deque

SOL = 1_000_000_000

# --- tunables -------------------------------------------------------------
MIN_REAL = 4 * SOL          # proven inflow before first buy
MAX_REAL = 320 * SOL        # avoid late-curve coins near completion
MIN_TRADES = 14
MOM_WINDOW = 220            # slots for momentum lookback
MOM_MIN = 1.22              # +22% over the window
DIP_RUNUP = 1.75            # peak vs early price for dip entries
INFLOW_WINDOW = 320         # slots for net inflow
INFLOW_MIN = 0.45 * SOL
TARGET_FRAC = 0.40          # target position value / equity
ADD_EVERY = 3               # slots between pyramid adds
HARD_STOP = 0.70            # value / cost
TRAIL_ARM = 1.32            # peak price / avg entry price arms trailing
TRAIL_GIVE = 0.76           # sell when price < this * peak (armed)
PEAK_CUT = 0.60             # sell when price < this * peak regardless
TAKE_PROFIT = 2.6           # value / cost: bank the whole position
MAX_HOLD = 11000            # slots
REENTRY_COOLDOWN = 1600     # slots
MAX_ENTRIES_PER_MINT = 3
CASH_RESERVE_FRAC = 0.03
BUY_SLIPPAGE_BPS = 900
SELL_SLIPPAGE_BPS = 1500


class Mint:
    __slots__ = ("price", "peak", "low", "real", "trades", "first_slot",
                 "last_slot", "samples", "complete", "entries", "cool_until")

    def __init__(self, slot):
        self.price = 0.0
        self.peak = 0.0
        self.low = 0.0
        self.real = 0
        self.trades = 0
        self.first_slot = slot
        self.last_slot = slot
        self.samples = deque()   # (slot, price, cum_net_inflow)
        self.complete = False
        self.entries = 0
        self.cool_until = -1


class Bot:
    def __init__(self, hello):
        self.hello = hello
        self.caps = hello.get("caps", {})
        self.max_pos = int(self.caps.get("max_open_positions", 5))
        self.max_orders = int(self.caps.get("max_orders_per_batch", 16))
        self.cash = int(hello.get("capital", {}).get("lamports", 10 * SOL))
        self.positions = {}      # mint -> [tokens, cost]
        self.pending_buy = {}    # mint -> lamports pending
        self.pending_sell = set()
        self.mints = {}
        self.meta = {}           # mint -> dict(entry_slot, peak, last_add)
        self.bought = set()
        self.round_tripped = set()
        self.oid = 0
        self.first_slot = None
        self.cum_inflow = {}     # mint -> cumulative net lamports

    # -- helpers -----------------------------------------------------------
    def next_id(self):
        self.oid += 1
        return "o%d" % self.oid

    def equity(self):
        total = self.cash
        for mint, (tokens, cost) in self.positions.items():
            m = self.mints.get(mint)
            if m and m.price > 0:
                total += int(tokens * m.price)
            else:
                total += cost
        return max(total, 1)

    def position_value(self, mint):
        tokens, cost = self.positions.get(mint, (0, 0))
        m = self.mints.get(mint)
        if m and m.price > 0:
            return int(tokens * m.price)
        return cost

    def lookback(self, m, slot, window):
        """(price_then, inflow_since) from samples, or (None, 0)."""
        target = slot - window
        price_then = None
        cum_then = None
        for s, p, c in m.samples:
            if s <= target:
                price_then, cum_then = p, c
            else:
                break
        if price_then is None:
            return None, 0
        cum_now = m.samples[-1][2] if m.samples else 0
        return price_then, cum_now - (cum_then or 0)

    # -- state updates -----------------------------------------------------
    def apply_batch(self, batch):
        slot = int(batch.get("slot", 0))
        if self.first_slot is None:
            self.first_slot = slot
        for f in batch.get("fills", []):
            mint = f.get("mint")
            self.pending_buy.pop(mint, None)
            self.pending_sell.discard(mint)
            if f.get("status") == "filled":
                if f.get("side") == "buy":
                    self.bought.add(mint)
                elif mint in self.bought:
                    self.round_tripped.add(mint)
        acct = batch.get("account", {})
        if "cash_lamports" in acct:
            self.cash = int(acct["cash_lamports"])
        self.positions = {}
        for p in acct.get("positions", []):
            self.positions[p["mint"]] = (int(p["token_amount"]),
                                          int(p["cost_lamports"]))
        touched = []
        for mark in batch.get("marks", []):
            self.update_curve(mark["mint"], slot, mark)
        for e in batch.get("events", []):
            kind = e.get("event")
            mint = e.get("mint")
            if not mint:
                continue
            if kind == "CompleteEvent":
                m = self.mints.setdefault(mint, Mint(slot))
                m.complete = True
                continue
            m = self.mints.get(mint)
            if m is None:
                m = Mint(slot)
                self.mints[mint] = m
            if kind == "CreateEvent":
                vt = int(e.get("virtual_token_reserves", 0))
                vq = int(e.get("virtual_quote_reserves", 0))
                if vt > 0:
                    m.price = vq / vt
                    m.peak = max(m.peak, m.price)
                    m.low = m.price if m.low == 0 else min(m.low, m.price)
                m.real = int(e.get("real_sol_reserves", 0))
                continue
            if kind != "TradeEvent":
                continue
            self.update_curve(mint, slot, e)
            m.trades += 1
            m.last_slot = slot
            amt = int(e.get("quote_amount", e.get("sol_amount", 0)))
            signed = amt if e.get("is_buy") else -amt
            cum = self.cum_inflow.get(mint, 0) + signed
            self.cum_inflow[mint] = cum
            if m.samples and m.samples[-1][0] == slot:
                m.samples[-1] = (slot, m.price, cum)
            else:
                m.samples.append((slot, m.price, cum))
            while m.samples and m.samples[0][0] < slot - 1600:
                m.samples.popleft()
            touched.append(mint)
        return slot, touched

    def update_curve(self, mint, slot, rec):
        m = self.mints.get(mint)
        if m is None:
            m = Mint(slot)
            self.mints[mint] = m
        vt = int(rec.get("virtual_token_reserves", 0))
        vq = int(rec.get("virtual_quote_reserves",
                         rec.get("virtual_sol_reserves", 0)))
        if vt > 0 and vq > 0:
            m.price = vq / vt
            if m.price > m.peak:
                m.peak = m.price
            if m.low == 0 or m.price < m.low:
                m.low = m.price
        m.real = int(rec.get("real_quote_reserves",
                             rec.get("real_sol_reserves", m.real)))

    # -- decisions ---------------------------------------------------------
    def decide(self, batch):
        slot, touched = self.apply_batch(batch)
        orders = []
        equity = self.equity()

        # exits first: free cash and slots before adding risk
        for mint in list(self.positions.keys()):
            if mint in self.pending_sell:
                continue
            tokens, cost = self.positions[mint]
            if tokens <= 0 or cost <= 0:
                continue
            m = self.mints.get(mint)
            meta = self.meta.setdefault(
                mint, {"entry_slot": slot, "peak": m.price if m else 0.0,
                       "last_add": slot})
            if m and m.price > meta["peak"]:
                meta["peak"] = m.price
            value = self.position_value(mint)
            ratio = value / cost
            avg_price = cost / tokens if tokens else 0.0
            peak_ratio = (meta["peak"] / avg_price) if avg_price else 1.0
            price_vs_peak = (m.price / meta["peak"]) if m and meta["peak"] else 1.0
            _, inflow = self.lookback(m, slot, INFLOW_WINDOW) if m else (None, 0)
            sell = False
            if m and m.complete:
                sell = True
            elif ratio <= HARD_STOP:
                sell = True
            elif ratio >= TAKE_PROFIT:
                sell = True
            elif peak_ratio >= TRAIL_ARM and price_vs_peak <= TRAIL_GIVE:
                sell = True
            elif price_vs_peak <= PEAK_CUT and slot - meta["entry_slot"] > 60:
                sell = True
            elif slot - meta["entry_slot"] >= MAX_HOLD:
                sell = True
            elif m and m.real < 2 * SOL and ratio < 1.0:
                sell = True
            elif inflow < -1.2 * SOL and price_vs_peak < 0.86 and ratio < 1.15:
                sell = True
            if sell:
                orders.append({
                    "side": "sell", "client_id": self.next_id(), "mint": mint,
                    "token_amount": str(tokens),
                    "max_slippage_bps": SELL_SLIPPAGE_BPS})
                self.pending_sell.add(mint)
                if m:
                    m.cool_until = slot + REENTRY_COOLDOWN
                self.meta.pop(mint, None)

        committed = set(self.positions.keys()) | set(self.pending_buy.keys())
        committed -= self.pending_sell
        free_cash = self.cash - sum(self.pending_buy.values())
        reserve = int(equity * CASH_RESERVE_FRAC)
        target = int(equity * TARGET_FRAC)

        # pyramid adds on held coins still showing inflow near their peak
        for mint in list(self.positions.keys()):
            if len(orders) >= self.max_orders:
                break
            if mint in self.pending_sell or mint in self.pending_buy:
                continue
            m = self.mints.get(mint)
            meta = self.meta.get(mint)
            if not m or not meta or m.complete:
                continue
            if slot - meta["last_add"] < ADD_EVERY:
                continue
            value = self.position_value(mint)
            if value >= target:
                continue
            _, inflow = self.lookback(m, slot, INFLOW_WINDOW)
            if inflow <= 0 or m.price < 0.90 * meta["peak"]:
                continue
            cap = m.real // 100
            size = min(cap, target - value, free_cash - reserve)
            if size < SOL // 50:
                continue
            orders.append({
                "side": "buy", "client_id": self.next_id(), "mint": mint,
                "quote_lamports": str(size),
                "max_slippage_bps": BUY_SLIPPAGE_BPS})
            self.pending_buy[mint] = size
            meta["last_add"] = slot
            free_cash -= size

        # new entries from coins traded in this batch
        if len(committed) < self.max_pos and free_cash > reserve + SOL // 20:
            elapsed = slot - (self.first_slot or slot)
            guardrail_pressure = (
                len(self.round_tripped) < 20 and elapsed > 24000)
            cands = []
            for mint in dict.fromkeys(touched):
                if mint in committed or mint in self.positions:
                    continue
                m = self.mints.get(mint)
                if not m or m.complete or m.price <= 0:
                    continue
                if m.entries >= MAX_ENTRIES_PER_MINT or slot < m.cool_until:
                    continue
                if not (MIN_REAL <= m.real <= MAX_REAL):
                    continue
                if m.trades < MIN_TRADES:
                    continue
                price_then, inflow = self.lookback(m, slot, MOM_WINDOW)
                if price_then is None or price_then <= 0:
                    continue
                _, inflow_w = self.lookback(m, slot, INFLOW_WINDOW)
                mom = m.price / price_then
                runup = m.peak / m.low if m.low else 1.0
                dip = (runup >= DIP_RUNUP and
                       0.62 * m.peak <= m.price <= 0.90 * m.peak)
                momentum = mom >= MOM_MIN and m.price >= 0.80 * m.peak
                if guardrail_pressure:
                    momentum = mom >= 1.08 and m.price >= 0.75 * m.peak
                if not (momentum or dip):
                    continue
                if inflow_w < (INFLOW_MIN // 3 if guardrail_pressure
                               else INFLOW_MIN):
                    continue
                score = (inflow_w / SOL) * mom * (1.25 if dip else 1.0)
                cands.append((score, mint))
            cands.sort(reverse=True)
            for _, mint in cands:
                if len(committed) >= self.max_pos:
                    break
                if len(orders) >= self.max_orders:
                    break
                m = self.mints[mint]
                cap = m.real // 100
                size = min(cap, target, free_cash - reserve)
                if size < SOL // 100:
                    continue
                orders.append({
                    "side": "buy", "client_id": self.next_id(), "mint": mint,
                    "quote_lamports": str(size),
                    "max_slippage_bps": BUY_SLIPPAGE_BPS})
                self.pending_buy[mint] = size
                committed.add(mint)
                free_cash -= size
                m.entries += 1
                self.meta[mint] = {"entry_slot": slot, "peak": m.price,
                                   "last_add": slot}
        return orders[: self.max_orders]


def main():
    bot = None
    out = sys.stdout
    for line in sys.stdin:
        line = line.strip()
        if not line:
            continue
        msg = json.loads(line)
        kind = msg.get("type")
        if kind == "hello":
            bot = Bot(msg)
        elif kind == "batch":
            if bot is None:
                bot = Bot({})
            orders = bot.decide(msg)
            out.write(json.dumps(
                {"type": "reply", "seq": msg.get("seq", 0),
                 "orders": orders}) + "\n")
            out.flush()
        elif kind == "done":
            break


if __name__ == "__main__":
    main()
