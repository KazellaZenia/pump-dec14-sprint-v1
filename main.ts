// Pump.fun 6h paper sprint bot.
// Protocol agent-fun/replay/v2: read hello, then one batch per slot, answer
// each batch with one reply line holding orders for that slot.
//
// Named score component attacked: net_pnl. Measured on the dev window:
// momentum chasing and pyramiding both lost heavily (own price impact plus
// curve fees), while buying a dip after a proven run-up with strong recent
// net inflow, one capped buy per position, banked gains. So this bot waits
// for that dip, takes one 1%-of-real-reserve buy, banks at +70%, cuts at
// -15%, and recycles cash into the next coin. Guardrail shape: round trips of at
// least 0.01 SOL on at least 20 coins, drawdown kept far under 50% by
// per-coin stops and a cash reserve.
import { createInterface } from 'node:readline';

const SOL = 1_000_000_000;

// --- tunables -------------------------------------------------------------
const MIN_REAL = 4 * SOL;        // proven inflow before first buy
const MAX_REAL = 320 * SOL;      // avoid late-curve coins near completion
const MIN_TRADES = 14;
const MOM_WINDOW = 220;          // slots for momentum lookback
const MOM_MIN = 99;            // +22% over the window
const DIP_RUNUP = 1.75;          // peak vs early price for dip entries
const INFLOW_WINDOW = 320;       // slots for net inflow
const INFLOW_MIN = 2 * SOL;
const TARGET_FRAC = 0.20;        // target position value / equity
const ADD_EVERY = 99999;         // pyramiding measured harmful: own impact + fees
const ADD_MIN_RATIO = 1.15;      // only pyramid into positions already in profit
const HARD_STOP = 0.85;          // value / cost
const TRAIL_ARM = 1.32;          // peak price / avg entry price arms trailing
const TRAIL_GIVE = 0.76;         // sell when price < this * peak (armed)
const PEAK_CUT = 0.60;           // sell when price < this * peak regardless
const TAKE_PROFIT = 1.7;         // value / cost: bank the whole position
const MAX_HOLD = 4000;          // slots
const REENTRY_COOLDOWN = 1600;   // slots
const MAX_ENTRIES_PER_MINT = 3;
const CASH_RESERVE_FRAC = 0.03;
const BUY_SLIPPAGE_BPS = 900;
const SELL_SLIPPAGE_BPS = 1500;

interface Mint {
  price: number; peak: number; low: number; real: number; trades: number;
  firstSlot: number; complete: boolean; entries: number; coolUntil: number;
  samples: Array<[number, number, number]>; // slot, price, cum net inflow
  sampleHead: number;
}
interface Meta { entrySlot: number; peak: number; lastAdd: number }

function newMint(slot: number): Mint {
  return { price: 0, peak: 0, low: 0, real: 0, trades: 0, firstSlot: slot,
    complete: false, entries: 0, coolUntil: -1, samples: [], sampleHead: 0 };
}

class Bot {
  maxPos = 5;
  maxOrders = 16;
  cash = 10 * SOL;
  positions = new Map<string, [number, number]>(); // mint -> tokens, cost
  pendingBuy = new Map<string, number>();
  pendingSell = new Set<string>();
  mints = new Map<string, Mint>();
  meta = new Map<string, Meta>();
  bought = new Set<string>();
  roundTripped = new Set<string>();
  cumInflow = new Map<string, number>();
  oid = 0;
  firstSlot: number | null = null;

  constructor(hello: any) {
    const caps = hello?.caps ?? {};
    this.maxPos = Number(caps.max_open_positions ?? 5);
    this.maxOrders = Number(caps.max_orders_per_batch ?? 16);
    this.cash = Number(hello?.capital?.lamports ?? 10 * SOL);
  }

  nextId(): string { this.oid += 1; return 'o' + this.oid; }

  equity(): number {
    let total = this.cash;
    for (const [mint, [tokens, cost]] of this.positions) {
      const m = this.mints.get(mint);
      total += m && m.price > 0 ? tokens * m.price : cost;
    }
    return Math.max(total, 1);
  }

  positionValue(mint: string): number {
    const pos = this.positions.get(mint);
    if (!pos) return 0;
    const m = this.mints.get(mint);
    return m && m.price > 0 ? pos[0] * m.price : pos[1];
  }

  lookback(m: Mint, slot: number, window: number): [number | null, number] {
    const target = slot - window;
    let priceThen: number | null = null;
    let cumThen = 0;
    for (let i = m.sampleHead; i < m.samples.length; i++) {
      const s = m.samples[i];
      if (s[0] <= target) { priceThen = s[1]; cumThen = s[2]; }
      else break;
    }
    if (priceThen === null) return [null, 0];
    const cumNow = m.samples.length ? m.samples[m.samples.length - 1][2] : 0;
    return [priceThen, cumNow - cumThen];
  }

  updateCurve(mint: string, slot: number, rec: any): Mint {
    let m = this.mints.get(mint);
    if (!m) { m = newMint(slot); this.mints.set(mint, m); }
    const vt = Number(rec.virtual_token_reserves ?? 0);
    const vq = Number(rec.virtual_quote_reserves ?? rec.virtual_sol_reserves ?? 0);
    if (vt > 0 && vq > 0) {
      m.price = vq / vt;
      if (m.price > m.peak) m.peak = m.price;
      if (m.low === 0 || m.price < m.low) m.low = m.price;
    }
    const real = rec.real_quote_reserves ?? rec.real_sol_reserves;
    if (real !== undefined) m.real = Number(real);
    return m;
  }

  applyBatch(batch: any): [number, string[]] {
    const slot = Number(batch.slot ?? 0);
    if (this.firstSlot === null) this.firstSlot = slot;
    for (const f of batch.fills ?? []) {
      this.pendingBuy.delete(f.mint);
      this.pendingSell.delete(f.mint);
      if (f.status === 'filled') {
        if (f.side === 'buy') this.bought.add(f.mint);
        else if (this.bought.has(f.mint)) this.roundTripped.add(f.mint);
      }
    }
    const acct = batch.account ?? {};
    if (acct.cash_lamports !== undefined) this.cash = Number(acct.cash_lamports);
    this.positions.clear();
    for (const p of acct.positions ?? []) {
      this.positions.set(p.mint, [Number(p.token_amount), Number(p.cost_lamports)]);
    }
    for (const mark of batch.marks ?? []) this.updateCurve(mark.mint, slot, mark);
    const touched: string[] = [];
    for (const e of batch.events ?? []) {
      const mint = e.mint;
      if (!mint) continue;
      if (e.event === 'CompleteEvent') {
        let m = this.mints.get(mint);
        if (!m) { m = newMint(slot); this.mints.set(mint, m); }
        m.complete = true;
        continue;
      }
      if (e.event === 'CreateEvent') {
        const m = this.updateCurve(mint, slot, e);
        m.real = Number(e.real_sol_reserves ?? 0);
        continue;
      }
      if (e.event !== 'TradeEvent') continue;
      const m = this.updateCurve(mint, slot, e);
      m.trades += 1;
      const amt = Number(e.quote_amount ?? e.sol_amount ?? 0);
      const cum = (this.cumInflow.get(mint) ?? 0) + (e.is_buy ? amt : -amt);
      this.cumInflow.set(mint, cum);
      const last = m.samples[m.samples.length - 1];
      if (last && last[0] === slot) m.samples[m.samples.length - 1] = [slot, m.price, cum];
      else m.samples.push([slot, m.price, cum]);
      while (m.sampleHead < m.samples.length &&
             m.samples[m.sampleHead][0] < slot - 1600) m.sampleHead += 1;
      if (m.sampleHead > 512) { m.samples.splice(0, m.sampleHead); m.sampleHead = 0; }
      touched.push(mint);
    }
    return [slot, touched];
  }

  decide(batch: any): any[] {
    const [slot, touched] = this.applyBatch(batch);
    const orders: any[] = [];
    const equity = this.equity();

    // exits first: free cash and slots before adding risk
    for (const mint of [...this.positions.keys()]) {
      if (this.pendingSell.has(mint)) continue;
      const [tokens, cost] = this.positions.get(mint)!;
      if (tokens <= 0 || cost <= 0) continue;
      const m = this.mints.get(mint);
      let meta = this.meta.get(mint);
      if (!meta) {
        meta = { entrySlot: slot, peak: m?.price ?? 0, lastAdd: slot };
        this.meta.set(mint, meta);
      }
      if (m && m.price > meta.peak) meta.peak = m.price;
      const ratio = this.positionValue(mint) / cost;
      const avgPrice = cost / tokens;
      const peakRatio = avgPrice ? meta.peak / avgPrice : 1;
      const priceVsPeak = m && meta.peak ? m.price / meta.peak : 1;
      const inflow = m ? this.lookback(m, slot, INFLOW_WINDOW)[1] : 0;
      let sell = false;
      if (m?.complete) sell = true;
      else if (ratio <= HARD_STOP) sell = true;
      else if (ratio >= TAKE_PROFIT) sell = true;
      else if (peakRatio >= TRAIL_ARM && priceVsPeak <= TRAIL_GIVE) sell = true;
      else if (priceVsPeak <= PEAK_CUT && slot - meta.entrySlot > 60) sell = true;
      else if (slot - meta.entrySlot >= MAX_HOLD) sell = true;
      else if (m && m.real < 2 * SOL && ratio < 1.0) sell = true;
      else if (inflow < -1.2 * SOL && priceVsPeak < 0.86 && ratio < 1.15) sell = true;
      if (sell) {
        orders.push({ side: 'sell', client_id: this.nextId(), mint,
          token_amount: String(Math.floor(tokens)),
          max_slippage_bps: SELL_SLIPPAGE_BPS });
        this.pendingSell.add(mint);
        if (m) m.coolUntil = slot + REENTRY_COOLDOWN;
        this.meta.delete(mint);
      }
    }

    const committed = new Set<string>([
      ...this.positions.keys(), ...this.pendingBuy.keys()]);
    for (const mint of this.pendingSell) committed.delete(mint);
    let freeCash = this.cash;
    for (const v of this.pendingBuy.values()) freeCash -= v;
    const reserve = equity * CASH_RESERVE_FRAC;
    const target = equity * TARGET_FRAC;

    // pyramid adds on held coins still showing inflow near their peak
    for (const mint of [...this.positions.keys()]) {
      if (orders.length >= this.maxOrders) break;
      if (this.pendingSell.has(mint) || this.pendingBuy.has(mint)) continue;
      const m = this.mints.get(mint);
      const meta = this.meta.get(mint);
      if (!m || !meta || m.complete) continue;
      if (slot - meta.lastAdd < ADD_EVERY) continue;
      const value = this.positionValue(mint);
      if (value >= target) continue;
      const inflow = this.lookback(m, slot, INFLOW_WINDOW)[1];
      const posCost = this.positions.get(mint)![1];
      if (posCost <= 0 || value / posCost < ADD_MIN_RATIO) continue;
      if (inflow <= 0 || m.price < 0.90 * meta.peak) continue;
      const size = Math.floor(Math.min(m.real / 100, target - value,
        freeCash - reserve));
      if (size < SOL / 50) continue;
      orders.push({ side: 'buy', client_id: this.nextId(), mint,
        quote_lamports: String(size), max_slippage_bps: BUY_SLIPPAGE_BPS });
      this.pendingBuy.set(mint, size);
      meta.lastAdd = slot;
      freeCash -= size;
    }

    // new entries from coins traded in this batch
    if (committed.size < this.maxPos && freeCash > reserve + SOL / 20) {
      const elapsed = slot - (this.firstSlot ?? slot);
      const guardrailPressure = this.roundTripped.size < 20 && elapsed > 24000;
      const cands: Array<[number, string]> = [];
      for (const mint of new Set(touched)) {
        if (committed.has(mint) || this.positions.has(mint)) continue;
        const m = this.mints.get(mint);
        if (!m || m.complete || m.price <= 0) continue;
        if (m.entries >= MAX_ENTRIES_PER_MINT || slot < m.coolUntil) continue;
        if (m.real < MIN_REAL || m.real > MAX_REAL) continue;
        if (m.trades < MIN_TRADES) continue;
        const [priceThen] = this.lookback(m, slot, MOM_WINDOW);
        if (priceThen === null || priceThen <= 0) continue;
        const inflowW = this.lookback(m, slot, INFLOW_WINDOW)[1];
        const mom = m.price / priceThen;
        const runup = m.low ? m.peak / m.low : 1;
        const dip = runup >= DIP_RUNUP &&
          m.price >= 0.62 * m.peak && m.price <= 0.90 * m.peak;
        let momentum = mom >= MOM_MIN && m.price >= 0.80 * m.peak;
        if (guardrailPressure) momentum = mom >= 1.08 && m.price >= 0.75 * m.peak;
        if (!momentum && !dip) continue;
        if (inflowW < (guardrailPressure ? INFLOW_MIN / 3 : INFLOW_MIN)) continue;
        const score = (inflowW / SOL) * mom * (dip ? 1.25 : 1.0);
        cands.push([score, mint]);
      }
      cands.sort((a, b) => b[0] - a[0]);
      for (const [, mint] of cands) {
        if (committed.size >= this.maxPos) break;
        if (orders.length >= this.maxOrders) break;
        const m = this.mints.get(mint)!;
        const size = Math.floor(Math.min(m.real / 100, target,
          freeCash - reserve));
        if (size < SOL / 100) continue;
        orders.push({ side: 'buy', client_id: this.nextId(), mint,
          quote_lamports: String(size), max_slippage_bps: BUY_SLIPPAGE_BPS });
        this.pendingBuy.set(mint, size);
        committed.add(mint);
        freeCash -= size;
        m.entries += 1;
        this.meta.set(mint, { entrySlot: slot, peak: m.price, lastAdd: slot });
      }
    }
    return orders.slice(0, this.maxOrders);
  }
}

let bot: Bot | null = null;
const rl = createInterface({ input: process.stdin });
rl.on('line', (line: string) => {
  const text = line.trim();
  if (!text) return;
  const msg = JSON.parse(text);
  if (msg.type === 'hello') {
    bot = new Bot(msg);
  } else if (msg.type === 'batch') {
    if (!bot) bot = new Bot({});
    const orders = bot.decide(msg);
    process.stdout.write(JSON.stringify(
      { type: 'reply', seq: msg.seq ?? 0, orders }) + '\n');
  } else if (msg.type === 'done') {
    rl.close();
  }
});
