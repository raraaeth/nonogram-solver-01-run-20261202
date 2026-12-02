// Exact nonogram solver: DP-automaton line deduction + fixpoint propagation + full probing
// (every unknown cell tested both ways at each search node) + placement branching.
// Deterministic: budgets are counted in work units (line deductions), never wall-clock; no randomness.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------- Line automaton ----------
// States for a clue [c0..ck-1]:
//   before[b]  : b blocks fully placed and the separating empty cell after block b-1 consumed
//                (b = 0 is the line start). Empty stays, filled starts block b.
//   inside[b][r]: r cells (1 <= r < c_b) of block b placed. Only filled continues.
//   done[b]    : block b just completed (r == c_b). Empty moves to before[b+1] (or END for last).
//   END        : all blocks placed; only empty continues (self-loop).
// Accepting at end of line: END and done[k-1].
function buildAutomaton(clue) {
  const k = clue.length;
  const before = [];
  const inside = [];
  const done = [];
  let next = 0;
  for (let b = 0; b < k; b++) before.push(next++);
  for (let b = 0; b < k; b++) {
    const arr = [];
    for (let r = 1; r < clue[b]; r++) arr.push(next++);
    inside.push(arr);
  }
  for (let b = 0; b < k; b++) done.push(next++);
  const END = next++;
  const S = next;
  const trans0 = new Int32Array(S).fill(-1);
  const trans1 = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  accept[END] = 1;
  trans0[END] = END;
  if (k === 0) return { S, trans0, trans1, accept, start: END };
  accept[done[k - 1]] = 1;
  for (let b = 0; b < k; b++) {
    const bs = before[b];
    trans0[bs] = bs;
    if (clue[b] === 1) trans1[bs] = done[b];
    else trans1[bs] = inside[b][0];
    for (let r = 1; r < clue[b]; r++) {
      const st = inside[b][r - 1];
      if (r + 1 === clue[b]) trans1[st] = done[b];
      else trans1[st] = inside[b][r];
    }
    trans0[done[b]] = b + 1 < k ? before[b + 1] : END;
  }
  return { S, trans0, trans1, accept, start: before[0] };
}

// Line cells are grid[off + i*stride], values -1/0/1.
// Deduce forced cells via forward/backward reachability over the automaton.
// Speed: the forward pass materializes only the reachable-state frontier per position
// (stamp-deduped, usually far fewer than all S states), and the backward pass runs
// iteratively over those frontiers with two S-sized buffers, computing each unknown
// cell's possible values on the way. Same reachability math, same deductions.
// scr is a shared scratch object { frontier, fOff, stamp, mark, bCur, bNext, fPairs }.
// Returns false on contradiction; else fills out[] with flat [idx, val, ...] for forced unknown cells.
function deduceLine(auto, n, grid, off, stride, scr, out) {
  const { trans0, trans1, accept, start } = auto;
  const { frontier, fOff, stamp, bCur, bNext, fPairs } = scr;
  // Forward: frontier[i] = states reachable after i cells, stored flat at [fOff[i], fOff[i+1]).
  fOff[0] = 0;
  frontier[0] = start;
  fOff[1] = 1;
  let mark = scr.mark;
  for (let i = 0; i < n; i++) {
    const known = grid[off + i * stride];
    const base = fOff[i], end = fOff[i + 1];
    let w = end;
    mark++;
    if (mark >= 0x7fffff00) { stamp.fill(0); mark = 1; }
    if (known === 0) {
      for (let j = base; j < end; j++) { const t = trans0[frontier[j]]; if (t >= 0 && stamp[t] !== mark) { stamp[t] = mark; frontier[w++] = t; } }
    } else if (known === 1) {
      for (let j = base; j < end; j++) { const t = trans1[frontier[j]]; if (t >= 0 && stamp[t] !== mark) { stamp[t] = mark; frontier[w++] = t; } }
    } else {
      for (let j = base; j < end; j++) {
        const s = frontier[j];
        const t0 = trans0[s]; if (t0 >= 0 && stamp[t0] !== mark) { stamp[t0] = mark; frontier[w++] = t0; }
        const t1 = trans1[s]; if (t1 >= 0 && stamp[t1] !== mark) { stamp[t1] = mark; frontier[w++] = t1; }
      }
    }
    fOff[i + 2] = w;
    if (w === end) { scr.mark = mark; return false; } // frontier died: no completion exists
  }
  scr.mark = mark;
  // Backward: nxt holds B values for frontier[i+1]; compute cur for frontier[i] and,
  // for unknown cells, which values some frontier state can take into an accepting suffix.
  let nxt = bNext, cur = bCur;
  {
    const base = fOff[n], end = fOff[n + 1];
    let anyAccept = 0;
    for (let j = base; j < end; j++) { const s = frontier[j]; const a = accept[s]; nxt[s] = a; if (a) anyAccept = 1; }
    if (!anyAccept) return false;
  }
  let pairCount = 0;
  for (let i = n - 1; i >= 0; i--) {
    const known = grid[off + i * stride];
    const base = fOff[i], end = fOff[i + 1];
    if (known === 0) {
      for (let j = base; j < end; j++) { const s = frontier[j]; const t = trans0[s]; cur[s] = t >= 0 && nxt[t] ? 1 : 0; }
    } else if (known === 1) {
      for (let j = base; j < end; j++) { const s = frontier[j]; const t = trans1[s]; cur[s] = t >= 0 && nxt[t] ? 1 : 0; }
    } else {
      let can0 = 0, can1 = 0;
      for (let j = base; j < end; j++) {
        const s = frontier[j];
        const t0 = trans0[s]; const ok0 = t0 >= 0 && nxt[t0] ? 1 : 0;
        const t1 = trans1[s]; const ok1 = t1 >= 0 && nxt[t1] ? 1 : 0;
        cur[s] = ok0 | ok1;
        can0 |= ok0; can1 |= ok1;
      }
      if (!can0 && !can1) return false;
      if (can0 && !can1) { fPairs[pairCount * 2] = i; fPairs[pairCount * 2 + 1] = 0; pairCount++; }
      else if (can1 && !can0) { fPairs[pairCount * 2] = i; fPairs[pairCount * 2 + 1] = 1; pairCount++; }
    }
    const tmp = nxt; nxt = cur; cur = tmp;
  }
  if (!nxt[start]) return false;
  out.length = 0;
  for (let p = pairCount - 1; p >= 0; p--) out.push(fPairs[p * 2], fPairs[p * 2 + 1]);
  return true;
}

// Count placements of a line consistent with its known cells, capped at cap (backward DP counts).
function countPlacements(auto, n, grid, off, stride, cntB, cap) {
  const { S, trans0, trans1, accept, start } = auto;
  for (let s = 0; s < S; s++) cntB[n * S + s] = accept[s] ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    const known = grid[off + i * stride];
    const base = i * S, nb = (i + 1) * S;
    if (known === 0) {
      for (let s = 0; s < S; s++) { const t = trans0[s]; cntB[base + s] = t >= 0 ? cntB[nb + t] : 0; }
    } else if (known === 1) {
      for (let s = 0; s < S; s++) { const t = trans1[s]; cntB[base + s] = t >= 0 ? cntB[nb + t] : 0; }
    } else {
      for (let s = 0; s < S; s++) {
        let total = 0;
        const t1 = trans1[s]; if (t1 >= 0) total += cntB[nb + t1];
        if (total < cap) { const t0 = trans0[s]; if (t0 >= 0) total += cntB[nb + t0]; }
        cntB[base + s] = total >= cap ? cap : total;
      }
    }
  }
  return cntB[start];
}

// Enumerate up to cap placements (Int8Array of 0/1, length n) using cntB from countPlacements.
function enumeratePlacements(auto, n, grid, off, stride, cntB, cap, preferFilled) {
  const { S, trans0, trans1, start } = auto;
  const results = [];
  const cur = new Int8Array(n);
  function rec(i, s) {
    if (results.length >= cap) return;
    if (i === n) { results.push(cur.slice()); return; }
    const known = grid[off + i * stride];
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? preferFilled : 1 - preferFilled;
      if (known !== -1 && known !== v) continue;
      const ns = v ? trans1[s] : trans0[s];
      if (ns < 0 || cntB[(i + 1) * S + ns] <= 0) continue;
      cur[i] = v;
      rec(i + 1, ns);
      if (results.length >= cap) return;
    }
  }
  rec(0, start);
  return results;
}

// ---------- Puzzle solver ----------
function solvePuzzle(W, H, rowClues, colClues, workBudget) {
  const rowAutos = rowClues.map(buildAutomaton);
  const colAutos = colClues.map(buildAutomaton);
  const cntB = new Int32Array(128 * 192);
  // Scratch for deduceLine's frontier DP, sized to this puzzle's largest line/automaton.
  const maxN = Math.max(W, H);
  let maxS = 0;
  for (const a of rowAutos) if (a.S > maxS) maxS = a.S;
  for (const a of colAutos) if (a.S > maxS) maxS = a.S;
  const scr = {
    frontier: new Int32Array((maxN + 1) * maxS),
    fOff: new Int32Array(maxN + 2),
    stamp: new Int32Array(maxS),
    mark: 0,
    bCur: new Uint8Array(maxS),
    bNext: new Uint8Array(maxS),
    fPairs: new Int32Array(maxN * 2),
  };
  const rowSum = rowClues.map((c) => c.reduce((a, b) => a + b, 0));
  const colSum = colClues.map((c) => c.reduce((a, b) => a + b, 0));
  const out = [];
  const work = { used: 0, nodes: 0, probes: 0 };
  const PLACEMENT_CAP = 40;

  // Fixpoint propagation. stack holds pending lines encoded as y (rows) or H + x (cols).
  // If assigned (an array) is given, every cell index assigned during propagation is pushed to it.
  // Returns 'ok' | 'contra' | 'solved'.
  // Pending-line flags for propagate, hoisted out of the hot loop (propagate is never
  // reentrant, and the flags are rebuilt from the passed stack on every call).
  const inR = new Uint8Array(H), inC = new Uint8Array(W);
  function propagate(grid, stack, assigned) {
    inR.fill(0); inC.fill(0);
    for (const code of stack) { if (code < H) inR[code] = 1; else inC[code - H] = 1; }
    while (stack.length > 0) {
      const code = stack.pop();
      if (code < H) {
        const y = code;
        inR[y] = 0;
        work.used++;
        if (!deduceLine(rowAutos[y], W, grid, y * W, 1, scr, out)) return 'contra';
        for (let j = 0; j < out.length; j += 2) {
          grid[y * W + out[j]] = out[j + 1];
          if (assigned) assigned.push(y * W + out[j]);
          if (!inC[out[j]]) { inC[out[j]] = 1; stack.push(H + out[j]); }
        }
      } else {
        const x = code - H;
        inC[x] = 0;
        work.used++;
        if (!deduceLine(colAutos[x], H, grid, x, W, scr, out)) return 'contra';
        for (let j = 0; j < out.length; j += 2) {
          grid[out[j] * W + x] = out[j + 1];
          if (assigned) assigned.push(out[j] * W + x);
          if (!inR[out[j]]) { inR[out[j]] = 1; stack.push(out[j]); }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return 'ok';
    return 'solved';
  }

  function verify(grid) {
    for (let y = 0; y < H; y++) {
      const clue = rowClues[y];
      let ci = 0, run = 0;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === 1) run++;
        else if (run > 0) { if (clue[ci] !== run) return false; ci++; run = 0; }
      }
      if (run > 0) { if (clue[ci] !== run) return false; ci++; }
      if (ci !== clue.length) return false;
    }
    for (let x = 0; x < W; x++) {
      const clue = colClues[x];
      let ci = 0, run = 0;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === 1) run++;
        else if (run > 0) { if (clue[ci] !== run) return false; ci++; run = 0; }
      }
      if (run > 0) { if (clue[ci] !== run) return false; ci++; }
      if (ci !== clue.length) return false;
    }
    return true;
  }

  function allLinesStack() {
    const s = [];
    for (let x = W - 1; x >= 0; x--) s.push(H + x);
    for (let y = H - 1; y >= 0; y--) s.push(y);
    return s;
  }

  // Pick the unresolved line with the fewest consistent placements (counting capped).
  function selectLine(grid) {
    const rowUnk = new Int32Array(H), colUnk = new Int32Array(W);
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) if (grid[y * W + x] === -1) { rowUnk[y]++; colUnk[x]++; }
    const cand = [];
    for (let y = 0; y < H; y++) if (rowUnk[y] > 0) cand.push([rowUnk[y], 0, y]);
    for (let x = 0; x < W; x++) if (colUnk[x] > 0) cand.push([colUnk[x], 1, x]);
    cand.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
    let best = null;
    const lim = Math.min(cand.length, 24);
    for (let ci = 0; ci < lim; ci++) {
      const [, isCol, idx] = cand[ci];
      const auto = isCol ? colAutos[idx] : rowAutos[idx];
      const n = isCol ? H : W;
      const off = isCol ? idx : idx * W;
      const stride = isCol ? W : 1;
      work.used++;
      const c = countPlacements(auto, n, grid, off, stride, cntB, PLACEMENT_CAP + 1);
      if (best === null || c < best.count) { best = { isCol, idx, n, auto, count: c }; if (c <= 2) break; }
    }
    return best;
  }

  let bestPartial = null;

  // Probing over the target cells (target: Uint8Array flags over grid indices): for each
  // targeted unknown cell, propagate both tentative values. A contradiction forces the other
  // value; cells both outcomes agree on are merged. Whenever probing assigns cells, the rows
  // and columns of the newly assigned cells join the target. Passes repeat until one pass
  // changes nothing. Mutates grid (only sound deductions).
  // Returns 'ok' | 'contra' | 'solved' | 'budget'.
  // Returns { status, branch } where branch (on a clean final pass) is the probed cell whose
  // two outcomes each assign the most cells: { idx, cnt0, cnt1 } or null.
  function probe(grid, target, maxPasses) {
    const assigned = [];
    let passes = 0;
    let lastBest = null;
    function growTarget() {
      for (const idx of assigned) {
        const x = idx % W, y = (idx / W) | 0;
        for (let i = 0; i < W; i++) target[y * W + i] = 1;
        for (let i = 0; i < H; i++) target[i * W + x] = 1;
      }
      assigned.length = 0;
    }
    for (;;) {
      let changed = false;
      let passBest = null;
      for (let idx = 0; idx < grid.length; idx++) {
        if (!target[idx] || grid[idx] !== -1) continue;
        if (work.used >= workBudget) return { status: 'budget', branch: null };
        const x = idx % W, y = (idx / W) | 0;
        work.probes++;
        const outcomes = [];
        const outcomeAsg = [[], []];
        const cnts = [0, 0];
        for (let v = 0; v <= 1; v++) {
          const copy = grid.slice();
          copy[idx] = v;
          const asg = outcomeAsg[v];
          const pst = propagate(copy, [y, H + x], asg);
          cnts[v] = asg.length;
          outcomes.push(pst === 'contra' ? null : copy);
        }
        if (outcomes[0] === null && outcomes[1] === null) return { status: 'contra', branch: null };
        if (outcomes[0] === null || outcomes[1] === null) {
          grid[idx] = outcomes[0] === null ? 1 : 0;
          assigned.push(idx);
          const st = propagate(grid, [y, H + x], assigned);
          if (st !== 'ok') return { status: st, branch: null };
          growTarget();
          changed = true;
          continue;
        }
        // Both values survive: score this cell as a branching candidate.
        const score = Math.min(cnts[0], cnts[1]);
        if (passBest === null || score > passBest.score) passBest = { idx, cnt0: cnts[0], cnt1: cnts[1], score };
        const a = outcomes[0], b = outcomes[1];
        const stack = [];
        let merged = 0;
        // Merge candidates can only be cells an outcome's propagation assigned (the rest of
        // each outcome equals the current grid). Intersect the two small assigned lists.
        const inA = new Set(outcomeAsg[0]);
        for (const i of outcomeAsg[1]) {
          if (!inA.has(i)) continue;
          if (grid[i] === -1 && a[i] === b[i]) {
            grid[i] = a[i];
            assigned.push(i);
            stack.push((i / W) | 0, H + (i % W));
            merged++;
          }
        }
        if (merged > 0) {
          const st = propagate(grid, stack, assigned);
          if (st !== 'ok') return { status: st, branch: null };
          growTarget();
          changed = true;
        }
      }
      if (!changed) {
        for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return { status: 'ok', branch: passBest };
        return { status: 'solved', branch: null };
      }
      lastBest = passBest;
      passes++;
      if (passes >= maxPasses) return { status: 'ok', branch: lastBest };
    }
  }

  function dfs(grid, stack, depth) {
    if (work.used >= workBudget) return null;
    work.nodes++;
    const initCodes = stack.slice();
    const assigned = [];
    let st = propagate(grid, stack, assigned);
    if (st === 'contra') return null;
    if (st === 'solved') return verify(grid) ? grid : null;
    if (bestPartial === null) bestPartial = grid.slice();
    // Probe target: at the root, every cell; below, the rows/columns the branch and the
    // propagation cascade touched (the initial stack names the cross lines of the branch).
    const target = new Uint8Array(grid.length);
    if (depth === 0) {
      target.fill(1);
    } else {
      for (const code of initCodes) {
        if (code < H) { const y = code; for (let i = 0; i < W; i++) target[y * W + i] = 1; }
        else { const x = code - H; for (let i = 0; i < H; i++) target[i * W + x] = 1; }
      }
      for (const idx of assigned) {
        const x = idx % W, y = (idx / W) | 0;
        for (let i = 0; i < W; i++) target[y * W + i] = 1;
        for (let i = 0; i < H; i++) target[i * W + x] = 1;
      }
    }
    const pr = probe(grid, target, depth === 0 ? 60 : 3);
    if (pr.status === 'contra') return null;
    if (pr.status === 'solved') return verify(grid) ? grid : null;
    if (pr.status === 'budget') return null;
    if (bestPartial === null) bestPartial = grid.slice();

    // Branch on the most informative probed cell when probing found one.
    if (pr.branch !== null) {
      const idx = pr.branch.idx;
      const x = idx % W, y = (idx / W) | 0;
      const order = pr.branch.cnt1 >= pr.branch.cnt0 ? [1, 0] : [0, 1];
      for (const v of order) {
        const child = grid.slice();
        child[idx] = v;
        const r = dfs(child, [y, H + x], depth + 1);
        if (r !== null) return r;
        if (work.used >= workBudget) return null;
      }
      return null;
    }

    const sel = selectLine(grid);
    if (sel === null || sel.count === 0) return null;
    if (sel.count <= PLACEMENT_CAP) {
      const off = sel.isCol ? sel.idx : sel.idx * W;
      const stride = sel.isCol ? W : 1;
      countPlacements(sel.auto, sel.n, grid, off, stride, cntB, PLACEMENT_CAP + 1);
      const lineSum = sel.isCol ? colSum[sel.idx] : rowSum[sel.idx];
      const preferFilled = lineSum * 2 >= sel.n ? 1 : 0;
      const placements = enumeratePlacements(sel.auto, sel.n, grid, off, stride, cntB, PLACEMENT_CAP, preferFilled);
      for (const pl of placements) {
        const child = grid.slice();
        const childStack = [];
        if (sel.isCol) {
          for (let i = 0; i < sel.n; i++) { if (child[i * W + sel.idx] !== pl[i]) { child[i * W + sel.idx] = pl[i]; childStack.push(i); } }
        } else {
          const base = sel.idx * W;
          for (let i = 0; i < sel.n; i++) { if (child[base + i] !== pl[i]) { child[base + i] = pl[i]; childStack.push(H + i); } }
        }
        const r = dfs(child, childStack, depth + 1);
        if (r !== null) return r;
        if (work.used >= workBudget) return null;
      }
      return null;
    }
    // Fallback: branch on the first unknown cell of the selected line.
    let px = -1, py = -1;
    for (let i = 0; i < sel.n; i++) {
      const x = sel.isCol ? sel.idx : i;
      const y = sel.isCol ? i : sel.idx;
      if (grid[y * W + x] === -1) { px = x; py = y; break; }
    }
    if (px < 0) return null;
    const densityFirst = rowSum[py] * 2 >= W ? 1 : 0;
    for (let t = 0; t < 2; t++) {
      const v = t === 0 ? densityFirst : 1 - densityFirst;
      const child = grid.slice();
      child[py * W + px] = v;
      const r = dfs(child, [py, H + px], depth + 1);
      if (r !== null) return r;
      if (work.used >= workBudget) return null;
    }
    return null;
  }

  const root = new Int8Array(W * H).fill(-1);
  const solved = dfs(root, allLinesStack(), 0);
  if (solved !== null) return { grid: solved, solved: true, work };
  const fb = bestPartial !== null ? bestPartial : root;
  const g = new Int8Array(W * H);
  for (let i = 0; i < g.length; i++) g[i] = fb[i] === 1 ? 1 : 0;
  return { grid: g, solved: false, work };
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' || l.trim() === '' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  return { W, H, rows, cols };
}

function main() {
  let ids = [];
  try { ids = readdirSync(INPUT_DIR).sort(); } catch { ids = []; }
  for (const id of ids) {
    let W = 0, H = 0, grid = null;
    try {
      const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
      const p = parsePuzzle(text);
      W = p.W; H = p.H;
      const area = W * H;
      // Deterministic per-instance work budget (line deductions + line counts), scaled by area.
      const workBudget = area <= 900 ? 20000 : area <= 2500 ? 120000 : 66000;
      const res = solvePuzzle(W, H, p.rows, p.cols, workBudget);
      grid = res.grid;
    } catch {
      grid = null;
    }
    try {
      mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
      if (grid === null || W <= 0 || H <= 0) {
        if (W > 0 && H > 0) {
          const rows = Array.from({ length: H }, () => '.'.repeat(W));
          writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), rows.join('\n') + '\n');
        }
      } else {
        const linesOut = [];
        for (let y = 0; y < H; y++) {
          let s = '';
          for (let x = 0; x < W; x++) s += grid[y * W + x] === 1 ? '#' : '.';
          linesOut.push(s);
        }
        writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), linesOut.join('\n') + '\n');
      }
    } catch { /* never let one instance kill the set */ }
  }
}

main();
