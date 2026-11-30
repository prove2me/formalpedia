-- Prove2me | Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
-- name    : FacilityIncompatibilities_UniformMatroid_LSAlgo
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:36:51.463996+00:00
-- url     : https://prove2.me/theorems/143e9221-de00-5a59-8a11-efd330af2ec9
-- title:
--   Local search with primal–dual evaluation (uniform costs)
-- statement:
--   The local-search algorithm behind Theorem 3 (uniform opening costs), written as an explicit integer state machine.
--
--   **Data.** An instance is encoded by integers: $n$ clients $0,\dots,n-1$, $m$ facilities $0,\dots,m-1$, the client–facility distances $D(j,i)\in\mathbb N$ (all distances multiplied by a common positive integer $L$), and the common opening cost $F_0 = L f$. An auxiliary facility $\bot$ (index $m$) can serve any set of clients at distance $\mathrm{big} = \sum_{j,i} D(j,i)+1$.
--
--   **Evaluation of a candidate set $X$.** Clients are inserted one at a time by the primal–dual successive-shortest-path method for the assignment problem with matroid fibres: with prices $p_j$ and fibre weights $w_i(j) = p_j - D(j,i)$, the exchange graph has an arc $a\to b$ when $a$ may replace $b$ in the fibre of $b$ (an independence-oracle query) and a terminal arc $a\to i$ when $a$ may be added to the fibre of $i$. Bellman–Ford on the reduced costs (scaled as $(n+3)\cdot\mathrm{rc}+1$ so that ties are broken by the number of arcs) gives distances $\delta$; prices are raised by $\Delta-\delta_a$, and the clients along a shortest augmenting path are reassigned. The resulting assignment is optimal for $X\cup\{\bot\}$, and $X$ is feasible iff no client ends at $\bot$.
--
--   **Local search.** Starting from $V_F$, each round toggles every facility in turn; a candidate $X$ replaces the current set $S$ when it is feasible and
--   $$K\cdot\mathrm{score}(X) < (K-1)\cdot\mathrm{score}(S),\qquad \mathrm{score}(X)= b\sum_j D(j,\sigma_X(j)) + a F_0 |X|,$$
--   i.e. facility costs are scaled by $\kappa=a/b\approx\sqrt2$ and $K = K_c(m+1)$. The search stops after a round without an accepted move (or after a polynomial cap on the number of rounds, which is never reached).
--
--   **Machine view.** A macro state (`MS`) holds the parameters, the loop control, the current solution and the candidate under evaluation; `queries` lists the oracle queries of the next macro step and `macroStep` performs it given the answers. `parseInput` reads the binary input word of `encode`, `initMS` builds the initial state, `outWord` writes `encodeSolution` of the current solution. `evalCand`, `stepM`, `Nmacro` describe the run with the true oracle answers.
--
--   **Formalization Note** All quantities are natural numbers; subtraction is truncated but is only applied where the algorithm's invariants make it exact. Counts read from the input are capped by the input length so that every step runs in polynomial time on all words.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), §1.2 (local search), §2 (Lemmas 6–7: duality for A(X)), Theorem 3; evaluation by primal–dual successive shortest paths for matroid fibres (Schrijver, Combinatorial Optimization, Ch. 41)

import Mathlib
import Definitions.hex_8b.hex_c5.Def_FacilityIncompatibilities_UniformMatroid_Encoding
namespace FacilityIncompatibilities.UniformMatroid.LS
abbrev Par := ℕ × ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Ctl := ℕ × ℕ × ℕ × Bool × Bool
abbrev Cur := List Bool × ℕ × List ℕ
abbrev Cand := List Bool × List ℕ × List ℕ
abbrev MS := Par × Ctl × Cur × Cand
namespace Par
def n (pr : Par) : ℕ := pr.1
def m (pr : Par) : ℕ := pr.2.1
def dist (pr : Par) : List ℕ := pr.2.2.1
def F0 (pr : Par) : ℕ := pr.2.2.2.1
def K (pr : Par) : ℕ := pr.2.2.2.2.1
def Niter (pr : Par) : ℕ := pr.2.2.2.2.2.1
def Sinf (pr : Par) : ℕ := pr.2.2.2.2.2.2
end Par
def big (pr : Par) : ℕ := pr.dist.sum + 1
def dget (pr : Par) (j i : ℕ) : ℕ :=
  if i < pr.m then pr.dist.getD (j * pr.m + i) 0 else big pr
def sat (m : ℕ) (sig : List ℕ) (j : ℕ) : ℕ := sig.getD j (m + 1)
def fvec (n m u : ℕ) (sig : List ℕ) (i b a : ℕ) : List Bool :=
  (List.range n).map fun j =>
    (decide (j < u) && decide (sat m sig j = i) && decide (j ≠ b)) || decide (j = a)
def augQueries (n m u : ℕ) (X : List Bool) (sig : List ℕ) : List (List Bool) :=
  ((List.range n).flatMap fun a => (List.range n).map fun b =>
      if b < u ∧ sat m sig b < m then fvec n m u sig (sat m sig b) b a else []) ++
    ((List.range n).flatMap fun a => (List.range m).map fun i =>
      if X.getD i false = true then fvec n m u sig i n a else []) ++ [[]]
def exch (pr : Par) (u : ℕ) (sig : List ℕ) (ans : List Bool) (a b : ℕ) : Bool :=
  decide (a ≤ u) && decide (b < u) && decide (a ≠ b) &&
    decide (sat pr.m sig a ≠ sat pr.m sig b) &&
    (if sat pr.m sig b < pr.m then ans.getD (a * pr.n + b) false
      else decide (sat pr.m sig b = pr.m))
def free (pr : Par) (u : ℕ) (X : List Bool) (sig : List ℕ) (ans : List Bool) (a i : ℕ) : Bool :=
  decide (a ≤ u) && decide (sat pr.m sig a ≠ i) &&
    (if i < pr.m then X.getD i false && ans.getD (pr.n * pr.n + a * pr.m + i) false
      else decide (i = pr.m))
def K2 (pr : Par) : ℕ := pr.n + 3
def rcEx (pr : Par) (sig p : List ℕ) (a b : ℕ) : ℕ :=
  (p.getD b 0 + dget pr a (sat pr.m sig b)) - (p.getD a 0 + dget pr b (sat pr.m sig b))
def rcFr (pr : Par) (p : List ℕ) (a i : ℕ) : ℕ := dget pr a i - p.getD a 0
def wEx (pr : Par) (sig p : List ℕ) (a b : ℕ) : ℕ := K2 pr * rcEx pr sig p a b + 1
def wFr (pr : Par) (p : List ℕ) (a i : ℕ) : ℕ := K2 pr * rcFr pr p a i + 1
def infD (pr : Par) (p : List ℕ) : ℕ := (pr.n + 2) * (K2 pr * (p.sum + big pr) + 1) + 1
def relax (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool)
    (st : List ℕ × ℕ) : List ℕ × ℕ :=
  ((List.range pr.n).map fun b =>
      (((List.range pr.n).filter fun a => exch pr u sig ans a b).map fun a =>
        st.1.getD a 0 + wEx pr sig p a b).foldl min (st.1.getD b 0),
    (((List.range pr.n).flatMap fun a =>
        ((List.range (pr.m + 1)).filter fun i => free pr u X sig ans a i).map fun i =>
          st.1.getD a 0 + wFr pr p a i)).foldl min st.2)
def bf (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) : List ℕ × ℕ :=
  (relax pr u X sig p ans)^[pr.n + 2]
    ((List.range pr.n).map (fun j => if j = u then 0 else infD pr p), infD pr p)
def newPrices (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) : List ℕ :=
  let r := bf pr u X sig p ans
  (List.range pr.n).map fun a =>
    p.getD a 0 +
      (if r.1.getD a 0 < infD pr p then min (r.2 / K2 pr - r.1.getD a 0 / K2 pr) (big pr) else 0)
def pathEnd (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) : ℕ × ℕ :=
  let r := bf pr u X sig p ans
  (((List.range pr.n).flatMap fun a => (List.range (pr.m + 1)).map fun i => (a, i)).find?
      fun ai => free pr u X sig ans ai.1 ai.2 && decide (r.1.getD ai.1 0 + wFr pr p ai.1 ai.2 = r.2)).getD
    (u, pr.m)
def backStep (pr : Par) (u : ℕ) (sig p : List ℕ) (ans : List Bool) (δ : List ℕ)
    (s : ℕ × List (ℕ × ℕ) × Bool) : ℕ × List (ℕ × ℕ) × Bool :=
  if s.2.2 = true then s else
    (((List.range pr.n).find? fun a =>
        exch pr u sig ans a s.1 && decide (δ.getD a 0 + wEx pr sig p a s.1 = δ.getD s.1 0)).elim
      (s.1, s.2.1, true)
      fun a => (a, s.2.1 ++ [(a, sat pr.m sig s.1)], decide (a = u)))
def pathUpdates (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) :
    List (ℕ × ℕ) :=
  let r := bf pr u X sig p ans
  let e := pathEnd pr u X sig p ans
  ((backStep pr u sig p ans r.1)^[pr.n] (e.1, [e], decide (e.1 = u))).2.1
def augSig (pr : Par) (u : ℕ) (X : List Bool) (sig p : List ℕ) (ans : List Bool) : List ℕ :=
  let ups := pathUpdates pr u X sig p ans
  (List.range pr.n).map fun j => ((ups.find? fun e => decide (e.1 = j)).map Prod.snd).getD (sat pr.m sig j)
def toggle (m : ℕ) (S : List Bool) (c : ℕ) : List Bool :=
  (List.range m).map fun i => if i = c then !(S.getD i false) else S.getD i false
def score (a b : ℕ) (pr : Par) (X : List Bool) (sig : List ℕ) : ℕ :=
  b * ((List.range pr.n).map fun j => dget pr j (sat pr.m sig j)).sum + a * pr.F0 * X.count true
def feasSig (pr : Par) (sig : List ℕ) : Bool :=
  (List.range pr.n).all fun j => decide (sat pr.m sig j < pr.m)
def finalize (a b : ℕ) (pr : Par) (ctl : Ctl) (cur : Cur) (X : List Bool) (sig : List ℕ) :
    Ctl × Cur × Cand :=
  let sc := score a b pr X sig
  let imp := feasSig pr sig && decide (pr.K * sc < (pr.K - 1) * cur.2.1)
  let cur' : Cur := if imp = true then (X, sc, sig) else cur
  let isInit := decide (ctl.2.1 = pr.m)
  let moved' := !isInit && (ctl.2.2.2.1 || imp)
  let c' := if isInit = true then 0 else ctl.2.1 + 1
  let fresh : Cand := (toggle pr.m cur'.1 c', List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)
  if c' < pr.m then ((ctl.1, c', 0, moved', false), cur', fresh)
  else if (!moved' || decide (pr.Niter ≤ ctl.1 + 1)) = true then ((ctl.1, c', 0, moved', true), cur', fresh)
  else ((ctl.1 + 1, 0, 0, false, false), cur',
    (toggle pr.m cur'.1 0, List.replicate pr.n (pr.m + 1), List.replicate pr.n 0))
def queries (st : MS) : List (List Bool) :=
  if st.2.1.2.2.2.2 = true then [[]] else
    augQueries st.1.n st.1.m st.2.1.2.2.1 st.2.2.2.1 st.2.2.2.2.1
def macroStep (a b : ℕ) (ans : List Bool) (st : MS) : MS :=
  let pr := st.1
  let ctl := st.2.1
  let cur := st.2.2.1
  let cand := st.2.2.2
  if ctl.2.2.2.2 = true then st else
    let u := ctl.2.2.1
    let sig' := if u < pr.n then augSig pr u cand.1 cand.2.1 cand.2.2 ans else cand.2.1
    let p' := if u < pr.n then newPrices pr u cand.1 cand.2.1 cand.2.2 ans else cand.2.2
    if u + 1 < pr.n then (pr, (ctl.1, ctl.2.1, u + 1, ctl.2.2.2.1, false), cur, (cand.1, sig', p'))
    else (pr, finalize a b pr ctl cur cand.1 sig')
def isDone (st : MS) : Bool := st.2.1.2.2.2.2
def outWord (st : MS) : List Bool :=
  (List.range st.1.m).map (fun i => st.2.2.1.1.getD i false) ++
    (List.range st.1.n).flatMap fun j => QuantumHMMR.natCode (st.2.2.1.2.2.getD j 0)
def initMS (a b Kc : ℕ) (n m : ℕ) (dist : List ℕ) (F0 : ℕ) : MS :=
  let K := Kc * (m + 1)
  let Sinf := 2 * (b * dist.sum + a * F0 * m) + 1
  let Niter := K * (Nat.size Sinf + 1) + 2
  ((n, m, dist, F0, K, Niter, Sinf), (0, m, 0, false, false),
    (List.replicate m true, Sinf, []),
    (List.replicate m true, List.replicate n (m + 1), List.replicate n 0))
def readNat : List Bool → ℕ × List Bool
  | [] => (0, [])
  | false :: rest => (0, rest)
  | true :: [] => (0, [])
  | true :: bit :: rest =>
    let r := readNat rest
    (2 * r.1 + (if bit then 1 else 0), r.2)
def readRat (w : List Bool) : (Bool × ℕ × ℕ) × List Bool :=
  let s := w.headD false
  let r1 := readNat w.tail
  let r2 := readNat r1.2
  ((s, r1.1, r2.1), r2.2)
def readRats (k : ℕ) (w : List Bool) : List (Bool × ℕ × ℕ) × List Bool :=
  (fun (st : List (Bool × ℕ × ℕ) × List Bool) =>
      let r := readRat st.2
      (st.1 ++ [r.1], r.2))^[k] ([], w)
def parseInput (w : List Bool) : ℕ × ℕ × List ℕ × ℕ :=
  let r1 := readNat w
  let r2 := readNat r1.2
  let n := min r1.1 w.length
  let m := min r2.1 w.length
  let N := n + m
  let r3 := readRats (min (N * N) w.length) r2.2
  let r4 := readRat r3.2
  let tab := r3.1
  let fr := r4.1
  let L := (tab.map fun q => q.2.2).prod * fr.2.2
  let dist := (List.range n).flatMap fun j => (List.range m).map fun i =>
    let q := tab.getD (j * N + (n + i)) (false, 0, 1)
    q.2.1 * (L / q.2.2)
  (n, m, dist, fr.2.1 * (L / fr.2.2))
noncomputable def ansM {n : ℕ} (M : Matroid (Fin n)) (st : MS) : List Bool :=
  (queries st).map (indepOracle M)
noncomputable def stepM {n : ℕ} (M : Matroid (Fin n)) (a b : ℕ) (st : MS) : MS :=
  macroStep a b (ansM M st) st
noncomputable def evalStep {n : ℕ} (M : Matroid (Fin n)) (pr : Par) (X : List Bool)
    (sp : List ℕ × List ℕ) (u : ℕ) : List ℕ × List ℕ :=
  let ans := (augQueries pr.n pr.m u X sp.1).map (indepOracle M)
  (augSig pr u X sp.1 sp.2 ans, newPrices pr u X sp.1 sp.2 ans)
noncomputable def evalCand {n : ℕ} (M : Matroid (Fin n)) (pr : Par) (X : List Bool) :
    List ℕ × List ℕ :=
  (List.range pr.n).foldl (evalStep M pr X) (List.replicate pr.n (pr.m + 1), List.replicate pr.n 0)
def Nmacro (pr : Par) : ℕ := (pr.Niter + 1) * (pr.m + 1) * (pr.n + 1)
def initFromInput (a b Kc : ℕ) (x : List Bool) : MS :=
  let r := parseInput x
  initMS a b Kc r.1 r.2.1 r.2.2.1 r.2.2.2
end FacilityIncompatibilities.UniformMatroid.LS


