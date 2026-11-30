-- Prove2me | Definitions.hex_b7.hex_83.Def_MetricTSPSublinear_alg91e
-- name    : MetricTSPSublinear_alg91e
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T12:37:02.129206+00:00
-- url     : https://prove2.me/theorems/b783ee8a-4451-40fe-b846-6eae103d7479
-- title:
--   The algorithm of Lemma 9.1 and its RAM interface (explicit edge code)
-- statement:
--   The algorithm of Lemma 9.1 (untimed) of the sublinear metric TSP estimator, written as an explicit mathematical function of its random choices, together with the objects of the analysis it uses and the interface to the distance-oracle RAM.
--
--   1. **Random choices.** $\Omega_P(n)=\Omega_B\times\Omega_C\times\Omega_E$: base samples ($S_0$, $S_1$, $S_{\mathrm{split}}$), cell-decomposition randomness (a common radius index and one shift index per maximal core path), and estimation randomness; each component is a tuple of $m$-bit numbers, and `prob` is the uniform probability on $\Omega_P(n)$.
--   2. **Base phase and refinement loop** (§5.1–5.2): tie-broken candidate edges, the filter set $H_1$, $S_{\mathrm{root}}$, the rooted minimum spanning forest $F_{\mathrm{root}}$ (published `kruskalRooted`), and the refinement of the core terminals $S$ by greedy $r$-nets with exact cut LP values $K(S)$, ending in an early value, a failure, or a run stage.
--   3. **Implementations** (`Impl`, laws `Impl.Lawful`, `Impl.Lawful2`): the computed core and the map $q$, the random cell decomposition with its port-density bounds, the regular-cell values $K_P$ (attained maxima of feasible local trees (9)), optimal fragment shortenings (10), and the encoded conflict graph (11) with $\tfrac{\sigma}{2}\mu=\tau$, bipartite, of bounded size, with potential-conflict lists equal to the neighbourhoods.
--   4. **Estimators and output** (§9.2–9.3): the importance-sampling estimate $\widehat A$, the peeling and random-greedy-matching estimate $\widehat\tau$, and $\widehat L=\max(0,\sum_{\text{regular }P}K_P+\widehat A-2\widehat\tau-3\varepsilon\widehat M)$, with a cut-off returning $0$ when a query-cost function exceeds a budget (`alg`, `algCut`).
--   5. **`RamInterface ε a`**: an admissible program of the published `SublinearSteiner` machine, a coin budget, a measure-preserving decoding of coin tapes into random choices, a query-cost function with tail at most $1/12$ and lawful implementations, such that on every tape the program started with $\widehat M$ outputs exactly the cut-off algorithm's value with at most $C(n+2)^{2-a/10}\log(n+2)^k$ queries; `amax ε` bounds the admissible exponents.
--
--   The definitions bundle copies of the discrete analysis model of §6–8 (rooted trees by parent pointers, segments and conflicts, cells and ports, port-rooted forests) needed to state these objects.
--
--   **Formalization Note** Parameters are fixed by `Par.std ε a`; every probability is a count over finite spaces of coin-decodable choices, matching the fair-coin model of the machine.
--
--   This version uses the explicit edge code of `MetricTSPSublinear_rootedKruskalE` for all tie-breaking (candidate edges and the rooted Kruskal forest), so that the algorithm is computable by a concrete program.
-- source:
--   Azarmehr–Behnezhad 2026, Metric TSP in Sublinear Time: Breaking Two Approximation, https://arxiv.org/abs/2611.04283, §5–§9 (Algorithm 1, p.34; §9.1–9.3, pp.34–42).

import Mathlib
import Definitions.hex_1f.hex_4d.Def_TreeCoverLB_WeightedTree
import Definitions.hex_43.hex_fc.Def_DoublingMST_edgeCost
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_de.hex_56.Def_GraphMatching_basic
import Definitions.hex_d2.hex_15.Def_RandomGreedyMIS_matching
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_96.hex_4c.Def_MetricTSPSublinear_rootedKruskalE
import Definitions.hex_7e.hex_47.Def_SublinearSteiner_Machine
import Definitions.hex_44.hex_ba.Def_MetricTSPSublinear_runWithEstimate

/-!
# The algorithm of Lemma 9.1 (Azarmehr–Behnezhad, arXiv:2611.04283, §9) and its RAM interface

**E variant** of `Def_MetricTSPSublinear_alg91`: literally the same definitions, but built on
`Def_MetricTSPSublinear_rootedKruskalE` (explicit edge code `min u v * n + max u v` instead of `Fintype.equivFin`), with
all namespaces suffixed by `E` (`MTSPS9E`, `MTSP814E`, `MTSP811E`, `MTSPGLE`, `MTSPRCE`, `MTSPPME`, `MTSPFRE`, `MTSPS8E`,
`MTSPPEELE`, `MetricTSPSublinear.RootedKruskalE`).

Definitions needed to state `MTSPS9E.RamInterface ε a` (the RAM-layer interface of the untimed Lemma 9.1) and
the exponent bound `MTSPS9E.amax ε`:
* `MTSP814E` — rooted trees by parent pointers, segments, the conflict graph `Γ` (paper (11));
* `MTSP811E` — admissible fragment shortenings (10), discretization, `τ` (fractional vertex cover value);
* `MTSPGLE`, `MTSPRCE`, `MTSPPME` — cells of a tree core, ports, local feasibility (9), port-rooted MSF `m_P`;
* `MTSPFRE` — `F_split` of a rooted forest;  `MTSPS8E.avg` — uniform averages;
* `MTSPPEELE` — the peeling process of §9.2.2;
* `MTSPS9E` — parameters `Par.std ε a`, random choices `Ω`, the base phase and refinement loop (§5.2),
  the algorithm-side cell layer, deterministic local computations `Impl` with their laws `Impl.Lawful2`,
  the estimators `Â`, `τ̂`, the output `L̂` (`alg`, `algCut`), and `RamInterface`.
-/

/-! ### Part: C814.Tree -/
section

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

/-- A rooted tree given by parent pointers. -/
structure RTree (V : Type*) where
  par : V → V
  root : V
  par_root : par root = root
  reach : ∀ v, ∃ k, par^[k] v = root

variable {V : Type*} [Fintype V]

namespace RTree

variable (T : RTree V)

/-- `x` is an ancestor of `u`, or `u` itself. -/
def IsAnc (x u : V) : Prop := ∃ k, T.par^[k] u = x

/-- The edges (lower endpoints) of the path from `u` to the root. -/
noncomputable def anc (u : V) : Finset V := Finset.univ.filter fun x => x ≠ T.root ∧ T.IsAnc x u

/-- The edges of the path from `u` up to its ancestor `r`. -/
noncomputable def up (r u : V) : Finset V := T.anc u \ T.anc r

variable {T}

end RTree

end MTSP814E

end

/-! ### Part: C814.Union -/
section

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E

variable {V : Type*} [Fintype V]

/-- The segments `(x, k)`, `k < N x`, with `x ∈ S`. -/
noncomputable def segsOn (S : Finset V) (N : V → ℕ) : Finset (V × ℕ) :=
  S.biUnion fun x => (Finset.range (N x)).image fun k => (x, k)

/-- The segments `(x, k)`, `k < N x`, of a discretized shortening with `N x` segments on edge `x`. -/
noncomputable def segsOf (N : V → ℕ) : Finset (V × ℕ) := segsOn Finset.univ N

namespace RTree

variable (T : RTree V)

/-- The (1-based) index of segment `(x, k)` on the path from `u` upward: the segments on the edges strictly between
`u` and `x`, plus `k + 1`. -/
noncomputable def segIdx (N : V → ℕ) (u x : V) (k : ℕ) : ℕ := ∑ y ∈ T.anc u \ T.anc x, N y + k + 1

variable {T}

end RTree

end MTSP814E

end

/-! ### Part: C814.Main -/
section

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP814E
open RTree

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- All segments `(j, x, k)` with `k < N j x`. -/
noncomputable def allSegs (N : ι → V → ℕ) : Finset (ι × V × ℕ) :=
  Finset.univ.biUnion fun j => (segsOf (N j)).image fun p => (j, p)

/-- **The conflict graph** `Γ` (paper (11)). -/
def Conflict (T : RTree V) (d : V → V → ℝ) (σ : ℝ) (F : ι → Finset V) (o : ι → V) (N : ι → V → ℕ)
    (s s' : ι × V × ℕ) : Prop :=
  s.1 ≠ s'.1 ∧ ∃ u ∈ F s.1, ∃ v ∈ F s'.1, s.2.1 ∈ T.up (o s.1) u ∧ s'.2.1 ∈ T.up (o s'.1) v ∧
    d u v < σ * ((T.segIdx (N s.1) u s.2.1 s.2.2 + T.segIdx (N s'.1) v s'.2.1 s'.2.2 : ℕ) : ℝ)

end MTSP814E

end

/-! ### Part: L811.Bridge -/
section

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree SimpleGraph

variable {n : ℕ}

/-- Real-valued tree distance for edge weights `f` (weight `f x` on the edge `{x, par x}`). -/
noncomputable def distR (T : RTree (Fin n)) (f : Fin n → ℝ) (u v : Fin n) : ℝ :=
  ∑ x ∈ symmDiff (T.anc u) (T.anc v), f x

variable {T : RTree (Fin n)}

end MTSP811E

end

/-! ### Part: L811.Main -/
section

open scoped Classical

set_option linter.unusedSectionVars false

namespace MTSP811E
open MetricTSPSublinear MTSP814E MTSP814E.RTree

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **Admissible fragment shortening** (paper (10)) in vertex-indexed form: weight `t x` on the edge `{x, par x}`,
supported on the fragment edges `x ∈ F \ {o}`, between `0` and `w_T`, with
(i) `d_t(u, v) ≤ d(u, v)` for `u, v ∈ F`, (ii) `d_t(v, o) ≤ d(v, x)` for `v ∈ F`, `x ∉ F`,
(iii) `d_t(v, o) ≤ λ r` for `v ∈ F`. -/
def AdmissibleR (T : RTree (Fin n)) (d : Fin n → Fin n → ℝ) (F : Finset (Fin n)) (o : Fin n)
    (lam r : ℝ) (t : Fin n → ℝ) : Prop :=
  (∀ x, x ∉ F.erase o → t x = 0) ∧
  (∀ x, x ≠ T.root → 0 ≤ t x ∧ t x ≤ d x (T.par x)) ∧
  (∀ u ∈ F, ∀ v ∈ F, distR T t u v ≤ d u v) ∧
  (∀ v ∈ F, ∀ x ∉ F, distR T t v o ≤ d v x) ∧
  (∀ v ∈ F, distR T t v o ≤ lam * r)

/-- Rounding a shortening down to multiples of `σ` (number of segments per edge). -/
noncomputable def discretize (σ : ℝ) (t : Fin n → ℝ) (x : Fin n) : ℕ := ⌊t x / σ⌋₊

/-- Fractional vertex covers of the segment conflict graph (paper (11)). -/
def IsFracCover (T : RTree (Fin n)) (d : Fin n → Fin n → ℝ) (σ : ℝ) (F : ι → Finset (Fin n))
    (o : ι → Fin n) (N : ι → Fin n → ℕ) (y : ι × Fin n × ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ y s ∧ y s ≤ 1) ∧
    (∀ s ∈ allSegs N, ∀ s' ∈ allSegs N, Conflict T d σ F o N s s' → 1 ≤ y s + y s')

/-- `τ = σ · min_y Σ y` over fractional vertex covers `y` of the conflict graph. -/
noncomputable def tau (T : RTree (Fin n)) (d : Fin n → Fin n → ℝ) (σ : ℝ) (F : ι → Finset (Fin n))
    (o : ι → Fin n) (N : ι → Fin n → ℕ) : ℝ :=
  σ * sInf ((fun y => ∑ s ∈ allSegs N, y s) '' {y | IsFracCover T d σ F o N y})

end MTSP811E

end

/-! ### Part: GL.Core -/
section

open scoped Classical

namespace MTSPGLE
open SimpleGraph TreeCoverLB

variable {m : ℕ} (K : WeightedTree (Fin m)) {ι : Type*} (cellNodes : ι → Finset (Fin m))

/-- The edge `e` lies inside the cell `P` (both endpoints are nodes of `P`). -/
def Inside (P : ι) (e : Sym2 (Fin m)) : Prop := ∀ z ∈ e, z ∈ cellNodes P

/-- A port of the cell `P`: a node of `P` shared with another cell. -/
def IsPort (P : ι) (p : Fin m) : Prop := p ∈ cellNodes P ∧ ∃ R, R ≠ P ∧ p ∈ cellNodes R

end MTSPGLE

end

/-! ### Part: RC.CoreCell -/
section

open scoped Classical

namespace MTSPRCE
open SimpleGraph TreeCoverLB MetricTSPSublinear MTSPGLE

section Cell
variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)

/-- The core weight `w(P)` of a cell: the total `K`-weight of the edges inside `P`. -/
noncomputable def cellWeight (P : ι) : ℝ :=
  ∑ g ∈ K.G.edgeFinset.filter (Inside cellNodes P), K.w g

/-- The local solution constraints (9) for a local tree `t` of `P` with embeddings `ev`, `ep`, together with
the leaf condition of `glue_le_cutLP` (every leaf of `t` is the image of a point of `P` or of a port). -/
def Feasible (P : ι) {k : ℕ} (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k) :
    Prop :=
  (∀ u v, cell u = P → cell v = P → t.dist (ev u) (ev v) ≤ d u v) ∧
  (∀ v p, cell v = P → IsPort cellNodes P p → t.dist (ev v) (ep p) ≤ K.dist (q v) p) ∧
  (∀ p p', IsPort cellNodes P p → IsPort cellNodes P p' → t.dist (ep p) (ep p') ≤ K.dist p p') ∧
  (∀ c, (∀ y₁ y₂, t.G.Adj c y₁ → t.G.Adj c y₂ → y₁ = y₂) →
      (∃ v, cell v = P ∧ ev v = c) ∨ (∃ p, IsPort cellNodes P p ∧ ep p = c))

end Cell

end MTSPRCE

end

/-! ### Part: PM.PortForest -/
section

open scoped Classical

namespace MTSPPME
open SimpleGraph TreeCoverLB MTSPGLE

variable {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : WeightedTree (Fin m)) (q : Fin n → Fin m)
  {ι : Type*} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)

/-- The vertices `V_P ∪ ∂P` of the port-rooted forest of `P`. -/
def InVert (P : ι) : Fin n ⊕ Fin m → Prop
  | .inl v => cell v = P
  | .inr p => IsPort cellNodes P p

/-- Allowed edges of the port-rooted forest of `P`: point–point inside `V_P`, or point–port. -/
def PREdge (P : ι) : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Prop
  | .inl u, .inl v => cell u = P ∧ cell v = P
  | .inl v, .inr p => cell v = P ∧ IsPort cellNodes P p
  | .inr p, .inl v => cell v = P ∧ IsPort cellNodes P p
  | .inr _, .inr _ => False

/-- Edge weights: `d(u,v)` between points, `d_C(q_v, p)` between a point and a core node. -/
noncomputable def cst : Fin n ⊕ Fin m → Fin n ⊕ Fin m → ℝ
  | .inl u, .inl v => DoublingMST.edgeCost d s(u, v)
  | .inl v, .inr p => K.dist (q v) p
  | .inr p, .inl v => K.dist (q v) p
  | .inr _, .inr _ => 0

lemma cst_comm (x y : Fin n ⊕ Fin m) : cst d K q x y = cst d K q y x := by
  cases x <;> cases y <;> simp [cst, Sym2.eq_swap]

/-- The weight of an edge of a port-rooted forest. -/
noncomputable def pfCost : Sym2 (Fin n ⊕ Fin m) → ℝ := Sym2.lift ⟨cst d K q, cst_comm d K q⟩

/-- `F` is a port-rooted spanning forest of the cell `P`: a forest whose edges are allowed edges of `P`
(so it spans `V_P ∪ ∂P`, all other vertices being isolated), in which every vertex of `V_P ∪ ∂P` is
connected to exactly one port of `P`, i.e. every component contains exactly one port. -/
def IsPortRootedForest (P : ι) (F : SimpleGraph (Fin n ⊕ Fin m)) : Prop :=
  F.IsAcyclic ∧ (∀ x y, F.Adj x y → PREdge cellNodes cell P x y) ∧
    ∀ x, InVert cellNodes cell P x → ∃! p, IsPort cellNodes P p ∧ F.Reachable x (.inr p)

/-- The weight of a forest. -/
noncomputable def pfWeight (F : SimpleGraph (Fin n ⊕ Fin m)) : ℝ :=
  ∑ e ∈ F.edgeFinset, pfCost d K q e

/-- `m_P`: the weight of the port-rooted minimum spanning forest of `P` (the minimum over the finitely
many port-rooted spanning forests; `0` if there is none). -/
noncomputable def mP (P : ι) : ℝ :=
  ⨅ F : {F : SimpleGraph (Fin n ⊕ Fin m) // IsPortRootedForest cellNodes cell P F}, pfWeight d K q F.1

end MTSPPME

end

/-! ### Part: FR.Fragments -/
section

namespace MTSPFRE

open Finset

noncomputable section
open Classical

variable {n : ℕ}

/-- `v` is an ancestor-or-self of `u`. -/
def Anc (par : Fin n → Fin n) (u v : Fin n) : Prop := ∃ k, par^[k] u = v

/-- `Fsplit = R ∪ {ancestors-or-self of vertices in S}`. -/
def Fsplit (par : Fin n → Fin n) (R S : Finset (Fin n)) : Finset (Fin n) :=
  R ∪ univ.filter (fun v => ∃ x ∈ S, Anc par x v)

end

end MTSPFRE

end

/-! ### Part: S8.Model -/
section

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS8E
open SimpleGraph TreeCoverLB MetricTSPSublinear

/-- The uniform average of `f` over the finite space `Ω`. -/
noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ ω, f ω) / Fintype.card Ω

end MTSPS8E

end

/-! ### Part: PEEL.Peeling -/
section

namespace MTSPPEELE

open Finset GraphMatching

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- State of the peeling process. -/
structure PState (W : Type*) where
  X : Finset W
  I : Finset W
  NI : Finset W

variable (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Neighbourhood of `u` in `G`. -/
def nbr (u : W) : Finset W := univ.filter (G.Adj u)

/-- One peeling attempt with sampled vertex `u`. -/
def step (s : PState W) (u : W) : PState W :=
  if u ∈ s.X then s else ⟨s.X ∪ insert u (nbr G u), insert u s.I, s.NI ∪ (nbr G u \ s.X)⟩

/-- Initial state. -/
def init : PState W := ⟨∅, ∅, ∅⟩

/-- Run `T` attempts from state `s`, attempt `k` using vertex `f k`. -/
def runFrom : (T : ℕ) → PState W → (Fin T → W) → PState W
  | 0, s, _ => s
  | T + 1, s, f => runFrom T (step G s (f 0)) (Fin.tail f)

/-- The full peeling process. -/
def run (T : ℕ) (f : Fin T → W) : PState W := runFrom G T init f

end MTSPPEELE

end

/-! ### Part: S9v2.Spec2 -/
section

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

/-- Uniform probability of an event on a finite space. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  ((univ.filter E).card : ℝ) / Fintype.card Ω

/-- `n^x` rounded to a power of two (`2^⌈x·⌈log₂ n⌉⌉`); computable on the RAM by doubling loops. -/
noncomputable def npow (n : ℕ) (x : ℝ) : ℝ := (2 : ℝ) ^ (⌈x * (Nat.clog 2 n : ℝ)⌉)

/-- `⌈log₂(n+2)⌉`, the log factor. -/
def lg (n : ℕ) : ℕ := Nat.clog 2 (n + 2)

/-- All constants and size functions of the algorithm. -/
structure Par where
  ε : ℝ
  /-- starting exponent `a₀` of §5.1/§5.2 -/
  a0 : ℝ
  lam : ℝ
  Q : ℝ
  /-- fuel of the refinement loop (`≥ 1/ε + 1`) -/
  fuel : ℕ
  /-- below `n0` the algorithm queries everything and returns `K` -/
  n0 : ℕ
  /-- bits per point sample (`2^mW ≥ n`) -/
  mW : ℕ → ℕ
  k0 : ℕ → ℕ
  k1 : ℕ → ℕ
  k2 : ℕ → ℕ
  /-- cell grid: `G = 2^g`, `kp` shift slots (≥ number of maximal core paths) -/
  g : ℕ → ℕ
  kp : ℕ → ℕ
  /-- importance sampling: `sA` samples of `mA` bits -/
  sA : ℕ → ℕ
  mA : ℕ → ℕ
  /-- τ-estimator: repetitions, representation bits, peeling attempts, rank bits, vertex samples,
  `N(I)` samples, the `X'` threshold -/
  reps : ℕ → ℕ
  mU : ℕ → ℕ
  Tp : ℕ → ℕ
  mR : ℕ → ℕ
  sV : ℕ → ℕ
  sN : ℕ → ℕ
  thr : ℕ → ℕ

/-- The standard parameter choice for target accuracy `ε` and target exponent `a` (the query bound is
`Õ(n^{2-a/10})`; the loop divides the exponent by 10 at most `fuel - 1` times, so it starts from
`a₀ = a·10^fuel`).  Peeling degree `Δ = n^{1/4}`. -/
noncomputable def Par.std (ε a : ℝ) : Par where
  ε := ε
  a0 := a * 10 ^ (⌈1 / ε⌉₊ + 2)
  lam := 400
  Q := 400
  fuel := ⌈1 / ε⌉₊ + 2
  n0 := ⌈(1 / (ε * a)) ^ (1000 / a)⌉₊
  mW := fun n => Nat.clog 2 n
  k0 := fun n => ⌈npow n (1 - a * 10 ^ (⌈1 / ε⌉₊ + 2))⌉₊ * 16 * lg n
  k1 := fun n => ⌈npow n (1 - 2 * a * 10 ^ (⌈1 / ε⌉₊ + 2))⌉₊ * 16 * lg n
  k2 := fun n => ⌈npow n (1 - a * 10 ^ (⌈1 / ε⌉₊ + 2))⌉₊ * 16 * lg n
  g := fun n => 2 * lg n
  kp := fun n => 2 * n + 2
  sA := fun n => ⌈npow n (2 * a * 10 ^ (⌈1 / ε⌉₊ + 2)) / ε ^ 2⌉₊ * 2000 * lg n ^ 2
  mA := fun n => 2 * lg n + 2
  reps := fun _ => ⌈1 / ε ^ 2⌉₊ * 1000
  mU := fun n => Nat.clog 2 (2 * n * (⌈40000 * npow n (a * 10 ^ (⌈1 / ε⌉₊ + 2) / 10) / ε⌉₊ + 1)) + 1
  Tp := fun n => ⌈npow n (3 / 4 + a * 10 ^ (⌈1 / ε⌉₊ + 2) / 10)⌉₊ * 16 * lg n
  mR := fun n => 8 * lg n + 8
  sV := fun n => ⌈npow n (a * 10 ^ (⌈1 / ε⌉₊ + 2)) / ε ^ 2⌉₊ * 1000 * lg n
  sN := fun n => ⌈npow n (a * 10 ^ (⌈1 / ε⌉₊ + 2)) / ε ^ 2⌉₊ * 1000 * lg n
  thr := fun n => ⌈npow n (1 / 4 + a * 10 ^ (⌈1 / ε⌉₊ + 2) / 10) / ε⌉₊ * 16

/-- A tuple of `k` samples of `m` bits. -/
abbrev Tup (m k : ℕ) : Type := Fin k → Fin (2 ^ m)

/-- Base randomness: the samples `S0`, `S1`, `S_split`. -/
abbrev ΩB (P : Par) (n : ℕ) : Type := Tup (P.mW n) (P.k0 n) × Tup (P.mW n) (P.k1 n) × Tup (P.mW n) (P.k2 n)

/-- Cell randomness: radius index and one shift index per maximal path (grid of `2^g` points). -/
abbrev ΩC (P : Par) (n : ℕ) : Type := Fin (2 ^ P.g n) × (Fin (P.kp n) → Fin (2 ^ P.g n))

/-- One execution of the τ-estimator: peeling samples, ranks of all potential edges, vertex samples (RGMM),
samples for `|N(I)|`. -/
abbrev ΩT (P : Par) (n : ℕ) : Type :=
  Tup (P.mU n) (P.Tp n) × (Sym2 (Fin (2 ^ P.mU n)) → Fin (2 ^ P.mR n)) × Tup (P.mU n) (P.sV n) ×
    Tup (P.mU n) (P.sN n)

/-- Estimation randomness: importance samples for `Â`, and `reps` executions of the τ-estimator. -/
abbrev ΩE (P : Par) (n : ℕ) : Type := Tup (P.mA n) (P.sA n) × (Fin (P.reps n) → ΩT P n)

/-- All random choices. -/
abbrev Ω (P : Par) (n : ℕ) : Type := ΩB P n × ΩC P n × ΩE P n

section Base
variable {n : ℕ} (d : Fin n → Fin n → ℝ)

/-- Points hit by a tuple of samples (samples `≥ n` are wasted). -/
def ptsOf {m k : ℕ} (u : Tup m k) : Finset (Fin n) := univ.filter (fun v => ∃ i, (u i : ℕ) = (v : ℕ))

/-- `d(v, S)` (`0` for empty `S`). -/
noncomputable def dS (S : Finset (Fin n)) (v : Fin n) : ℝ := if h : S.Nonempty then S.inf' h (d v) else 0

/-- Candidate edge (§9.1): `d(u,v) ≤ d(u,S0)` or `≤ d(v,S0)`, **with ties broken by the published edge
order `RootedKruskalE.key`** (the paper's "distinct edge weights" assumption): `key(uv) ≤ key(us)` for all
`s ∈ S0`, or `key(uv) ≤ key(vs)` for all `s ∈ S0`. -/
def IsCand (S0 : Finset (Fin n)) (u v : Fin n) : Prop :=
  u ≠ v ∧ ((∀ s ∈ S0, RootedKruskalE.key d s(u, v) ≤ RootedKruskalE.key d s(u, s)) ∨
    (∀ s ∈ S0, RootedKruskalE.key d s(u, v) ≤ RootedKruskalE.key d s(v, s)))

/-- `H1`: other endpoints of candidate edges at `S1` vertices. -/
noncomputable def H1 (S0 S1 : Finset (Fin n)) : Finset (Fin n) := univ.filter (fun u => ∃ s ∈ S1, IsCand d S0 s u)

/-- `S_root = S0 ∪ H1`. -/
noncomputable def Sroot (S0 S1 : Finset (Fin n)) : Finset (Fin n) := S0 ∪ H1 d S0 S1

/-- Depth of `v` in the forest `F` w.r.t. the root set `R` (walk length to `R`). -/
noncomputable def rdepth (F : Finset (Sym2 (Fin n))) (R : Finset (Fin n)) (v : Fin n) : ℕ :=
  sInf {k | ∃ r ∈ R, ∃ p : (RootedKruskalE.gr F).Walk v r, p.length = k}

/-- Parent map of a rooted forest (`v ∈ R` is its own parent). -/
noncomputable def fpar (F : Finset (Sym2 (Fin n))) (R : Finset (Fin n)) (v : Fin n) : Fin n :=
  if v ∈ R then v else
    if h : ∃ u, s(v, u) ∈ F ∧ rdepth F R u + 1 = rdepth F R v then h.choose else v

/-- `parR`: parent map of `F_root = kruskalRooted d S_root`. -/
noncomputable def parR (R : Finset (Fin n)) : Fin n → Fin n := fpar (RootedKruskalE.kruskalRooted d R) R

/-- The algorithm's orientation as one rooted tree: `parR`, and every other root hangs from `z`. Defined by
choice (it is unique when it exists); the trivial star at `z` otherwise. -/
noncomputable def ftree (R : Finset (Fin n)) (par : Fin n → Fin n) (z : Fin n) : MTSP814E.RTree (Fin n) :=
  if h : ∃ T : MTSP814E.RTree (Fin n), T.root = z ∧ (∀ v, v ∉ R → T.par v = par v) ∧
      (∀ r ∈ R, r ≠ z → T.par r = z) then h.choose
  else ⟨fun _ => z, z, rfl, fun _ => ⟨1, rfl⟩⟩

end Base

section Loop
variable (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ)

/-- Greedy `r`-net relative to `S`: scan `0, …, n-1`, add `v` if it is `> r` from `S ∪ N`. -/
noncomputable def greedyNet (S : Finset (Fin n)) (r : ℝ) : Finset (Fin n) :=
  (List.finRange n).foldl (fun N v => if ∀ u ∈ S ∪ N, r < d v u then insert v N else N) ∅

/-- Exponent after `k` refinements: `a = a₀ / 10^k`. -/
noncomputable def expo (k : ℕ) : ℝ := P.a0 / 10 ^ k

/-- `r = M̂ n^{-1 + a/10}`. -/
noncomputable def radius (n : ℕ) (k : ℕ) : ℝ := Mhat / n * npow n (expo P k / 10)

/-- Result of the loop. -/
inductive LoopOut (n : ℕ) : Type
  | early (v : ℝ)
  | fin (S N : Finset (Fin n)) (k : ℕ)
  | fail

/-- The loop with fuel: early return if `K(S) > (1+ε)M̂/2`; else add the net while it raises `K(S)` by
`≥ εM̂`. -/
noncomputable def loop : ℕ → Finset (Fin n) → ℕ → LoopOut n
  | 0, _, _ => .fail
  | f + 1, S, k =>
    if (1 + P.ε) / 2 * Mhat < cutLP d S then .early (cutLP d S) else
      if P.ε * Mhat ≤ cutLP d (S ∪ greedyNet d S (radius P Mhat n k)) - cutLP d S then
        loop f (S ∪ greedyNet d S (radius P Mhat n k)) (k + 1)
      else .fin S (greedyNet d S (radius P Mhat n k)) k

end Loop

/-- The data fixed before the cell decomposition (`ω_b`-measurable). -/
structure Stage (n : ℕ) where
  S : Finset (Fin n)
  N : Finset (Fin n)
  k : ℕ
  r : ℝ
  θ : ℝ
  ℓ : ℝ
  σ : ℝ
  na : ℝ
  lam : ℝ
  Q : ℝ
  Sroot : Finset (Fin n)
  Ssplit : Finset (Fin n)
  parR : Fin n → Fin n
  tree : MTSP814E.RTree (Fin n)

/-- Outcome of the base phase. -/
inductive Outcome (n : ℕ) : Type
  | early (v : ℝ)
  | fail
  | run (St : Stage n)

section Outcome
variable (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ)

/-- The two points `0, 1` (added to the starting set of the loop, so that every run stage has
`|S| ≥ 2`; with `|S| ≤ 1` no core/cell decomposition exists). -/
def fixTwo (n : ℕ) : Finset (Fin n) := univ.filter (fun v : Fin n => (v : ℕ) < 2)

/-- The base phase as a function of `ω_b` (fails if `n < 2`; the loop starts from
`S_root ∪ S_split ∪ {0, 1}`). -/
noncomputable def outcome (ωb : ΩB P n) : Outcome n :=
  let S0 : Finset (Fin n) := ptsOf ωb.1
  let S1 : Finset (Fin n) := ptsOf ωb.2.1
  let R := Sroot d S0 S1
  let Ssp : Finset (Fin n) := ptsOf ωb.2.2
  if hR : R.Nonempty ∧ 2 ≤ n then
    match loop P d Mhat P.fuel (R ∪ Ssp ∪ fixTwo n) 0 with
    | .early v => .early v
    | .fail => .fail
    | .fin S N k =>
      let a := expo P k
      let pr := parR d R
      .run { S := S, N := N, k := k, r := radius P Mhat n k, θ := P.ε * Mhat,
             ℓ := Mhat / n * npow n (a / 2), σ := P.ε * Mhat / (100 * n), na := npow n a,
             lam := P.lam, Q := P.Q, Sroot := R, Ssplit := Ssp, parR := pr,
             tree := ftree R pr (R.min' hR.1) }
  else .fail

end Outcome

/-- The (subdivided) computed core with the map `q` and the mesh. -/
structure ACore (n : ℕ) where
  m : ℕ
  C : WeightedTree (Fin m)
  q : Fin n → Fin m
  μ : ℝ

/-- Laws of the computed core: non-expansive `q`, leaves are terminals,
`w(C) = K(S)`, mesh `μ ≤ r/100`. -/
structure ACoreLaw {n : ℕ} (d : Fin n → Fin n → ℝ) (St : Stage n) (Co : ACore n) : Prop where
  hq : ∀ u v, Co.C.dist (Co.q u) (Co.q v) ≤ d u v
  hleaf : ∀ c, (∀ y₁ y₂, Co.C.G.Adj c y₁ → Co.C.G.Adj c y₂ → y₁ = y₂) → ∃ s ∈ St.S, Co.q s = c
  hCw : ∑ f ∈ Co.C.G.edgeFinset, Co.C.w f = cutLP d St.S
  hmesh : ∀ f ∈ Co.C.G.edgeSet, Co.C.w f ≤ Co.μ
  hμ : 0 < Co.μ ∧ Co.μ ≤ St.r / 100

/-- A cell decomposition of the core (data part). -/
structure ACells {n : ℕ} (Co : ACore n) where
  cells : Finset (Finset (Fin Co.m))
  buffer : Finset (Finset (Fin Co.m))
  cellOf : Fin n → Finset (Fin Co.m)
  hcellOf : ∀ v, cellOf v ∈ cells

/-- Laws of a cell decomposition. -/
structure ACellsLaw {n : ℕ} {Co : ACore n} (Δ : ACells Co) : Prop where
  hbuf : Δ.buffer ⊆ Δ.cells
  hconn : ∀ P ∈ Δ.cells, (Co.C.G.induce (P : Set (Fin Co.m))).Preconnected
  hedge : ∀ a b, Co.C.G.Adj a b → ∃! P, P ∈ Δ.cells ∧ a ∈ P ∧ b ∈ P
  hcellEdge : ∀ P ∈ Δ.cells, ∃ a b, Co.C.G.Adj a b ∧ a ∈ P ∧ b ∈ P
  hq : ∀ v, Co.q v ∈ Δ.cellOf v
  hint : ∀ P ∈ Δ.cells, P ∉ Δ.buffer → ∃ p₁ p₂, p₁ ≠ p₂ ∧ P = (Co.C.path p₁ p₂).support.toFinset ∧
    ∀ p, (p ∈ P ∧ ∃ R ∈ Δ.cells, R ≠ P ∧ p ∈ R) ↔ (p = p₁ ∨ p = p₂)

namespace Stage
variable {n : ℕ} (St : Stage n)

/-- `F_split`. -/
noncomputable def Fsp : Finset (Fin n) := MTSPFRE.Fsplit St.parR St.Sroot St.Ssplit

/-- Top vertex of a cell fragment (w.r.t. `parR`). -/
noncomputable def ftop (F : Finset (Fin n)) : Fin n :=
  if h : ∃ v ∈ F, St.parR v ∉ F then h.choose else St.tree.root

/-- Root `o_F` = `parR` of the top. -/
noncomputable def froot (F : Finset (Fin n)) : Fin n := St.parR (St.ftop F)

/-- Discretized weight `a_F` of one fragment shortening. -/
noncomputable def aF (t : Fin n → ℝ) : ℝ := ∑ x, St.σ * (MTSP811E.discretize St.σ t x : ℝ)

end Stage

namespace ACells
variable {n : ℕ} {Co : ACore n} (Δ : ACells Co) (d : Fin n → Fin n → ℝ) (St : Stage n)

abbrev Idx : Type := {P : Finset (Fin Co.m) // P ∈ Δ.cells}
def nodes : Δ.Idx → Finset (Fin Co.m) := Subtype.val
def cell (v : Fin n) : Δ.Idx := ⟨Δ.cellOf v, Δ.hcellOf v⟩

noncomputable def ports : Finset (Fin Co.m) :=
  univ.filter (fun p => ∃ P ∈ Δ.cells, ∃ R ∈ Δ.cells, P ≠ R ∧ p ∈ P ∧ p ∈ R)

def Port (P : Δ.Idx) (p : Fin Co.m) : Prop := MTSPGLE.IsPort Δ.nodes P p
noncomputable def wP (P : Δ.Idx) : ℝ := MTSPRCE.cellWeight Co.C Δ.nodes P
noncomputable def VP (P : Δ.Idx) : Finset (Fin n) := univ.filter (fun v => Δ.cell v = P)
noncomputable def pop (P : Δ.Idx) : ℕ := (Δ.VP P).card
noncomputable def mPc (P : Δ.Idx) : ℝ := MTSPPME.mP d Co.C Co.q Δ.nodes Δ.cell P

/-- Contracted: buffer, highly populated, or MSF-heavy (§7). -/
def Contracted (P : Δ.Idx) : Prop :=
  P.1 ∈ Δ.buffer ∨ St.na ≤ (Δ.pop P : ℝ) ∨ St.Q * St.ℓ < Δ.mPc d P

/-- Guarded vertex of a contracted cell (within `λ r` of a port). -/
def GuardedCon (v : Fin n) : Prop :=
  Δ.Contracted d St (Δ.cell v) ∧ ∃ p, Δ.Port (Δ.cell v) p ∧ Co.C.dist (Co.q v) p ≤ St.lam * St.r

/-- `V°`: unguarded points of contracted cells outside `F_split`. -/
noncomputable def Vo : Finset (Fin n) :=
  univ.filter (fun v => v ∉ St.Fsp ∧ Δ.Contracted d St (Δ.cell v) ∧ ¬ Δ.GuardedCon d St v)

def CFRel (a b : Fin n) : Prop :=
  a ∈ Δ.Vo d St ∧ b ∈ Δ.Vo d St ∧ Δ.cell a = Δ.cell b ∧ St.parR a = b

noncomputable def cfragOf (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun w => Relation.EqvGen (Δ.CFRel d St) u w)

noncomputable def cfrags : Finset (Finset (Fin n)) := (Δ.Vo d St).image (Δ.cfragOf d St)

/-- Index type of the cell fragments. -/
abbrev FIdx : Type := {F : Finset (Fin n) // F ∈ Δ.cfrags d St}

noncomputable def FF (j : Δ.FIdx d St) : Finset (Fin n) := insert (St.froot j.1) j.1
noncomputable def Fo (j : Δ.FIdx d St) : Fin n := St.froot j.1
noncomputable def fcell (j : Δ.FIdx d St) : Δ.Idx := Δ.cell (St.ftop j.1)

/-- `τ_P` with the algorithm's orientation `St.tree`. -/
noncomputable def tauP (t : Δ.FIdx d St → Fin n → ℝ) (P : Δ.Idx) : ℝ :=
  MTSP811E.tau (ι := {j : Δ.FIdx d St // Δ.fcell d St j = P}) St.tree d St.σ
    (fun j => Δ.FF d St j.1) (fun j => Δ.Fo d St j.1) (fun j => MTSP811E.discretize St.σ (t j.1))

/-- `Σ_{regular} K_P`. -/
noncomputable def Lreg (KP : Δ.Idx → ℝ) : ℝ :=
  ∑ P ∈ univ.filter (fun P => ¬ Δ.Contracted d St P), KP P

/-- `τ = Σ_{contracted} τ_P`. -/
noncomputable def tauTot (t : Δ.FIdx d St → Fin n → ℝ) : ℝ :=
  ∑ P ∈ univ.filter (fun P => Δ.Contracted d St P), Δ.tauP d St t P

/-- Feasible local solution of a cell ((9) + leaf condition). -/
def Feasible (P : Δ.Idx) {k : ℕ} (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin Co.m → Fin k) :
    Prop :=
  MTSPRCE.Feasible d Co.C Co.q Δ.nodes Δ.cell P t ev ep

/-- Contribution `f_v` of `v` to `A` (§9.2.1): `w_T(e_v)/w_T(F) · a_F` for `v` in the cell fragment `F`. -/
noncomputable def fA (t : Δ.FIdx d St → Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ j : Δ.FIdx d St, if v ∈ j.1 then
    d v (St.parR v) / (∑ u ∈ j.1, d u (St.parR u)) * St.aF (t j) else 0

end ACells

/-- The probabilistic interface of the random cell decomposition. -/
structure PortDensityA {n : ℕ} (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (Co : ACore n) {Ω' : Type*}
    [Fintype Ω'] (dec : Ω' → ACells Co) (ℓ δ βbuf κ : ℝ) : Prop where
  pd_path : ∀ x y : Fin Co.m,
    MTSPS8E.avg (fun ω => (((dec ω).ports.filter (fun p => p ∈ (Co.C.path x y).support)).card : ℝ)) ≤
      3 * Co.C.dist x y / ℓ + δ
  pd_ball : ∀ (x : Fin Co.m) (ρ : ℝ), 0 ≤ ρ → 2 * ρ < ℓ →
    MTSPS8E.avg (fun ω => (((dec ω).ports.filter (fun p => Co.C.dist x p ≤ ρ)).card : ℝ)) ≤ 6 * ρ / ℓ + δ
  int_len : ∀ ω (P : (dec ω).Idx), P.1 ∉ (dec ω).buffer → (dec ω).wP P ≤ ℓ
  buf_len : ∀ ω, ∑ P ∈ univ.filter (fun P : (dec ω).Idx => P.1 ∈ (dec ω).buffer), (dec ω).wP P ≤ βbuf
  int_count : ∀ ω, ((univ.filter (fun P : (dec ω).Idx => P.1 ∉ (dec ω).buffer)).card : ℝ) ≤
    cutLP d S / ℓ + κ

/-- The deterministic, data-determined parts of the algorithm.  `cg` is the bipartite double cover of the
union of the conflict graphs of the contracted cells, encoded on the representation space
`Fin (2^mU)` (smallest representations; all other codes isolated); `pot u` = the potential conflicts of `u`
(§9.2.2). -/
structure Impl (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) where
  core : Stage n → ACore n
  cells : (St : Stage n) → ΩC P n → ACells (core St)
  KP : (St : Stage n) → (ωc : ΩC P n) → (cells St ωc).Idx → ℝ
  short : (St : Stage n) → (ωc : ΩC P n) → (cells St ωc).FIdx d St → Fin n → ℝ
  cg : Stage n → ΩC P n → SimpleGraph (Fin (2 ^ P.mU n))
  pot : Stage n → ΩC P n → Fin (2 ^ P.mU n) → Finset (Fin (2 ^ P.mU n))

namespace Impl
variable {P : Par} {n : ℕ} {d : Fin n → Fin n → ℝ} (im : Impl P d)

noncomputable def Lreg (St : Stage n) (ωc : ΩC P n) : ℝ := (im.cells St ωc).Lreg d St (im.KP St ωc)
noncomputable def tau (St : Stage n) (ωc : ΩC P n) : ℝ := (im.cells St ωc).tauTot d St (im.short St ωc)

/-- **Laws** (for every stage produced by `outcome`). -/
structure Lawful (Mhat : ℝ) : Prop where
  core_law : ∀ ωb St, outcome P d Mhat ωb = .run St → ACoreLaw d St (im.core St)
  cells_law : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc, ACellsLaw (im.cells St ωc)
  cells_pd : ∀ ωb St, outcome P d Mhat ωb = .run St →
    PortDensityA d St.S (im.core St) (im.cells St) St.ℓ (6 * St.S.card / 2 ^ P.g n)
      (8 * St.ℓ * St.S.card) (4 * St.S.card)
  /-- `K_P` bounds every feasible local solution of a regular cell … -/
  KP_bound : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc (Q : (im.cells St ωc).Idx),
    ¬ (im.cells St ωc).Contracted d St Q →
    ∀ (k : ℕ) (t : WeightedTree (Fin k)) ev ep, (im.cells St ωc).Feasible d Q t ev ep →
      ∑ e ∈ t.G.edgeFinset, t.w e ≤ im.KP St ωc Q
  /-- … and is attained (the maximum). -/
  KP_attained : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc (Q : (im.cells St ωc).Idx),
    ¬ (im.cells St ωc).Contracted d St Q →
    ∃ (k : ℕ) (t : WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin (im.core St).m → Fin k),
      (im.cells St ωc).Feasible d Q t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = im.KP St ωc Q
  /-- optimal admissible fragment shortenings (10), algorithm orientation -/
  short_adm : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc j,
    MTSP811E.AdmissibleR St.tree d ((im.cells St ωc).FF d St j) ((im.cells St ωc).Fo d St j) St.lam St.r
      (im.short St ωc j)
  short_opt : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc j t',
    MTSP811E.AdmissibleR St.tree d ((im.cells St ωc).FF d St j) ((im.cells St ωc).Fo d St j) St.lam St.r t' →
      ∑ x ∈ univ.erase St.tree.root, t' x ≤ ∑ x ∈ univ.erase St.tree.root, im.short St ωc j x
  /-- the encoded conflict graph: `τ = (σ/2) µ(cg)` (`GraphMatching.fracVC_eq`) -/
  cg_tau : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    St.σ / 2 * (GraphMatching.matchingNumber (im.cg St ωc) : ℝ) = im.tau St ωc
  /-- potential conflicts contain the actual conflicts -/
  pot_sup : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc u v, (im.cg St ωc).Adj u v → v ∈ im.pot St ωc u

/-- **Laws, strengthened** (`Lawful` plus the conflict-graph laws used by the `τ̂` analysis, §9.2.2): the encoded
conflict graph is bipartite (a double cover), has at most `U* = 2M̂/σ` non-isolated vertices (segment
copies), and the potential conflicts are real conflicts (`pot u ⊆ N_cg(u)`, so with `pot_sup`,
`pot u = N_cg(u)`). -/
structure Lawful2 (Mhat : ℝ) : Prop extends im.Lawful Mhat where
  cg_bip : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    ∃ side : Fin (2 ^ P.mU n) → Bool, ∀ u v, (im.cg St ωc).Adj u v → side u ≠ side v
  cg_size : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc,
    ((univ.filter (fun u => ∃ v, (im.cg St ωc).Adj u v)).card : ℝ) ≤ 2 * Mhat / St.σ
  pot_real : ∀ ωb St, outcome P d Mhat ωb = .run St → ∀ ωc u,
    im.pot St ωc u ⊆ univ.filter ((im.cg St ωc).Adj u)

end Impl

section Ahat
variable {n : ℕ} (m s : ℕ) (b f : Fin n → ℝ)

/-- Prefix sums of the bounds `b`. -/
noncomputable def prefixB (v : Fin n) : ℝ := ∑ u ∈ univ.filter (fun u : Fin n => u ≤ v), b u

/-- The point of the `k`-th grid level `(k+1)·B/2^m` (first `v` whose prefix sum reaches it). -/
noncomputable def ipt (k : Fin (2 ^ m)) : Option (Fin n) :=
  let s := univ.filter (fun v : Fin n => ((k : ℝ) + 1) * (∑ u, b u) / 2 ^ m ≤ prefixB b v)
  if h : s.Nonempty then some (s.min' h) else none

/-- Probability of `v` under the coin-discretized importance distribution. -/
noncomputable def pmass (v : Fin n) : ℝ := ((univ.filter (fun k : Fin (2 ^ m) => ipt m b k = some v)).card : ℝ) / 2 ^ m

/-- Value of one importance sample. -/
noncomputable def ival (k : Fin (2 ^ m)) : ℝ :=
  match ipt m b k with
  | some v => f v / pmass m b v
  | none => 0

/-- **`Â`**: the mean of `s` importance samples. -/
noncomputable def Ahat (u : Tup m s) : ℝ := (∑ i, ival m b f (u i)) / s

end Ahat

section TauHat
variable {N : ℕ}

/-- `G` with the vertices of `X` removed (same vertex type). -/
def delV (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ u ∉ X ∧ v ∉ X
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

variable (G : SimpleGraph (Fin N)) (pot : Fin N → Finset (Fin N)) (thr : ℕ)

/-- After peeling with samples `f`: the removed set `X`, the discarded set `X'`, and `H = G \ (X ∪ X')`. -/
noncomputable def peelX {T : ℕ} (f : Fin T → Fin N) : Finset (Fin N) := (MTSPPEELE.run G T f).X

noncomputable def peelXp {T : ℕ} (f : Fin T → Fin N) : Finset (Fin N) :=
  univ.filter (fun e => e ∉ peelX G f ∧ thr < (pot e \ peelX G f).card)

noncomputable def peelH {T : ℕ} (f : Fin T → Fin N) : SimpleGraph (Fin N) :=
  delV G (peelX G f ∪ peelXp G pot thr f)

/-- The permutation of the edges of `H` sorting them by (rank, index). -/
noncomputable def rankPerm (H : SimpleGraph (Fin N)) {mR : ℕ} (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    Equiv.Perm (Fin H.edgeFinset.card) :=
  Tuple.sort (fun i => toLex (ρ ((RandomGreedyMIS.edgeEnum H i : H.edgeFinset) : Sym2 (Fin N)), i))

/-- Random greedy maximal matching of `H` in rank order. -/
noncomputable def rgmm (H : SimpleGraph (Fin N)) {mR : ℕ} (ρ : Sym2 (Fin N) → Fin (2 ^ mR)) :
    Finset (Sym2 (Fin N)) :=
  RandomGreedyMIS.GM H (rankPerm H ρ)

/-- One execution: `Z = |N(I)|^ + 2 µ̂_H`, with `µ̂_H` truncated to `[0, U*/2]`. -/
noncomputable def Zone (Ustar : ℝ) {T mR sV sN : ℕ} (f : Fin T → Fin N) (ρ : Sym2 (Fin N) → Fin (2 ^ mR))
    (uV : Fin sV → Fin N) (uN : Fin sN → Fin N) : ℝ :=
  let H := peelH G pot thr f
  let M := rgmm H ρ
  let muHat := min (Ustar / 2)
    ((N : ℝ) / (2 * sV) * ((univ.filter (fun i => ∃ e ∈ M, uV i ∈ e)).card : ℝ))
  let nI := (N : ℝ) / sN * ((univ.filter (fun i => uN i ∈ (MTSPPEELE.run G T f).NI)).card : ℝ)
  nI + 2 * muHat

end TauHat

section Output
variable (P : Par) {n : ℕ} (d : Fin n → Fin n → ℝ) (Mhat : ℝ) (im : Impl P d)

/-- **`τ̂`** (Claim 9.11): `σ/4 · max(0, Ẑ − εU*/4)`, `Ẑ` the mean of `reps` executions, `U* = 2M̂/σ`. -/
noncomputable def tauHat (St : Stage n) (ωc : ΩC P n) (ωt : Fin (P.reps n) → ΩT P n) : ℝ :=
  let Ustar := 2 * Mhat / St.σ
  let Zbar := (∑ i, Zone (im.cg St ωc) (im.pot St ωc) (P.thr n) Ustar (ωt i).1 (ωt i).2.1 (ωt i).2.2.1
    (ωt i).2.2.2) / P.reps n
  St.σ / 4 * max 0 (Zbar - P.ε * Ustar / 4)

/-- **`Â`** for the algorithm: bounds `b_v = d(v, S_root) + M̂/n`, contributions `f_v`. -/
noncomputable def AhatAlg (St : Stage n) (ωc : ΩC P n) (ua : Tup (P.mA n) (P.sA n)) : ℝ :=
  Ahat (P.mA n) (P.sA n) (fun v => dS d St.Sroot v + Mhat / n)
    ((im.cells St ωc).fA d St (im.short St ωc)) ua

/-- **`L̂ = max(0, Σ_reg K_P + Â − 2τ̂ − 3εM̂)`** (Algorithm 1, line 7). -/
noncomputable def Lhat (St : Stage n) (ωc : ΩC P n) (ωe : ΩE P n) : ℝ :=
  max 0 (im.Lreg St ωc + AhatAlg P d Mhat im St ωc ωe.1 - 2 * tauHat P d Mhat im St ωc ωe.2 - 3 * P.ε * Mhat)

/-- **The algorithm** as a function of the random choices.  Small instances: exact `K`. -/
noncomputable def alg (ω : Ω P n) : ℝ :=
  if n < P.n0 then cutLP d univ else
    match outcome P d Mhat ω.1 with
    | .early v => v
    | .fail => 0
    | .run St => Lhat P d Mhat im St ω.2.1 ω.2.2

/-- With the global query budget: output `0` if the query count `cost ω` exceeds `budget`
(§9.3: "we stop and return zero if a subroutine exceeds its stated query budget"). -/
noncomputable def algCut (cost : Ω P n → ℕ) (budget : ℕ) (ω : Ω P n) : ℝ :=
  if cost ω ≤ budget then alg P d Mhat im ω else 0

end Output

end MTSPS9E

end

/-! ### Part: S9v2.Base -/
section

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

/-- Upper bound for the target exponent `a` (so that `a₀ = a·10^fuel` is tiny). -/
noncomputable def amax (ε : ℝ) : ℝ := 1 / (10 ^ 6 * 10 ^ (⌈1 / ε⌉₊ + 2))

end MTSPS9E

end

/-! ### Part: S9v2.Top -/
section

open scoped Classical
set_option linter.unusedSectionVars false

namespace MTSPS9E
open SimpleGraph TreeCoverLB MetricTSPSublinear Finset

/-- **The RAM interface of Lemma 9.1** (with `Lawful2`): for the standard
parameters there are an admissible program, a coin budget `B`, a measure-preserving decoding of tapes into
random choices, a query-cost function with tail `≤ 1/12`, and a family of `Lawful2` implementations, such
that the program's output on every tape is the cut-off algorithm's value on the decoded choices, with at
most `C (n+2)^{2−a/10} log(n+2)^k` queries. -/
def RamInterface (ε a : ℝ) : Prop :=
    ∃ (Prog : SublinearSteiner.Program) (C : ℝ) (k : ℕ) (B : ℕ → ℕ)
      (dec : ∀ n, (Fin (B n) → Bool) → Ω (Par.std ε a) n)
      (im : ∀ {n : ℕ} (d : Fin n → Fin n → ℝ), Impl (Par.std ε a) d)
      (cost : ∀ {n : ℕ} (_ : Fin n → Fin n → ℝ) (_ : ℝ), Ω (Par.std ε a) n → ℕ) (budget : ℕ → ℕ),
      SublinearSteiner.Admissible Prog ∧
      (∀ n (E : Ω (Par.std ε a) n → Prop),
        ((Finset.univ.filter (fun tape : Fin (B n) → Bool => E (dec n tape))).card : ℝ) =
          prob E * 2 ^ (B n)) ∧
      ∀ (n : ℕ) (d : Fin n → Fin n → ℝ), DoublingMST.IsMetric d → ∀ Mhat : ℝ,
        DoublingMST.mstWeight d ≤ Mhat → Mhat ≤ 2 * DoublingMST.mstWeight d →
        (im d).Lawful2 Mhat ∧
        prob (fun ω => budget n < cost d Mhat ω) ≤ 1 / 12 ∧
        ∀ tape : Fin (B n) → Bool,
          (runWithEstimate Prog d Mhat tape (B n)).output =
            some (algCut (Par.std ε a) d Mhat (im d) (cost d Mhat) (budget n) (dec n tape)) ∧
          ((runWithEstimate Prog d Mhat tape (B n)).queries : ℝ) ≤
            C * ((n : ℝ) + 2) ^ (2 - a / 10) * Real.log ((n : ℝ) + 2) ^ k

end MTSPS9E

end


