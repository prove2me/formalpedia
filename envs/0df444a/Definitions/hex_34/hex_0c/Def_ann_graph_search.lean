-- Prove2me | Definitions.hex_34.hex_0c.Def_ann_graph_search
-- name    : ann_graph_search
-- status  : Definition
-- author  : @avi
-- created : 2026-12-03T02:26:15.240026+00:00
-- url     : https://prove2.me/theorems/340c131e-638e-5e2b-b995-1b6065e85c88
-- title:
--   Graph-based nearest-neighbour search: greedy routing, DiskANN, covering gadgets
-- statement:
--   Shared vocabulary for three papers on graph-based nearest-neighbour search. It builds on `Def_navigability`: a finite point type $V$, a distance $d : V \times V \to \mathbb{R}$ with $d(p,p)=0$ and $d(p,r)>0$ for $p \ne r$, and directed graphs $G$ given by out-neighbourhoods $N(p)$, with $|E| = \sum_p |N(p)|$.
--
--   **Tie-broken greedy routing** (Diwan et al., Algorithm 1). Fix a linear order on $V$.
--   - $a$ **precedes** $b$ towards target $t$ if $d(a,t) < d(b,t)$, or $d(a,t) = d(b,t)$ and $a < b$.
--   - A greedy **step** from $x$ goes to the out-neighbour $y$ of $x$ that is minimal in this order, provided $y$ precedes $x$.
--   - The search **halts** at $x$ when no out-neighbour of $x$ precedes $x$.
--   - $G$ is **navigable** (Definition 3) if, for all $s$ and $t$, greedy search from $s$ towards $t$ halts at $t$.
--   - `pmOne` sends a bit to $\pm 1$, and `hypercubeDist` is the Euclidean distance between the rows of a $\pm1$ matrix.
--   - `HasWalk G m u v` means there is a walk with exactly $m$ edges from $u$ to $v$.
--
--   **Navigable neighbourhoods and the set-cover gadget** (Conway et al.).
--   - $N$ is a **navigable neighbourhood** of $p$ if every $q \ne p$ has some $p' \in N$ with $d(p',q) < d(p,q)$.
--   - The reduction of Section 5.2 has element points $p_i$, set points $p_{S_j}$, a centroid $c$ and solution points. Distances between distinct points are:
--     - element–set: $1$ if $i \in S_j$, else $2$;
--     - set–set: $1$;
--     - solution–solution: $3/2$;
--     - solution–centroid: $1$;
--     - all other pairs: $2$.
--
--   **Metric-space notions** (Indyk & Xu). Here the points are $x : V \to X$ in a metric space.
--   - $G$ is **$\alpha$-shortcut reachable** (Definition 3.1) if, for all $p \ne q$, either $(p,q)\in E$ or some out-neighbour $p'$ of $p$ has $\alpha\, D(p',q) \le D(p,q)$.
--   - **RobustPruning$(p, V\setminus\{p\}, \alpha)$** with no degree limit scans candidates in increasing distance from $p$, breaking ties by index. A candidate $v$ is kept iff no previously kept $u$ prunes it, where $u$ prunes $v$ when $\alpha D(u,v) \le D(p,v)$.
--   - The **slow-preprocessing DiskANN graph** joins every $p$ to the output of RobustPruning at $p$.
--   - A **greedy run with $L=1$** towards a query $y\in X$ moves at each step to, or stays at, a point closest to $y$ among the current vertex and its out-neighbours. Ties may be broken arbitrarily.
--   - The data points have **doubling constant $\le C$** if, for every data point $p$ and $r>0$, the data points in the closed ball $B(x_p, 2r)$ are covered by $C$ balls of radius $r$ centred at data points.
--
--   **Formalization Note.** Distances keep the convention of `Def_navigability`: `d a t` is the distance from point `a` to target `t`. RobustPruning uses the non-strict pruning rule of the paper's Algorithm 1. Doubling balls are centred at data points; the paper allows arbitrary centres.
-- source:
--   Diwan, Gou, Musco, Musco, Suel (2024), Navigable Graphs for High-Dimensional Nearest Neighbor Search: Constructions and Limits, NeurIPS 2024, Algorithm 1 and Definition 3; Indyk & Xu (2023), Worst-case Performance of Popular Approximate Nearest Neighbor Search Implementations: Guarantees and Limitations, NeurIPS 2023, https://arxiv.org/abs/2310.19126, Section 2, Definition 3.1, Algorithms 1, 2 and 4; Conway et al. (2025), Efficiently Constructing Sparse Navigable Graphs, https://arxiv.org/abs/2507.13296, Definition 4 and Section 5.2

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

/-!
# Graph-based nearest-neighbour search: shared definitions

Builds on `Definitions.Def_navigability` (distances `d : V → V → ℝ`, graphs `Graph V := V → Finset V`,
`numEdges`, `IsNavigable`).  Convention as there: `d a t` is the distance from point `a` to target `t`.

* Tie-broken greedy routing (Diwan, Gou, Musco, Musco, Torsten, NeurIPS 2024, Algorithm 1 / Def. 3).
* α-shortcut reachability, slow-preprocessing DiskANN, greedy search with beam width `L = 1`,
  doubling constants (Indyk & Xu, NeurIPS 2023).
-/

namespace Navigability

variable {V : Type*}

/-! ### Tie-broken greedy routing -/

/-- Rank order with respect to target `t`: `a` precedes `b` if `a` is strictly closer to `t`, or
equally close with a smaller index.  (The order of the permutation `N_1(t), N_2(t), …`.) -/
def RankLT [LinearOrder V] (d : V → V → ℝ) (t a b : V) : Prop :=
  d a t < d b t ∨ (d a t = d b t ∧ a < b)

/-- A moving iteration of tie-broken greedy search towards target `t`: `y` is the rank-minimal
out-neighbour of `x`, and `y` precedes `x`. -/
def LexGreedyStep [LinearOrder V] (d : V → V → ℝ) (G : Graph V) (t x y : V) : Prop :=
  y ∈ G x ∧ (∀ z ∈ G x, z ≠ y → RankLT d t y z) ∧ RankLT d t y x

/-- Tie-broken greedy search halts at `x`: no out-neighbour of `x` precedes `x`. -/
def LexGreedyStops [LinearOrder V] (d : V → V → ℝ) (G : Graph V) (t x : V) : Prop :=
  ∀ z ∈ G x, ¬ RankLT d t z x

/-- Tie-broken greedy search from `s` towards target `t` halts at `u`. -/
def LexGreedyReturns [LinearOrder V] (d : V → V → ℝ) (G : Graph V) (s t u : V) : Prop :=
  Relation.ReflTransGen (LexGreedyStep d G t) s u ∧ LexGreedyStops d G t u

/-- Navigability in the sense of tie-broken greedy routing: from every start `s`, the search for
every target `t` halts at `t`. -/
def IsLexNavigable [LinearOrder V] (d : V → V → ℝ) (G : Graph V) : Prop :=
  ∀ s t, LexGreedyReturns d G s t t

/-- `±1` encoding of a bit. -/
def pmOne (b : Bool) : ℝ := if b then 1 else -1

/-- Euclidean distance between the `±1` vectors encoded by the rows of `b`. -/
noncomputable def hypercubeDist {n dim : ℕ} (b : Fin n → Fin dim → Bool) (i j : Fin n) : ℝ :=
  Real.sqrt (∑ k, (pmOne (b i k) - pmOne (b j k)) ^ 2)

/-- A walk with exactly `m` edges from `u` to `v` in `G`. -/
def HasWalk (G : Graph V) (m : ℕ) (u v : V) : Prop :=
  ∃ w : Fin (m + 1) → V, w 0 = u ∧ w (Fin.last m) = v ∧
    ∀ i : Fin m, w i.succ ∈ G (w i.castSucc)

/-! ### Navigable neighbourhoods and the set-cover gadget (Conway et al. 2025, §5) -/

/-- `N` is a navigable neighbourhood of `p`: every other point `q` has some `p' ∈ N` strictly
closer to `q` than `p` is.  (`G` is navigable iff every `G p` is a navigable neighbourhood of `p`.) -/
def IsNavigableNeighborhood (d : V → V → ℝ) (p : V) (N : Finset V) : Prop :=
  ∀ q, q ≠ p → ∃ p' ∈ N, d p' q < d p q

/-- Points of the set-cover reduction: element points, set points, the centroid, and solution
points. -/
inductive CoverPt (n m s : ℕ)
  | elt (i : Fin n)
  | set (j : Fin m)
  | cen
  | sol (k : Fin s)
  deriving DecidableEq, Fintype

/-- The distance of the general-metric reduction for the set system `mem` (`mem i j` iff element
`i` lies in set `j`): element–set `1` if `i ∈ S_j` else `2`; set–set `1`; solution–solution `3/2`;
solution–centroid `1`; every other pair of distinct points `2`. -/
noncomputable def coverDist {n m s : ℕ} (mem : Fin n → Fin m → Bool) :
    CoverPt n m s → CoverPt n m s → ℝ
  | .elt i, .elt i' => if i = i' then 0 else 2
  | .elt i, .set j => if mem i j then 1 else 2
  | .set j, .elt i => if mem i j then 1 else 2
  | .set j, .set j' => if j = j' then 0 else 1
  | .sol k, .sol k' => if k = k' then 0 else 3 / 2
  | .sol _, .cen => 1
  | .cen, .sol _ => 1
  | .cen, .cen => 0
  | _, _ => 2

/-! ### Points in a metric space -/

section Metric

variable {X : Type*} [MetricSpace X]

/-- `G` is `α`-shortcut reachable for the points `x`: for all `p ≠ q`, either `p → q` is an edge or
some out-neighbour `p'` of `p` satisfies `α · D(p', q) ≤ D(p, q)`. -/
def IsShortcutReachable (x : V → X) (G : Graph V) (α : ℝ) : Prop :=
  ∀ p q, q ≠ p → q ∈ G p ∨ ∃ p' ∈ G p, α * dist (x p') (x q) ≤ dist (x p) (x q)

/-- `U` is the output of RobustPruning`(p, V \ {p}, α)` with no degree limit: candidates are
processed in increasing order of distance to `p` (ties by index); a candidate is kept iff no
previously kept `u` prunes it, where `u` prunes `v` when `α · D(u, v) ≤ D(p, v)`. -/
def IsRobustPruneOutput [LinearOrder V] (x : V → X) (α : ℝ) (p : V) (U : Finset V) : Prop :=
  p ∉ U ∧ ∀ v, v ≠ p → (v ∈ U ↔
    ∀ u ∈ U, RankLT (fun a b => dist (x a) (x b)) p u v →
      dist (x p) (x v) < α * dist (x u) (x v))

/-- `G` is the graph built by the slow-preprocessing version of DiskANN: every vertex is joined to
the output of RobustPruning on all other vertices. -/
def IsSlowDiskANNGraph [LinearOrder V] (x : V → X) (α : ℝ) (G : Graph V) : Prop :=
  ∀ p, IsRobustPruneOutput x α p (G p)

/-- `v` is a run of greedy search with beam width `L = 1` towards query `y`: at every step the
search moves to (or stays at) a point closest to `y` among the current vertex and its
out-neighbours.  The start `v 0` is arbitrary.  Ties may be resolved arbitrarily at every step,
so among equally close candidates the run may stay or move (even back and forth); the distance to
`y` never increases. -/
def IsGreedyRunL1 (x : V → X) (G : Graph V) (y : X) (v : ℕ → V) : Prop :=
  ∀ i, (v (i + 1) = v i ∨ v (i + 1) ∈ G (v i)) ∧
    dist (x (v (i + 1))) y ≤ dist (x (v i)) y ∧
    ∀ w ∈ G (v i), dist (x (v (i + 1))) y ≤ dist (x w) y

/-- The point set `x` has doubling constant at most `C`: every ball of radius `2r` centred at a
data point is covered (on the data points) by `C` balls of radius `r` centred at data points. -/
def HasDoublingConstant (x : V → X) (C : ℕ) : Prop :=
  ∀ p, ∀ r > 0, ∃ S : Finset V, S.card ≤ C ∧
    ∀ v, dist (x v) (x p) ≤ 2 * r → ∃ s ∈ S, dist (x v) (x s) ≤ r

end Metric

end Navigability


