-- Prove2me | Definitions.hex_0a.hex_22.Def_OrderTrotter_Digraph
-- name    : OrderTrotter_Digraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:11.42588+00:00
-- url     : https://prove2.me/theorems/0a228f8d-9048-5124-a936-b7fe0ab2effb
-- title:
--   Weighted finite digraphs: walks, closed walks, mean weights, the minimum cycle mean, repeated cycles, and the de Bruijn graph
-- statement:
--   A directed multigraph is given by source and target maps $E\to V$; a walk with $N$ edges is $e_0,\dots,e_{N-1}$ with $\mathrm{tgt}(e_i)=\mathrm{src}(e_{i+1})$, closed if $N\ge1$ and it returns to its start. Its mean weight is $\frac1N\sum_iw(e_i)$. The minimum cycle mean is the infimum of the mean weights of closed walks; $m_N$ is the minimum mean weight of a walk with exactly $N$ edges. Repeating a closed walk $C$ and truncating after $N$ edges gives a walk with $N$ edges. The de Bruijn graph of Definition 8 has vertices $\{0,1\}^{p-1}$ and one edge per $p$-bit string $s$, from $(s_1,\dots,s_{p-1})$ to $(s_2,\dots,s_p)$.
--
--   **Formalization Note** The residual-graph minimum-mean-cycle definitions on the platform (`FlowAllocationGames_UnitRanking_minMeanCycle`) are specific to flows and are not reused.
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Definitions 8-9 and Lemma 7, pp. 13-14

import Mathlib

set_option autoImplicit false

/-!
Weighted finite directed graphs, walks, cycle means and the de Bruijn graph
(arXiv:2610.03672v1, Section V, Definition 8 and Lemma 7, pp. 13-14).

A directed multigraph is given by a vertex type `V`, an edge type `E` and source/target maps
`src tgt : E → V`; edge weights are `w : E → ℝ`. A walk with `N` edges is `e : Fin N → E` with
`tgt (e i) = src (e (i+1))`; it is closed if moreover `N ≥ 1` and `tgt (e (N−1)) = src (e 0)`.
-/

namespace OrderTrotter

variable {V E : Type*}

/-- `e` is a walk: consecutive edges are incident (`tgt e_i = src e_{i+1}`). -/
def IsWalk (src tgt : E → V) {N : ℕ} (e : Fin N → E) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < N), tgt (e ⟨i, by omega⟩) = src (e ⟨i + 1, hi⟩)

/-- `e` is a closed walk (a cycle in the sense of the paper): a walk with at least one edge that
returns to its start. -/
def IsClosedWalk (src tgt : E → V) {N : ℕ} (e : Fin N → E) : Prop :=
  ∃ hN : 0 < N, IsWalk src tgt e ∧ tgt (e ⟨N - 1, by omega⟩) = src (e ⟨0, hN⟩)

/-- The mean weight `(∑_i w(e_i)) / N` of a walk with `N` edges. -/
noncomputable def walkMean (w : E → ℝ) {N : ℕ} (e : Fin N → E) : ℝ :=
  (∑ i, w (e i)) / N

/-- The minimum cycle mean: the infimum of the mean weights of closed walks (for a finite graph
with a cycle it is attained by a simple cycle). -/
noncomputable def minCycleMean (src tgt : E → V) (w : E → ℝ) : ℝ :=
  sInf {m : ℝ | ∃ (N : ℕ) (e : Fin N → E), IsClosedWalk src tgt e ∧ m = walkMean w e}

/-- The minimum mean weight of a walk with exactly `N` edges (a minimum over a finite set when
`E` is finite and some walk with `N` edges exists). -/
noncomputable def minWalkMean (src tgt : E → V) (w : E → ℝ) (N : ℕ) : ℝ :=
  sInf {m : ℝ | ∃ e : Fin N → E, IsWalk src tgt e ∧ m = walkMean w e}

/-- The walk with `N` edges formed by the first `N` edges of `C, C, C, …` (repeating the closed
walk `C` with `N₀ ≥ 1` edges). -/
def repeatWalk {N₀ : ℕ} (C : Fin N₀ → E) (hN₀ : 0 < N₀) (N : ℕ) : Fin N → E :=
  fun i => C ⟨(i : ℕ) % N₀, Nat.mod_lt _ hN₀⟩

/-- Definition 8 (de Bruijn graph of order `p`): vertices `{0,1}^{p−1}`, one edge for every
`p`-bit string `s`, from `(s_1, …, s_{p−1})` to `(s_2, …, s_p)`; source map. -/
def deBruijnSrc (p : ℕ) (s : Fin p → Bool) : Fin (p - 1) → Bool :=
  fun i => s ⟨i, by omega⟩

/-- Target map of the de Bruijn graph of Definition 8. -/
def deBruijnTgt (p : ℕ) (s : Fin p → Bool) : Fin (p - 1) → Bool :=
  fun i => s ⟨i + 1, by omega⟩

end OrderTrotter


