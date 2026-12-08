-- Prove2me | Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
-- name    : FTQLPhases_Lattice
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:49.23181+00:00
-- url     : https://prove2.me/theorems/4e74e429-8bee-564d-805b-4ca9bad74068
-- title:
--   Site graphs of $D$-dimensional lattices, ranges, connected components, geometric locality (Definition 12)
-- statement:
--   The system lattice of the $k$-th system is its site graph $G_k$ on the qudits (edges join geometrically adjacent qudits), with extended graph distance. A region has range $r$ if its diameter is at most $r$. A family is a family of $D$-dimensional lattices if every site has at most $z$ nearest neighbours, every ball of radius $R\ge1$ holds at most $\gamma R^D$ sites (Eqs. (41), (D7)), and $n_k\to\infty$.
--
--   Appendix C: a vertex set is connected if the induced subgraph is connected; $C$ is a maximal connected component of $S$; $A,B$ are mutually disconnected if disjoint and joined by no edge.
--
--   Definition 12: a finite family (multiset) of operators is $(v_q,v_s)$ geometrically local if each is supported within a ball of volume $\le v_q$ and each qudit lies in the support of at most $v_s$ of them.
--
--   **Formalization Note** A range-$r$ gate spreads a support by at most $r$ per layer, the convention of Appendix D (supports after $t$ layers lie in balls of radius $rt$, Eq. (D6)). Graph and Euclidean distances on a regular lattice agree up to lattice constants, absorbed in $\gamma$.
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Section II, p. 3; Eq. (41), p. 12; Appendix C, p. 29; Appendix D, pp. 31-32; Definition 12, p. 20

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic

/-!
# Lattices, ranges, and graph notions

Coane, Gu, Kubica, arXiv:2609.39879v1, Section II (p. 3), Eq. (41) and Appendix D (pp. 12, 31-32),
Appendix C (p. 29), Definition 12 (p. 20).

**Formalization Note.**
* The system lattice of the `k`-th system is its site graph `G k` on the qudits `V k`: an edge
  links geometrically adjacent qudits. Distances are the extended graph distance `edist`
  (`⊤` between different components). A region has range `r` when its diameter is at most `r`; a
  gate of range `r` therefore spreads a support by at most `r` per layer, which is the convention
  of Appendix D (Eq. (D6): after `t` layers the support lies in balls of radius `r t`).
* `IsLatticeFamily G D z γ`: a family of `D`-dimensional lattices, with every site having at most
  `z` nearest neighbours and every ball of radius `R ≥ 1` holding at most `γ R^D` sites (Eqs. (41),
  (D7)); the sizes `n k = |V k|` grow without bound (families of growing size, p. 3).
* Appendix C graph notions: connected subsets, maximal connected components, mutually
  disconnected subsets.
-/

open Matrix

namespace FTQLPhases

section Graph

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A finite set of vertices is connected (one can traverse edges inside it between any two of its
vertices). The empty set is not connected. -/
def IsConnSet (G : SimpleGraph W) (A : Finset W) : Prop :=
  (G.induce (A : Set W)).Connected

/-- `C` is a maximal connected component of `S` (Appendix C). -/
def IsMaxConnComp (G : SimpleGraph W) (S C : Finset W) : Prop :=
  C ⊆ S ∧ IsConnSet G C ∧ ∀ C' : Finset W, C ⊆ C' → C' ⊆ S → IsConnSet G C' → C' = C

/-- Two vertex sets are mutually disconnected: disjoint, and no edge joins them (Appendix C). -/
def MutDisconnected (G : SimpleGraph W) (A B : Finset W) : Prop :=
  Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v

/-- Diameter of `A` in the graph metric is at most `r`. -/
def DiamLE (G : SimpleGraph W) (A : Finset W) (r : ℕ) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, G.edist u v ≤ (r : ℕ∞)

/-- The ball of radius `R` about `v`. -/
noncomputable def ball (G : SimpleGraph W) (v : W) (R : ℕ) : Finset W := by
  classical exact Finset.univ.filter (fun w => G.edist v w ≤ (R : ℕ∞))

/-- Number of neighbours of `v`. -/
noncomputable def nbrCount (G : SimpleGraph W) (v : W) : ℕ := by
  classical exact (Finset.univ.filter (fun w => G.Adj v w)).card

end Graph

section LatticeFamily

variable {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)]

/-- A family of `D`-dimensional lattices: at most `z` nearest neighbours per site, at most
`γ R^D` sites in every ball of radius `R ≥ 1`, and system sizes growing without bound. -/
def IsLatticeFamily (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) : Prop :=
  (∀ k (v : V k), nbrCount (G k) v ≤ z) ∧
  (∀ k (v : V k) (R : ℕ), 1 ≤ R → ((ball (G k) v R).card : ℝ) ≤ γ * (R : ℝ) ^ D) ∧
  Filter.Tendsto (famSize V) Filter.atTop Filter.atTop

/-- Definition 12: a finite family of operators `O : ι → Op` is `(vq, vs)` geometrically local if
each operator is supported within a ball of volume at most `vq`, and each qudit is in the support
of at most `vs` of them (multisets are families with repetitions). -/
def IsGeomLocal {W : Type} [Fintype W] [DecidableEq W] {d : ℕ} [NeZero d] (G : SimpleGraph W)
    {ι : Type} [Fintype ι] (O : ι → Op W d) (vq vs : ℝ) : Prop :=
  (∀ i, ∃ (c : W) (R : ℕ), opSupp (O i) ⊆ ball G c R ∧ ((ball G c R).card : ℝ) ≤ vq) ∧
  (∀ q : W, ((Finset.univ.filter (fun i => q ∈ opSupp (O i))).card : ℝ) ≤ vs)

end LatticeFamily

end FTQLPhases


