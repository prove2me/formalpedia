-- Prove2me | Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
-- name    : Dangalchev2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T03:29:36.999111+00:00
-- url     : https://prove2.me/theorems/9f6001cc-04a7-53dd-8028-4ac405d1a4c3
-- title:
--   Closeness, residual and additional closeness; complementary prisms
-- statement:
--   For a finite graph $G$, the closeness is $C(G)=\sum_i\sum_{j\ne i}2^{-d(i,j)}$ with $2^{-\infty}=0$ for unreachable pairs. The residual closeness $R(G)$ is the least closeness of $G$ minus one edge, and the additional closeness $A(G)$ is the largest closeness of $G$ plus one missing edge. The complementary prism $G\bar G$ takes a copy of $G$ and a copy of its complement $\bar G$ and joins each vertex to its own copy. $N_2(G,u)$ counts the vertices at distance exactly $2$ from $u$, and $S_n$ is the star on $n$ vertices.
-- source:
--   C. Dangalchev, Closeness of Complementary Prism Graphs, arXiv:2612.06989v1 (2026), Section 1 and the definitions before Theorem 1

import Mathlib

/-!
# Definitions for Dangalchev (2026), *Closeness of Complementary Prism Graphs*

Source: Chavdar Dangalchev, arXiv:2612.06989v1 (2026).

The closeness of a finite simple graph is `C(G) = ∑ᵢ ∑_{j ≠ i} 2^{-d(i,j)}` (equation (1)), where
`d` is the extended distance `SimpleGraph.edist` and `2^{-∞} = 0`, so unreachable pairs count `0`.
The residual closeness `R(G)` is the minimum of `C(G - e)` over the edges `e` of `G` (equation (2));
it is `⊤` when `G` has no edges. The additional closeness `A(G)` is the maximum of `C(G + e)` over the
non-edges `e` of `G` (equation (3)); it is `⊥` when `G` is complete. The complementary prism `GḠ` has
vertex set `V ⊕ V`: a copy of `G` on the left, a copy of its complement `Gᶜ` on the right, and the
matching `inl u ~ inr u`.
-/

namespace Dangalchev2026

open SimpleGraph

variable {V : Type*}

/-- The weight `2^{-d}` of an extended distance `d`, with `2^{-∞} = 0`. -/
def weight (d : ℕ∞) : ℚ := if d = ⊤ then 0 else (1 / 2 : ℚ) ^ d.toNat

/-- The closeness `C(G) = ∑ᵢ ∑_{j ≠ i} 2^{-d(i,j)}` of equation (1). -/
noncomputable def closeness [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℚ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, weight (G.edist i j)

/-- The residual closeness `R(G) = min_e C(G - e)` over the edges of `G` (equation (2)). -/
noncomputable def residual [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    WithTop ℚ :=
  G.edgeFinset.inf fun e => ((closeness (G.deleteEdges {e}) : ℚ) : WithTop ℚ)

/-- The additional closeness `A(G) = max_e C(G + e)` over the non-edges of `G` (equation (3)). -/
noncomputable def additional [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : WithBot ℚ :=
  Gᶜ.edgeFinset.sup fun e => ((closeness (G ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ)

/-- The adjacency of the complementary prism `GḠ`. -/
def prismAdj (G : SimpleGraph V) : V ⊕ V → V ⊕ V → Prop
  | .inl u, .inl v => G.Adj u v
  | .inr u, .inr v => Gᶜ.Adj u v
  | .inl u, .inr v => u = v
  | .inr u, .inl v => u = v

/-- The complementary prism `GḠ`: `G` on `inl`, its complement on `inr`, and `inl u ~ inr u`. -/
def compPrism (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj := prismAdj G
  symm := ⟨by
    intro x y h
    cases x <;> cases y
    · exact G.adj_symm h
    · exact (show _ = _ from h).symm
    · exact (show _ = _ from h).symm
    · exact Gᶜ.adj_symm h⟩
  loopless := ⟨by
    intro x h
    cases x
    · exact G.loopless.irrefl _ h
    · exact Gᶜ.loopless.irrefl _ h⟩

instance [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (compPrism G).Adj := fun x y =>
  match x, y with
  | .inl u, .inl v => inferInstanceAs (Decidable (G.Adj u v))
  | .inr u, .inr v => inferInstanceAs (Decidable (Gᶜ.Adj u v))
  | .inl u, .inr v => inferInstanceAs (Decidable (u = v))
  | .inr u, .inl v => inferInstanceAs (Decidable (u = v))

/-- `|N₂(u)|`: the number of vertices at distance exactly `2` from `u` in `G`. -/
noncomputable def n2 [Fintype V] (G : SimpleGraph V) (u : V) : ℕ :=
  (Finset.univ.filter fun v => G.edist u v = 2).card

/-- The star graph `Sₙ` on `Fin n` with centre `0` (for `n ≥ 1`). -/
abbrev star (n : ℕ) [NeZero n] : SimpleGraph (Fin n) := starGraph 0

/-- Adjacency in the path graph `Pₙ = pathGraph n` is decidable (`i ~ j ↔ |i - j| = 1`). -/
instance (n : ℕ) : DecidableRel (pathGraph n).Adj := fun _ _ =>
  decidable_of_iff _ pathGraph_adj.symm

end Dangalchev2026


