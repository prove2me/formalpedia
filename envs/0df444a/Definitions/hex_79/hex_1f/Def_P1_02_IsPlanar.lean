-- Prove2me | Definitions.hex_79.hex_1f.Def_P1_02_IsPlanar
-- name    : P1_02_IsPlanar
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-07T01:03:57.56843+00:00
-- url     : https://prove2.me/theorems/791fe944-bee3-55d5-b4e3-2e7dbe633237
-- title:
--   IsPlanar

import Mathlib

namespace P1_02
open SimpleGraph

/-- Planarity (a definition supplied for the formal statement; the paper does not print one).
`G` has a drawing in the plane `ℝ²`: distinct vertices go to distinct points, each edge is a
simple arc (a continuous injective image of `[0,1]`) joining the points of its two ends, the
interior of an edge contains no vertex, and the interiors of distinct edges are disjoint. -/
def IsPlanar {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (p : W → EuclideanSpace ℝ (Fin 2)) (γ : Sym2 W → unitInterval → EuclideanSpace ℝ (Fin 2)),
    Function.Injective p ∧
    (∀ u v, G.Adj u v →
      Continuous (γ s(u, v)) ∧ Function.Injective (γ s(u, v)) ∧
      ((γ s(u, v) 0 = p u ∧ γ s(u, v) 1 = p v) ∨ (γ s(u, v) 0 = p v ∧ γ s(u, v) 1 = p u))) ∧
    (∀ e ∈ G.edgeSet, ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ∀ w, γ e t ≠ p w) ∧
    (∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' →
      ∀ t t' : unitInterval, t ≠ 0 → t ≠ 1 → t' ≠ 0 → t' ≠ 1 → γ e t ≠ γ e' t')
end P1_02


