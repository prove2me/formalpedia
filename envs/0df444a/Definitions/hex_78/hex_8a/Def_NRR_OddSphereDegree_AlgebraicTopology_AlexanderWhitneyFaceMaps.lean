-- Prove2me | Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
-- name    : NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:04:31.124891+00:00
-- url     : https://prove2.me/theorems/788adc98-8203-4c60-bea4-04f1822eb21a
-- title:
--   Alexander Whitney Face Maps
-- statement:
--   Definitions and structural lemmas for Alexander Whitney Face Maps, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyFaceMaps.lean

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
namespace SphereOddDegree.AlexanderWhitney
theorem awDegLeft (p q : ℕ) : (⦋p + 1 + q⦌ : SimplexCategory) = ⦋p + q + 1⦌ := by
  rw [Nat.succ_add]
def awCastLeft (p q : ℕ) : (⦋p + 1 + q⦌ : SimplexCategory) ⟶ ⦋p + q + 1⦌ :=
  eqToHom (awDegLeft p q)
noncomputable def faceSimplex (X : TopCat.{0}) (n : ℕ) (k : Fin (n + 2))
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋n + 1⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋n⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (SimplexCategory.δ k).op σ
end SphereOddDegree.AlexanderWhitney


