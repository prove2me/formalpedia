-- Prove2me | Definitions.hex_c2.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
-- name    : NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvarianceWrappers
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:52:41.190163+00:00
-- url     : https://prove2.me/theorems/c23306b9-7e6b-4959-a269-bcff18493098
-- title:
--   Homotopy Invariance Wrappers
-- statement:
--   Definitions and structural lemmas for Homotopy Invariance Wrappers, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/HomotopyInvarianceWrappers.lean

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
namespace SphereOddDegree
variable {X Y Z : TopCat.{0}}
noncomputable def singularChainHomotopy_precomp (h : X ⟶ Y) {f g : Y ⟶ Z}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) :
    Homotopy (singularChainℤ.map (h ≫ f)) (singularChainℤ.map (h ≫ g)) := by
  rw [singularChainℤ.map_comp, singularChainℤ.map_comp]
  exact H.compLeft _
noncomputable def singularChainHomotopy_postcomp (h : Y ⟶ Z) {f g : X ⟶ Y}
    (H : Homotopy (singularChainℤ.map f) (singularChainℤ.map g)) :
    Homotopy (singularChainℤ.map (f ≫ h)) (singularChainℤ.map (g ≫ h)) := by
  rw [singularChainℤ.map_comp, singularChainℤ.map_comp]
  exact H.compRight _
noncomputable def singularHomologyℤ_isoOfHomotopyEquiv
    (e : HomotopyEquiv ((singularChainℤ).obj X) ((singularChainℤ).obj Y)) (n : ℕ) :
    (singularHomologyℤ n).obj X ≅ (singularHomologyℤ n).obj Y :=
  e.toHomologyIso n
end SphereOddDegree


