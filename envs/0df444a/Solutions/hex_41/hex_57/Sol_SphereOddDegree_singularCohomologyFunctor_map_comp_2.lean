-- Prove2me | solution 2 for SphereOddDegree.singularCohomologyFunctor_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:14:29.642395+00:00
-- url     : https://prove2.me/submissions/2184ce6a-4db7-4ce6-8241-bb4b6c7a981d

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCohomologyFunctor R M n).map (f ≫ g)
      = (singularCohomologyFunctor R M n).map f
          ≫ (singularCohomologyFunctor R M n).map g := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold singularCohomologyFunctor; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
