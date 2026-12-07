-- Prove2me | solution 2 for SphereOddDegree.singularCohomologyFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:20:36.222203+00:00
-- url     : https://prove2.me/submissions/d22557b3-0310-4a5d-a7a4-f53711811b7e

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
theorem solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (X : TopCat.{0}ᵒᵖ) :
    (singularCohomologyFunctor R M n).map (𝟙 X) = 𝟙 _ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
