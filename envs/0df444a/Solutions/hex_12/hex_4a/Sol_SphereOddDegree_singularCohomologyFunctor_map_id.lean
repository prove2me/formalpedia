-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyFunctor_map_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:51:55.238139+00:00
-- url     : https://prove2.me/submissions/1b034cec-420a-4d73-9c52-257d0f5b0e2f

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) (X : TopCat.{0}ᵒᵖ) :
    (singularCohomologyFunctor R M n).map (𝟙 X) = 𝟙 _ :=
  (singularCohomologyFunctor R M n).map_id X
end SphereOddDegree
