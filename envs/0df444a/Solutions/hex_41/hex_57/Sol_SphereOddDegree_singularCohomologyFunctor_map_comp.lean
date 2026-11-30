-- Prove2me | solution 1 for SphereOddDegree.singularCohomologyFunctor_map_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:28.169949+00:00
-- url     : https://prove2.me/submissions/584a9f35-9631-45f8-b542-e3b648a8fd30

import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda
import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y Z : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularCohomologyFunctor R M n).map (f ≫ g)
      = (singularCohomologyFunctor R M n).map f
          ≫ (singularCohomologyFunctor R M n).map g :=
  (singularCohomologyFunctor R M n).map_comp f g
end SphereOddDegree
