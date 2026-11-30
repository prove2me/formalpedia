-- Prove2me | solution 1 for SphereOddDegree.singularCochainTensorSquareMap_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:35:28.502111+00:00
-- url     : https://prove2.me/submissions/68383b86-e319-4910-8bf4-868a7ba7612c

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding

set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    singularCochainTensorSquareMap R M (𝟙 X) = 𝟙 _ := by
  rw [singularCochainTensorSquareMap, (singularCochainComplexFunctor R M).map_id]
  exact MonoidalCategory.id_tensorHom_id _ _
end SphereOddDegree
