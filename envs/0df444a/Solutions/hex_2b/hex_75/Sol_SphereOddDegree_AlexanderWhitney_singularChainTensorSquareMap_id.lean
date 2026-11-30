-- Prove2me | solution 1 for SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:23:18.361011+00:00
-- url     : https://prove2.me/submissions/ee3dc2f3-d092-4d39-b143-b471cd97117a

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney

set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree.AlexanderWhitney
theorem _root_.solution (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}) :
    singularChainTensorSquareMap R M (𝟙 X) = 𝟙 _ := by
  rw [singularChainTensorSquareMap, (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M)).map_id]
  exact MonoidalCategory.id_tensorHom_id _ _
end SphereOddDegree.AlexanderWhitney
