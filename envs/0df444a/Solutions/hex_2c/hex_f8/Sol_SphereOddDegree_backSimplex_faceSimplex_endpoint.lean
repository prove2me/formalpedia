-- Prove2me | solution 1 for SphereOddDegree.backSimplex_faceSimplex_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:40:47.624148+00:00
-- url     : https://prove2.me/submissions/3559ce65-7eb3-418c-ad97-05d47c2a5e76

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
import Theorems.hex_6a.hex_76.Thm_SphereOddDegree_AlexanderWhitney_aw_endpoint_back


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    faceSimplex X q 0 (backSimplex X p (q + 1) σ)
      = backSimplex X (p + 1) q (awCastSimplex X p q σ) := by
  unfold backSimplex faceSimplex awCastSimplex
  rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
    aw_endpoint_back p q]
end SphereOddDegree
