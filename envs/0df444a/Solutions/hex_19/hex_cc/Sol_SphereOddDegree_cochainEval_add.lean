-- Prove2me | solution 1 for SphereOddDegree.cochainEval_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:26:57.634089+00:00
-- url     : https://prove2.me/submissions/f8fb91e9-08ff-4c31-8b27-bff21095de3b

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ ψ : singularCochainGroup R Z p) (τ : singularSimplices Z p) :
    cochainEval p (φ + ψ) τ = cochainEval p φ τ + cochainEval p ψ τ := rfl
end SphereOddDegree
