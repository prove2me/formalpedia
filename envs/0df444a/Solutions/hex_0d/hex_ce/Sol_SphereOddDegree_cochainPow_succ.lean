-- Prove2me | solution 1 for SphereOddDegree.cochainPow_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:51:52.848002+00:00
-- url     : https://prove2.me/submissions/47992d55-88c0-4988-b8af-f5bf327c001b

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct

set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {R : Type} [CommRing R] {Z : TopCat.{0}}
    (φ : singularCochainGroup R Z 1) (n : ℕ) :
    cochainPow φ (n + 1) = cochainCup n 1 (cochainPow φ n) φ := rfl
end SphereOddDegree
