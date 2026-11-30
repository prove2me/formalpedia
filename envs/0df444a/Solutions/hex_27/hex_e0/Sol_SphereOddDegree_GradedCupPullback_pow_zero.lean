-- Prove2me | solution 1 for SphereOddDegree.GradedCupPullback.pow_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:58.846503+00:00
-- url     : https://prove2.me/submissions/e3536832-e991-4d77-ae0d-e59e95996b32

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}
namespace SphereOddDegree.GradedCupPullback
theorem _root_.solution (G : GradedCupPullback A) (x : A 1) : G.pow x 0 = G.one := rfl
end SphereOddDegree.GradedCupPullback
