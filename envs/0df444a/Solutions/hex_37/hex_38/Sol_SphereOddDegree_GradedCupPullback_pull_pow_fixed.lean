-- Prove2me | solution 1 for SphereOddDegree.GradedCupPullback.pull_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:01.769789+00:00
-- url     : https://prove2.me/submissions/03c21f80-2ed5-401b-a722-0928b79c403a

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Theorems.hex_7c.hex_04.Thm_SphereOddDegree_GradedCupPullback_pull_pow

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
open SphereOddDegree.GradedCupPullback
variable {A : ℕ → Type*}
namespace SphereOddDegree.GradedCupPullback
theorem _root_.solution (G : GradedCupPullback A) {x : A 1} (hx : G.pull x = x) (n : ℕ) :
    G.pull (G.pow x n) = G.pow x n := by rw [pull_pow, hx]
end SphereOddDegree.GradedCupPullback
