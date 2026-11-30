-- Prove2me | solution 1 for SphereOddDegree.mulMap_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:42.913037+00:00
-- url     : https://prove2.me/submissions/137fe5e9-1554-4055-9779-7d8562f19780

import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Theorems.hex_a6.hex_72.Thm_SphereOddDegree_mulMap_pow

set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {M : Type*} [Monoid M] {φ : M → M}
    (hmul : ∀ a b, φ (a * b) = φ a * φ b) (hone : φ 1 = 1) {a : M}
    (ha : φ a = a) (n : ℕ) : φ (a ^ n) = a ^ n := by
  rw [mulMap_pow hmul hone, ha]
end SphereOddDegree
