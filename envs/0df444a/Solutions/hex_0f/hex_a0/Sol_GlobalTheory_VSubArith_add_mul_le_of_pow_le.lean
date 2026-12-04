-- Prove2me | solution 1 for GlobalTheory.VSubArith.add_mul_le_of_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:33.123176+00:00
-- url     : https://prove2.me/submissions/07036e41-36b8-4197-bfdb-7490b5cca2d8

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_06.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLarge
import Theorems.hex_3e.hex_0d.Thm_GlobalTheory_VSubArith_sq_le_two_pow_add_one
import Theorems.hex_21.hex_63.Thm_GlobalTheory_VSubArith_two_mul_le_sq_add_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.VSubArith
namespace GlobalTheory.VSubArith
theorem _root_.solution : ∀ (p L m : ℕ), 2 ≤ p → ∃ M0 : ℕ, ∀ n v : ℕ, M0 ≤ n → p ^ v ≤ n → (v + m) * L ≤ n := by
  intro p L m hp
  refine ⟨L * L + 2 * m * L + 1, ?_⟩
  intro n v hn hpv
  have h2 : 2 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp v
  have hsq := sq_le_two_pow_add_one v
  have hag := two_mul_le_sq_add_sq v L
  have hx : 2 * ((v + m) * L) ≤ n + n := by nlinarith
  linarith
end GlobalTheory.VSubArith
