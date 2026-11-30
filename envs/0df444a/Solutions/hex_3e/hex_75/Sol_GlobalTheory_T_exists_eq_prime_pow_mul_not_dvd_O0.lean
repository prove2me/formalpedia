-- Prove2me | solution 1 for GlobalTheory.T.exists_eq_prime_pow_mul_not_dvd_O0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:28.840828+00:00
-- url     : https://prove2.me/submissions/f63f40da-f377-4b57-993b-e601125fc3b8

import Mathlib
import Definitions.hex_19.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurent
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurentStatement
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_K5_Basic_exists_eq_prime_pow_mul_not_dvd_completedLaurent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime], ∀ x : O0 p, x ≠ 0 → ∃ (k : ℕ) (y : O0 p), x = (p : O0 p) ^ k * y ∧ ¬ (p : O0 p) ∣ y := by
  first | exact @GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent | exact GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent | (intros; apply GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent <;> assumption)
end _root_.GlobalTheory.T
