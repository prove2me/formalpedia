-- Prove2me | solution 1 for GlobalTheory.K5.DlogUniq.derivative_cyclotomic_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:08:20.14557+00:00
-- url     : https://prove2.me/submissions/bde53e13-6157-4e29-bbec-2e64d20b0517

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_88.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivativeCyclotomicMul
import Theorems.hex_f8.hex_71.Thm_GlobalTheory_K5_DlogUniq_aeval_xn_cyclotomic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial TrivSqZeroExt
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.DlogUniq
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5.DlogUniq
theorem _root_.solution (m : ℕ) :
    aeval (xn p (m + 1)) (derivative (cyclotomic (p ^ (m + 1)) (O0 p))) * (xn p (m + 1) ^ p ^ m - 1) =
      (p : On p (m + 1)) ^ (m + 1) * xn p (m + 1) ^ (p ^ (m + 1) - 1) := by
  have h := congrArg (fun f => aeval (xn p (m + 1)) (derivative f))
    (cyclotomic_prime_pow_mul_X_pow_sub_one (O0 p) p m)
  simp only [derivative_mul, map_add, map_mul, aeval_xn_cyclotomic, zero_mul, add_zero] at h
  simpa [derivative_X_pow] using h
end GlobalTheory.K5.DlogUniq
