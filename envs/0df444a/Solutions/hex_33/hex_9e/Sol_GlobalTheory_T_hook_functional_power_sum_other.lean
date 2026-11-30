-- Prove2me | solution 1 for GlobalTheory.T.hook_functional_power_sum_other
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:26.025784+00:00
-- url     : https://prove2.me/submissions/273fa559-8690-4731-9449-332cb0d827c2

import Mathlib
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Theorems.hex_60.hex_00.Thm_GlobalTheory_HookKill_hookFl_pw_mul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ τ'' : ι) (k k' : ℕ) (G : MvPolynomial (ι × Fin N) ℝ), 1 ≤ k → k ≤ N → 1 ≤ k' → (τ'', k') ≠ (τ, k) → hookFl τ k (pw N τ'' k' * G) = 0 := by
  first | exact @GlobalTheory.HookKill.hookFl_pw_mul_eq_zero | exact GlobalTheory.HookKill.hookFl_pw_mul_eq_zero | (intros; apply GlobalTheory.HookKill.hookFl_pw_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
