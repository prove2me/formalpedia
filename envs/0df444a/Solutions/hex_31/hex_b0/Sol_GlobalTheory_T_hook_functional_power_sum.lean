-- Prove2me | solution 1 for GlobalTheory.T.hook_functional_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:07:00.288797+00:00
-- url     : https://prove2.me/submissions/d9aa2e88-0d18-426e-bd17-510a5c43b15c

import Mathlib
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Theorems.hex_28.hex_4d.Thm_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul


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
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ : ι) (k : ℕ) (G : MvPolynomial (ι × Fin N) ℝ), 1 ≤ k → k ≤ N → G.IsHomogeneous (dimFl ι N) → hookFl τ k (pw N τ k * G) = degFl ι N G := by
  first | exact @GlobalTheory.FlagHook.HookPow.hookFl_pw_mul | exact GlobalTheory.FlagHook.HookPow.hookFl_pw_mul | (intros; apply GlobalTheory.FlagHook.HookPow.hookFl_pw_mul <;> assumption)
end _root_.GlobalTheory.T
