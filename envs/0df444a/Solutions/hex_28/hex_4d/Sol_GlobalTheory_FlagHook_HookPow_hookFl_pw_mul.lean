-- Prove2me | solution 1 for GlobalTheory.FlagHook.HookPow.hookFl_pw_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:47:16.947214+00:00
-- url     : https://prove2.me/submissions/fa180235-08d8-45aa-86a1-6fe40c82e30a

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
import Theorems.hex_eb.hex_5e.Thm_P2M_GlobalTheory_FlagHook_HookPow_hookFl_pw_mul__56ebb021f7e0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow
namespace GlobalTheory.FlagHook.HookPow
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (τ : ι) (k : ℕ)
    (G : MvPolynomial (ι × Fin N) ℝ), 1 ≤ k → k ≤ N → G.IsHomogeneous (dimFl ι N) →
    hookFl τ k (pw N τ k * G) = degFl ι N G :=
  fun _ _ _ _ τ k G h1 hk _ => hookFl_pw_mul' τ k G h1 hk
end GlobalTheory.FlagHook.HookPow
