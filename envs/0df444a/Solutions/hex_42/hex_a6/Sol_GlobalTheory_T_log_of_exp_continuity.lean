-- Prove2me | solution 1 for GlobalTheory.T.log_of_exp_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:38:44.041368+00:00
-- url     : https://prove2.me/submissions/5750c25f-e040-4539-a511-04cdb6392ad6

import Mathlib
import Definitions.hex_c5.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuity
import Definitions.hex_bd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogOfExpContinuityStatement
import Theorems.hex_a5.hex_84.Thm_GlobalTheory_pathLog_variation_continuousAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Type) [TopologicalSpace B] (b₀ : B) (V : Set B) (a : B × ℝ → ℂ), V ∈ nhds b₀ → ContinuousOn (fun q => Complex.exp (a q)) (V ×ˢ Set.Icc (0 : ℝ) 1) → (∀ b ∈ V, ContinuousOn (fun x : ℝ => a (b, x)) (Set.Icc 0 1)) → ContinuousAt (fun b => a (b, 1) - a (b, 0)) b₀ := by
  first | exact @GlobalTheory.pathLog_variation_continuousAt | exact GlobalTheory.pathLog_variation_continuousAt | (intros; apply GlobalTheory.pathLog_variation_continuousAt <;> assumption)
end _root_.GlobalTheory.T
