-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.sqrt_normSq_sub_one_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:54:56.008846+00:00
-- url     : https://prove2.me/submissions/587fd5a2-773b-436c-9b6e-7803ab656efc

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_d7.hex_b2.Thm_Formalism_MainNotions_S_Inh_normSq_contDiff_smooth
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Matrix MeasureTheory
open scoped ContDiff
open Formalism.QuantumDeterminants Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution :
    ContDiffOn ℝ ∞ (fun ζ : ℂ => ((Real.sqrt (Complex.normSq ζ - 1) : ℝ) : ℂ)) {ζ : ℂ | 1 < Complex.normSq ζ} := by
  have h : ContDiffOn ℝ ∞ (fun ζ : ℂ => Real.sqrt (Complex.normSq ζ - 1)) {ζ : ℂ | 1 < Complex.normSq ζ} :=
    ContDiffOn.sqrt (normSq_contDiff_smooth.sub contDiff_const).contDiffOn (fun x hx => by
      have : (1 : ℝ) < Complex.normSq x := hx
      exact ne_of_gt (by linarith))
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn h
end Formalism.MainNotions.S.Inh
