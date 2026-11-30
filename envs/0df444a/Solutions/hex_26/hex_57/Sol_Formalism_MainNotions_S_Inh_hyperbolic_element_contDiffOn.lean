-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.hyperbolic_element_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:48.711136+00:00
-- url     : https://prove2.me/submissions/765897e7-640a-4c1d-818c-0e2e11ef0440

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Theorems.hex_33.hex_a4.Thm_Formalism_MainNotions_S_Inh_sqrt_normSq_sub_one_contDiffOn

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
theorem _root_.solution (i j : Fin 2) : ContDiffOn ℝ ∞ (fun ζ : ℂ => hyperbolicU11Element ζ i j) {ζ : ℂ | 1 < Complex.normSq ζ} := by
  fin_cases i <;> fin_cases j
  · show ContDiffOn ℝ ∞ (fun ζ : ℂ => -star ζ) _
    exact (Complex.conjCLE.contDiff.neg).contDiffOn
  · exact sqrt_normSq_sub_one_contDiffOn
  · exact sqrt_normSq_sub_one_contDiffOn
  · show ContDiffOn ℝ ∞ (fun ζ : ℂ => -ζ) _
    exact contDiff_id.neg.contDiffOn
end Formalism.MainNotions.S.Inh
