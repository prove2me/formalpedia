-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_mono_0dfd31dabb74
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:48:36.824552+00:00
-- url     : https://prove2.me/submissions/9e4ac331-1c98-464a-b29d-5f04bc1c5e01

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_0b.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLogBound
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Theorems.hex_4f.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_sqDual_nonneg_6b2bb61a65db
import Theorems.hex_f6.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_eq_4d5475ffe354

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.FubiniStudyLogRegularization
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.FubiniStudyLogRegularization
theorem _root_.solution (h : HermNorm n) (u : Fin n → ℂ) {δ δ' : ℝ} (hδ : 0 < δ) (hδδ' : δ ≤ δ')
    (y : Fin n → ℂ) : fsLogReg h u δ y ≤ fsLogReg h u δ' y := by
  rw [fsLogReg_eq, fsLogReg_eq]
  rcases (sqDual_nonneg h y).eq_or_lt with hS | hS
  · rw [← hS]
    simp
  have hQ : 0 ≤ ‖∑ j, u j * y j‖ ^ 2 := sq_nonneg _
  have h1 : 0 < (‖∑ j, u j * y j‖ ^ 2 + δ * sqDual h y) / sqDual h y := by positivity
  have h2 : (‖∑ j, u j * y j‖ ^ 2 + δ * sqDual h y) / sqDual h y ≤
      (‖∑ j, u j * y j‖ ^ 2 + δ' * sqDual h y) / sqDual h y :=
    div_le_div_of_nonneg_right (by nlinarith) hS.le
  exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) zero_le_two
end GroundTheory.Heights₂.Heights.FubiniStudyLogRegularization
