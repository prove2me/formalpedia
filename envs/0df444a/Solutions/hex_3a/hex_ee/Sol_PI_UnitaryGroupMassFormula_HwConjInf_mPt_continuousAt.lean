-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.mPt_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:33:26.358221+00:00
-- url     : https://prove2.me/submissions/c261f828-5aec-4248-9b4f-39eb22956363

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det ≠ 0) : ContinuousAt mPt M := by
  rw [continuousAt_pi]
  rintro ⟨b, i, j⟩
  cases b
  · simp only [mPt, Bool.false_eq_true, if_false]
    have h1 : ContinuousAt (fun N : Matrix (Fin n) (Fin n) ℂ => N⁻¹) M :=
      continuousAt_matrix_inv M (by simpa [isUnit_iff_ne_zero] using hM)
    exact (continuous_apply_apply j i).continuousAt.comp h1
  · simp only [mPt, if_true]
    exact (continuous_apply_apply i j).continuousAt
end PI.UnitaryGroupMassFormula.HwConjInf
