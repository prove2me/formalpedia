-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.cellDens_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:30:18.78615+00:00
-- url     : https://prove2.me/submissions/c73e0f46-5aea-4ee1-aa79-8dc03a55438a

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Theorems.hex_ec.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_cellDens_two
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
theorem _root_.solution (q : LowEnt Unit 2 ≃ Fin 1) (z : Fin 1 → ℂ) : cellDens 2 q z = ((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹ := by
  have : sigForm 2 2 0 + sigForm 2 2 1 * ‖z 0‖ ^ 2 = 1 + ‖z 0‖ ^ 2 := by simp [sigForm]
  rw [cellDens_two 2 q z (by rw [this]; positivity), this]
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
