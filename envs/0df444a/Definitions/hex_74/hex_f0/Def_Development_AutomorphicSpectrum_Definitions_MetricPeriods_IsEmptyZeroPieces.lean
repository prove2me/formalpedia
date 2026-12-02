-- Prove2me | Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:25:10.653865+00:00
-- url     : https://prove2.me/theorems/74f06fd5-aeae-56e5-813c-c53d381d6b69
-- title:
--   Is Empty Zero Pieces
-- statement:
--   Definitions and structural lemmas for Is Empty Zero Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/IsEmptyZeroPieces.lean

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Theorems.hex_7f.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_affine_chart_param_cover_projective_line
import Theorems.hex_cb.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_chart_flag
import Theorems.hex_ab.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_gram_frame
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_two
import Theorems.hex_bd.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_zero
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_flagTh_one
import Theorems.hex_a9.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_flagTh_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_two
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_det_head_zero
import Theorems.hex_b9.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Model_stepPot_pos_zero
import Theorems.hex_62.hex_14.Thm_P2M_ReciprocityTheory_AnForm_M_fsPot___coe_5dad99c71fe1
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_79.hex_8e.Thm_ReciprocityTheory_AnForm_P_mem_boundary_projectiveLine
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
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel
instance uniqueLow : Unique (LowEnt Unit 2) where
  default := ((), ⟨(1, 0), by decide⟩)
  uniq := by decide
def q1 : LowEnt Unit 2 ≃ Fin 1 := Equiv.ofUnique _ _
theorem lowMat_two (q : LowEnt Unit 2 ≃ Fin 1) (z : Fin 1 → ℂ) (τ : Unit) : lowMat q z τ = !![1, 0; z 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lowMat]
  congr 1; exact Subsingleton.elim _ _
theorem cellDom_two_two (q : LowEnt Unit 2 ≃ Fin 1) : cellDom 2 q = Set.univ := by
  refine Set.eq_univ_of_forall fun z τ => ?_
  rw [lowMat_two]
  exact (chart_flag (z 0)).2.2.2.1 () (z 0 : ℂ) ⟨_, rfl⟩
def lineUnif : PieceUnif sysFlag 2 1 where
  q _ := q1
  π _ := projectiveLineChartAtZero.symm
  FF _ := Set.univ
  mem_open _ z _ h := OnePoint.coe_ne_infty (z 0) ((mem_boundary_projectiveLine _).1 h)
  param _ z _ := ⟨Set.univ, trivial, by rw [cellDom_two_two], affine_chart_param_cover_projective_line.1 0⟩
  pot _ z _ p := by
    refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun z' => ?_⟩
    rw [lowMat_two]
    obtain ⟨⟨⟩, i⟩ := p
    fin_cases i
    · show (flagTh ((), 0)).φ (z 0 : ℂ) (z' 0 : ℂ) + 0 = stepPot 2 2 0 !![1, 0; z' 0, 1] + 0
      rw [flagTh_zero, fsPot_φ_coe, Model.stepPot_pos_zero]
      simp
    · show (flagTh ((), 1)).φ (z 0 : ℂ) (z' 0 : ℂ) + 0 =
        gramLog (sigForm 2 2) 2 (frame () (z' 0 : ℂ)) - gramLog (sigForm 2 2) 0 (frame () (z' 0 : ℂ)) + 0
      rw [flagTh_one, gramLog, gramLog, det_head_zero, det_head_two, det_gram_frame]
      simp [sigForm, LocPot.ofFun]
  meas _ := MeasurableSet.univ
  sub _ := by rw [cellDom_two_two]
  inj _ := projectiveLineChartAtZero.symm.injOn
  disj k k' h := absurd (Subsingleton.elim k k') h
  cover := by
    intro j
    refine measure_mono_null ?_ (affine_chart_param_cover_projective_line.2.2.2 j)
    refine Set.inter_subset_inter_right _ (Set.preimage_mono (Set.compl_subset_compl.2 ?_))
    refine Set.iUnion_subset fun n => ?_
    exact (Set.image_mono (Set.subset_univ _)).trans (Set.subset_iUnion (fun _ : Fin 1 => projectiveLineChartAtZero.symm '' Set.univ) 0)
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel


