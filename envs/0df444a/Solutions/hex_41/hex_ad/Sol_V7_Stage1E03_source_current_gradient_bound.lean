-- Prove2me | solution 1 for V7.Stage1E03.source_current_gradient_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:15:26.503038+00:00
-- url     : https://prove2.me/submissions/e6cec730-4277-4db1-a883-2fb7e51126f9

import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Theorems.hex_41.hex_d9.Thm_V7_Stage1E03_source_current_analytic_bridge
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_97.hex_ca.Thm_O3_ogmgAllInterpolationChecks_length
import Theorems.hex_78.hex_d5.Thm_O3_ogmgExecutionTrace_length
import Theorems.hex_34.hex_a7.Thm_O3_ogmgFunctionValue_zero
import Theorems.hex_bc.hex_d5.Thm_O3_ogmgGradient_eq
import Theorems.hex_ba.hex_f5.Thm_O3_ogmgInterpolationCheck_kind
import Theorems.hex_69.hex_c2.Thm_O3_ogmgObservation_gradient
import Theorems.hex_af.hex_93.Thm_O3_ogmgObservation_point
import Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
import Theorems.hex_27.hex_fa.Thm_O3_ogmgPairTerm_self
import Theorems.hex_20.hex_87.Thm_O3_ogmgState_succ_previousV
import Theorems.hex_47.hex_a0.Thm_O3_ogmgState_zero_current
import Theorems.hex_69.hex_da.Thm_O3_ogmgState_zero_previousV
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_f0.hex_2c.Thm_V7_Stage1E03_legacyInstance_L
import Theorems.hex_c9.hex_b2.Thm_V7_Stage1E03_legacyInstance_eps
import Theorems.hex_47.hex_1a.Thm_V7_Stage1E03_legacyInstance_f
import Theorems.hex_97.hex_e6.Thm_V7_Stage1E03_legacyInstance_grad
import Theorems.hex_60.hex_bd.Thm_V7_Stage1E03_legacyInstance_oracle
import Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
import Theorems.hex_a0.hex_28.Thm_V7_Stage1E03_legacyInstance_x0
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
import Theorems.hex_df.hex_77.Thm_V7_Stage1E03_sourceEstimateState_eq_legacy
import Theorems.hex_2e.hex_cf.Thm_V7_Stage1E03_sourceEstimateState_succ
import Theorems.hex_e7.hex_54.Thm_V7_Stage1E03_sourceEstimateState_zero
import Theorems.hex_42.hex_a1.Thm_V7_Stage1E03_sourceNewTrace_length
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.euclideanA_succ
attribute [local simp] O3.euclideanA_zero
attribute [local simp] O3.euclideanEstimateState_zero
attribute [local simp] O3.euclideanPhaseTrace_length
attribute [local simp] O3.euclideanTrialTrace_length
attribute [local simp] O3.finiteDataOGMGTrace_length
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.ogmgAllInterpolationChecks_length
attribute [local simp] O3.ogmgExecutionTrace_length
attribute [local simp] O3.ogmgFunctionValue_zero
attribute [local simp] O3.ogmgGradient_eq
attribute [local simp] O3.ogmgInterpolationCheck_kind
attribute [local simp] O3.ogmgObservation_gradient
attribute [local simp] O3.ogmgObservation_point
attribute [local simp] O3.ogmgObservation_value
attribute [local simp] O3.ogmgPairTerm_self
attribute [local simp] O3.ogmgState_succ_previousV
attribute [local simp] O3.ogmgState_zero_current
attribute [local simp] O3.ogmgState_zero_previousV
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] O3.stage9ExecutionConfig_horizon
attribute [local simp] O3.stage9ExecutionConfig_theta
attribute [local simp] O3.stage9Kappa_zero
attribute [local simp] O3.stage9P_succ
attribute [local simp] O3.stage9P_zero
attribute [local simp] O3.stage9Theta_endpoint
attribute [local simp] O3.stage9Theta_zero
attribute [local simp] V7.Stage1E03.legacyInstance_L
attribute [local simp] V7.Stage1E03.legacyInstance_eps
attribute [local simp] V7.Stage1E03.legacyInstance_f
attribute [local simp] V7.Stage1E03.legacyInstance_grad
attribute [local simp] V7.Stage1E03.legacyInstance_oracle
attribute [local simp] V7.Stage1E03.legacyInstance_radius
attribute [local simp] V7.Stage1E03.legacyInstance_x0
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_eq_legacy
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length



set_option autoImplicit true
open V7
open V7.Stage1E03
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hD : 0 < D) (hn : 1 ≤ n)
    (hDR : inst.R ≤ D) (report : TrialReport d)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check)
    (hguards : report.checkedGuards = sourceGuardSchedule inst M n) :
    lpNorm 2 (inst.oracle.gradient
        ((sourcePhaseBData inst M n (sourceU inst M n)).u n)) ≤
      2 * Real.sqrt 2 * M * D / (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
  have hbridge := source_current_analytic_bridge inst eps M D n hM hn hDR
    report hall hguards
  let phaseA := sourcePhaseAData inst M D n
  let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
  let gnorm := lpNorm 2 (phaseB.oracle.gradient (phaseB.u n))
  let theta := phaseB.theta 0
  let s : ℝ := (n : ℝ) + 1
  have hs : 0 < s := by positivity
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have ht : 0 < theta := by
    dsimp only [theta, phaseB, sourcePhaseBData]
    exact O3.stage9Theta_pos n 0
  have ht2 : 0 < theta ^ 2 := sq_pos_of_pos ht
  have hg : 0 ≤ gnorm := O3.lpNorm_nonneg 2 _
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htheta : s / Real.sqrt 2 ≤ theta := by
    simpa only [s, theta, phaseB] using hbridge.2.2
  have hstheta : s ^ 2 ≤ 2 * theta ^ 2 := by
    have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [div_le_iff₀ hsqrt] at htheta
    nlinarith
  have hgap2 : phaseA.inst.oracle.value (phaseA.x n) - phaseA.inst.fstar ≤
      2 * M * D ^ 2 / s ^ 2 := by
    have hgap := hbridge.1.1.trans hbridge.1.2
    simpa only [phaseA, sourcePhaseAData, s, pow_two] using hgap
  have hphaseLink : phaseA.inst.oracle.value (phaseA.x n) - phaseA.inst.fstar =
      phaseB.oracle.value phaseB.U - phaseB.fstar := by
    rfl
  have hgsq : gnorm ^ 2 ≤
      2 * M * (phaseB.oracle.value phaseB.U - phaseB.fstar) / theta ^ 2 := by
    have hraw := hbridge.2.1
    change gnorm ^ 2 ≤
      2 * M * (phaseB.oracle.value phaseB.U - phaseB.fstar) / theta ^ 2 at hraw
    exact hraw
  have hmul : gnorm ^ 2 * theta ^ 2 ≤
      2 * M * (phaseB.oracle.value phaseB.U - phaseB.fstar) := by
    exact (le_div_iff₀ ht2).mp hgsq
  have hgapmul : (phaseB.oracle.value phaseB.U - phaseB.fstar) * s ^ 2 ≤
      2 * M * D ^ 2 := by
    rw [← hphaseLink]
    exact (le_div_iff₀ hs2).mp hgap2
  have hcore : gnorm ^ 2 * theta ^ 2 * s ^ 2 ≤
      4 * M ^ 2 * D ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmul hs2.le
    have h2 := mul_le_mul_of_nonneg_left hgapmul
      (by positivity : 0 ≤ 2 * M)
    nlinarith
  have hfinalSq : (gnorm * s ^ 2) ^ 2 ≤
      (2 * Real.sqrt 2 * M * D) ^ 2 := by
    have hnon : 0 ≤ gnorm ^ 2 * s ^ 2 := by positivity
    have hscale := mul_le_mul_of_nonneg_left hstheta hnon
    nlinarith
  have hlinear : gnorm * s ^ 2 ≤ 2 * Real.sqrt 2 * M * D := by
    have hleft : 0 ≤ gnorm * s ^ 2 := by positivity
    have hright : 0 ≤ 2 * Real.sqrt 2 * M * D := by positivity
    nlinarith
  rw [show s ^ 2 = s * s by ring] at hlinear
  exact (le_div_iff₀ (mul_pos hs hs)).2 (by
    simpa only [gnorm, phaseB, sourcePhaseBData, s] using hlinear)
end V7.Stage1E03
