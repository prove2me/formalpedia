-- Prove2me | solution 1 for V7.Stage2.cocoercivityGuard_of_scale_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:16:12.835882+00:00
-- url     : https://prove2.me/submissions/ace548ad-69a5-48e5-8238-a4a8366214a4

import Definitions.hex_76.hex_d8.Def_V7_Proofs_Stage1E03
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_30.hex_e2.Thm_O3_Stage2RouteD_pairing_add_right
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_80.hex_0f.Thm_O3_Stage3Anchor_firstOrderConvex_of_coordinateGradient
import Theorems.hex_f9.hex_5a.Thm_O3_Stage3Anchor_smooth_descent_lp
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_f8.hex_95.Thm_O3_holderConjugate_conjugateExponent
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
import Theorems.hex_fd.hex_81.Thm_V7_normingDirection_correct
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
open V7.Stage2
namespace V7.Stage2
theorem _root_.solution {p L M : ℝ} (hp : 1 < p)
    (inst : PositiveInstance p d x0) (hLM : L ≤ M) (hL : inst.L = L)
    (x y : Point d) : CocoercivityGuard p M inst.oracle x y := by
  subst L
  let q := conjugateExponent p
  let g := inst.oracle.gradient x - inst.oracle.gradient y
  let G := lpNorm q g
  have hM : 0 < M := lt_of_lt_of_le inst.L_pos hLM
  have hfirst := O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
    inst.convex inst.coordinateGradient
  have hBnonneg : 0 ≤ BregmanRemainder inst.oracle x y := by
    have hxy := hfirst y x
    dsimp only [BregmanRemainder]
    linarith
  by_cases hGzero : G = 0
  · have hzero : lpNorm (conjugateExponent p)
        (inst.oracle.gradient x - inst.oracle.gradient y) = 0 := by
      simpa only [G, g, q] using hGzero
    dsimp only [CocoercivityGuard]
    rw [hzero]
    norm_num
    exact hBnonneg
  · have hG : 0 < G := lt_of_le_of_ne (O3.lpNorm_nonneg q g) (Ne.symm hGzero)
    let v := normingDirection q g
    let z := x - (G / inst.L) • v
    have hv := normingDirection_correct p hp d g (by simpa only [G, q] using hG)
    have hvnorm : lpNorm p v = 1 := by simpa only [v, q] using hv.1
    have hvpair : pairing g v = G := by simpa only [v, q, G] using hv.2
    have hvnormO3 : O3.lpNorm p v = 1 := hvnorm
    have hvpairO3 : O3.pairing g v = G := hvpair
    have hzsub : z - x = (-(G / inst.L)) • v := by
      funext i
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hnorm : lpNorm p (z - x) = G / inst.L := by
      rw [hzsub]
      change O3.lpNorm p ((-(G / inst.L)) • v) = G / inst.L
      have hs := O3.Stage2RouteC.lpNorm_smul hp.le (-(G / inst.L)) v
      rw [hs, hvnormO3]
      rw [abs_of_neg (neg_neg_of_pos (div_pos hG inst.L_pos))]
      ring
    have hpair : pairing g (z - x) = -(G ^ (2 : ℕ) / inst.L) := by
      rw [hzsub]
      change O3.pairing g ((-(G / inst.L)) • v) = _
      rw [O3.Stage2RouteD.pairing_smul_right, hvpairO3]
      field_simp [inst.L_pos.ne']
    have hzy : pairing (inst.oracle.gradient y) (z - y) =
        pairing (inst.oracle.gradient y) (x - y) +
          pairing (inst.oracle.gradient y) (z - x) := by
      change O3.pairing (inst.oracle.gradient y) (z - y) = _
      have hvec : z - y = (x - y) + (z - x) := by module
      rw [hvec, O3.Stage2RouteD.pairing_add_right]
    have hgrad : pairing (inst.oracle.gradient x) (z - x) -
          pairing (inst.oracle.gradient y) (z - x) = pairing g (z - x) := by
      change O3.pairing (inst.oracle.gradient x) (z - x) -
          O3.pairing (inst.oracle.gradient y) (z - x) =
        O3.pairing (inst.oracle.gradient x - inst.oracle.gradient y) (z - x)
      simp only [O3.pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hyz := hfirst y z
    have hdesc := O3.Stage3Anchor.smooth_descent_lp hp
      (O3.holderConjugate_conjugateExponent hp)
      inst.coordinateGradient inst.smooth x z
    change inst.oracle.value y + pairing (inst.oracle.gradient y) (z - y) ≤
      inst.oracle.value z at hyz
    change inst.oracle.value z ≤ inst.oracle.value x +
      pairing (inst.oracle.gradient x) (z - x) +
        (inst.L / 2) * (lpNorm p (z - x)) ^ (2 : ℕ) at hdesc
    rw [hzy] at hyz
    rw [hnorm] at hdesc
    have hratio : G ^ (2 : ℕ) / inst.L =
        2 * (G ^ (2 : ℕ) / (2 * inst.L)) := by
      field_simp [inst.L_pos.ne']
    have hquad : (inst.L / 2) * (G / inst.L) ^ (2 : ℕ) =
        G ^ (2 : ℕ) / (2 * inst.L) := by
      field_simp [inst.L_pos.ne']
    rw [hquad] at hdesc
    rw [hratio] at hpair
    have hcore : G ^ (2 : ℕ) / (2 * inst.L) ≤
        BregmanRemainder inst.oracle x y := by
      dsimp only [BregmanRemainder]
      linarith [hyz, hgrad, hpair, hdesc]
    have hfrac : G ^ (2 : ℕ) / (2 * M) ≤
        G ^ (2 : ℕ) / (2 * inst.L) := by
      have hnum : 0 ≤ G ^ (2 : ℕ) := sq_nonneg G
      exact div_le_div_of_nonneg_left hnum
        (mul_pos (by norm_num) inst.L_pos) (by nlinarith)
    dsimp only [CocoercivityGuard]
    change BregmanRemainder inst.oracle x y ≥ G ^ (2 : ℕ) / (2 * M)
    exact hfrac.trans hcore
end V7.Stage2
