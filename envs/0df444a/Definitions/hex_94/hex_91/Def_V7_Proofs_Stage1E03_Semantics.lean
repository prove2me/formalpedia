-- Prove2me | Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
-- name    : V7_Proofs_Stage1E03_Semantics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:31:40.133864+00:00
-- url     : https://prove2.me/theorems/9491168b-2523-546f-ba37-e9c06bae19d9
-- title:
--   Semantics
-- statement:
--   Definitions and structural lemmas for Semantics, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_42.hex_9c.Thm_O3_lpNorm_eq_zero_iff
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
import Theorems.hex_fc.hex_10.Thm_O3_pairing_self_eq_lpNorm_two_sq
import Theorems.hex_ec.hex_94.Thm_O3_secantScale_pos
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_76.hex_a0.Thm_V7_Stage1E03_ogmgStep_eq_source
import Theorems.hex_ed.hex_e6.Thm_V7_Stage1E03_phaseABudget_eq
import Theorems.hex_a0.hex_7c.Thm_V7_Stage1E03_phaseAGuardsFrom_length
import Theorems.hex_78.hex_aa.Thm_V7_Stage1E03_phaseAGuardsFrom_zero
import Theorems.hex_0a.hex_97.Thm_V7_Stage1E03_phaseATraceFrom_length
import Theorems.hex_3b.hex_88.Thm_V7_Stage1E03_phaseATraceFrom_zero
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
attribute [local simp] V7.Stage1E03.ogmgStep_eq_source
attribute [local simp] V7.Stage1E03.phaseABudget_eq
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_length
attribute [local simp] V7.Stage1E03.phaseAGuardsFrom_zero
attribute [local simp] V7.Stage1E03.phaseATraceFrom_length
attribute [local simp] V7.Stage1E03.phaseATraceFrom_zero
attribute [local simp] V7.Stage1E03.sourceEstimateState_succ
attribute [local simp] V7.Stage1E03.sourceEstimateState_zero
attribute [local simp] V7.Stage1E03.sourceNewTrace_length
attribute [local simp] V7.Stage1E03.sourcePlannedTrace_length


set_option autoImplicit true
namespace V7
namespace Stage1E03
noncomputable local instance semanticsPropDecidable (q : Prop) : Decidable q :=
  Classical.propDecidable q
theorem minimizer_gradient_zero (inst : PositiveInstance 2 d x0)
    {xstar : Point d} (hxstar : xstar ∈ MinimizerSet inst.oracle) :
    inst.oracle.gradient xstar = 0 := by
  have hlocal : IsLocalMin inst.oracle.value xstar :=
    Filter.Eventually.of_forall hxstar
  have hfd := hlocal.fderiv_eq_zero
  have hp := (inst.coordinateGradient xstar).2 (inst.oracle.gradient xstar)
  rw [hfd] at hp
  simp only [ContinuousLinearMap.zero_apply] at hp
  have hpair : pairing (inst.oracle.gradient xstar)
      (inst.oracle.gradient xstar) = 0 := hp.symm
  have hsq : (lpNorm 2 (inst.oracle.gradient xstar)) ^ (2 : ℕ) = 0 := by
    rw [← O3.pairing_self_eq_lpNorm_two_sq]
    exact hpair
  have hn := O3.lpNorm_nonneg 2 (inst.oracle.gradient xstar)
  have hnorm : lpNorm 2 (inst.oracle.gradient xstar) = 0 := by nlinarith
  exact (O3.lpNorm_eq_zero_iff (by norm_num)).mp hnorm
noncomputable def legacyInstance (inst : PositiveInstance 2 d x0)
    (eps : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) :
    O3.AdmissibleInstance d 2 := by
  classical
  choose xstar hxstar using inst.minimizerNonempty
  have hgstar := minimizer_gradient_zero inst hxstar
  have hg0 : inst.oracle.gradient x0 ≠ 0 := by
    intro hz
    rw [hz] at hG
    simp at hG
    linarith
  have hgrad : inst.oracle.gradient xstar ≠ inst.oracle.gradient x0 := by
    rw [hgstar]
    exact Ne.symm hg0
  have hpoint : xstar ≠ x0 := by
    intro h
    exact hgrad (congrArg inst.oracle.gradient h)
  let M0 := O3.secantScale 2 2 inst.oracle.gradient x0 xstar
  exact
    { f := inst.oracle.value
      grad := inst.oracle.gradient
      L := inst.L
      eps := eps
      x0 := x0
      z0 := xstar
      M0 := M0
      p_gt_one := by norm_num
      L_pos := inst.L_pos
      eps_pos := heps
      gradient_spec := inst.coordinateGradient
      convex := inst.convex
      minimizer_nonempty := inst.minimizerNonempty
      smooth := by
        simpa [IsLpSmooth, conjugateExponent, O3.conjugateExponent] using
          inst.smooth
      secant := ⟨hpoint, hgrad, by
        norm_num [M0, O3.secantScale, O3.conjugateExponent,
          Real.conjExponent], O3.secantScale_pos hpoint hgrad⟩ }
end Stage1E03
end V7


