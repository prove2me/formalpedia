-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.fullShape_guard_data
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:38:32.534696+00:00
-- url     : https://prove2.me/submissions/38ba9978-25a9-4294-86bb-021108a53a95

import Definitions.hex_cd.hex_23.Def_V7_Proofs_Stage4AboveTwoFinalTrial_AnalyticBridge
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_54.hex_34.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Certificate
import Theorems.hex_6f.hex_eb.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneNewTrace_exact
import Theorems.hex_3d.hex_c5.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoNewTrace_exact
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_96.hex_68.Thm_O3_finiteDataOGMGTrace_length
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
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
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_34.hex_6c.Thm_V7_Stage3BelowTwoS3F_chainChecks_data_exact_prefix
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_d0.hex_c4.Thm_V7_Stage3BelowTwoS3F_phaseOneTrace_succ
import Theorems.hex_09.hex_9f.Thm_V7_Stage3BelowTwoS3F_phaseOne_chain
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_f4.hex_a9.Thm_V7_Stage3BelowTwoS3F_phaseTwoTrace_succ
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_7e.hex_9a.Thm_V7_Stage3BelowTwoS3F_total_chain
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_d8.hex_84.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneTrace_succ
import Theorems.hex_63.hex_d6.Thm_V7_Stage4AboveTwoFinalTrial_phaseOne_chain
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_f3.hex_cc.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoTrace_succ
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_fa.hex_42.Thm_V7_Stage4AboveTwoFinalTrial_total_chain
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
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
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (hcached : cached.observation = oracle.observe x0)
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    GuardDataExact cached oracle report := by
  have hcachedExact :
      cached.observation = oracle.observe cached.observation.point := by
    rw [hcached]
    rfl
  have hzero : cached.observation = phaseOneObs p eps M D x0 oracle 0 := by
    simpa [phaseOneObs, phaseOneState, O3.PairOracle.observe] using hcached
  cases hshape with
  | primalSuccess m hm0 hmn hsmall hprior =>
      have hm : m₁ - 1 + 1 = m₁ := by omega
      have hgen := chainChecks_data_exact_prefix cached oracle
        (phaseOneNewTrace p eps M D x0 oracle (m₁ - 1))
        [phaseOneObs p eps M D x0 oracle m₁] hcachedExact
        (phaseOneNewTrace_exact p eps M D x0 oracle (m₁ - 1))
      rw [hzero, phaseOne_chain] at hgen
      have ht : phaseOneNewTrace p eps M D x0 oracle (m₁ - 1) ++
          [phaseOneObs p eps M D x0 oracle m₁] =
          phaseOneNewTrace p eps M D x0 oracle m₁ := by
        calc
          _ = phaseOneNewTrace p eps M D x0 oracle (m₁ - 1) ++
              [phaseOneObs p eps M D x0 oracle (m₁ - 1 + 1)] := by rw [hm]
          _ = phaseOneNewTrace p eps M D x0 oracle (m₁ - 1 + 1) :=
            (phaseOneTrace_succ p eps M D x0 oracle (m₁ - 1)).symm
          _ = _ := by rw [hm]
      simpa only [GuardDataExact, ObservationAvailable, ht] using hgen
  | primalScale m hm0 hmn hprior hlarge hfail =>
      have hgen := chainChecks_data_exact_prefix cached oracle
        (phaseOneNewTrace p eps M D x0 oracle m₁) [] hcachedExact
        (phaseOneNewTrace_exact p eps M D x0 oracle m₁)
      rw [hzero, phaseOne_chain] at hgen
      simpa only [GuardDataExact, ObservationAvailable, List.append_nil] using hgen
  | dualSuccess m hm0 hmn hP hQ hsmall =>
      have hm : m₂ - 1 + 1 = m₂ := by omega
      let pre := phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
        phaseTwoNewTrace p eps M D x0 oracle (m₂ - 1)
      have hpre : TraceExact oracle pre := by
        intro obs hobs
        simp only [pre, List.mem_append] at hobs
        exact hobs.elim
          (phaseOneNewTrace_exact p eps M D x0 oracle _ obs)
          (phaseTwoNewTrace_exact p eps M D x0 oracle _ obs)
      have hgen := chainChecks_data_exact_prefix cached oracle pre
        [phaseTwoObs p eps M D x0 oracle m₂] hcachedExact hpre
      rw [hzero, total_chain p eps M D x0 oracle (m₂ - 1)] at hgen
      dsimp only [pre] at hgen
      have ht : phaseTwoNewTrace p eps M D x0 oracle (m₂ - 1) ++
          [phaseTwoObs p eps M D x0 oracle m₂] =
          phaseTwoNewTrace p eps M D x0 oracle m₂ := by
        calc
          _ = phaseTwoNewTrace p eps M D x0 oracle (m₂ - 1) ++
              [phaseTwoObs p eps M D x0 oracle (m₂ - 1 + 1)] := by rw [hm]
          _ = phaseTwoNewTrace p eps M D x0 oracle (m₂ - 1 + 1) :=
            (phaseTwoTrace_succ p eps M D x0 oracle (m₂ - 1)).symm
          _ = _ := by rw [hm]
      simpa only [GuardDataExact, ObservationAvailable, List.append_assoc, ht]
        using hgen
  | dualScale m hm0 hmn hP hQ hlarge hfail =>
      let pre := phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
        phaseTwoNewTrace p eps M D x0 oracle m₂
      have hpre : TraceExact oracle pre := by
        intro obs hobs
        simp only [pre, List.mem_append] at hobs
        exact hobs.elim
          (phaseOneNewTrace_exact p eps M D x0 oracle _ obs)
          (phaseTwoNewTrace_exact p eps M D x0 oracle _ obs)
      have hgen := chainChecks_data_exact_prefix cached oracle pre []
        hcachedExact hpre
      rw [hzero, total_chain p eps M D x0 oracle m₂] at hgen
      simpa only [GuardDataExact, ObservationAvailable, pre, List.append_nil]
        using hgen
  | radius hP hQ hlarge =>
      let pre := phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
        phaseTwoNewTrace p eps M D x0 oracle (nD p eps M D)
      have hpre : TraceExact oracle pre := by
        intro obs hobs
        simp only [pre, List.mem_append] at hobs
        exact hobs.elim
          (phaseOneNewTrace_exact p eps M D x0 oracle _ obs)
          (phaseTwoNewTrace_exact p eps M D x0 oracle _ obs)
      have hgen := chainChecks_data_exact_prefix cached oracle pre []
        hcachedExact hpre
      rw [hzero, total_chain p eps M D x0 oracle (nD p eps M D)] at hgen
      simpa only [GuardDataExact, ObservationAvailable, pre, List.append_nil]
        using hgen
end V7.Stage4AboveTwoFinalTrial
