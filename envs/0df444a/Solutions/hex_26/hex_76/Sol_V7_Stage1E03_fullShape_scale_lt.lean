-- Prove2me | solution 1 for V7.Stage1E03.fullShape_scale_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:59:19.932101+00:00
-- url     : https://prove2.me/submissions/3e82c4f4-d05a-42bf-98e9-f7f30b0482ff

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
import Theorems.hex_cd.hex_35.Thm_V7_Stage1E03_fullShape_trace_exact
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_7b.hex_14.Thm_O3_euclideanInterpolationGuard_holds_of_le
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
import Theorems.hex_24.hex_73.Thm_O3_ogmgTerminalDescentCheck_holds_of_le
import Theorems.hex_d4.hex_0d.Thm_O3_ogmgTerminalDescentCheck_source_iff
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ce.hex_27.Thm_O3_stage9ExecutionConfig_horizon
import Theorems.hex_f6.hex_d3.Thm_O3_stage9ExecutionConfig_theta
import Theorems.hex_59.hex_28.Thm_O3_stage9Kappa_zero
import Theorems.hex_99.hex_0c.Thm_O3_stage9P_succ
import Theorems.hex_df.hex_17.Thm_O3_stage9P_zero
import Theorems.hex_80.hex_95.Thm_O3_stage9Theta_endpoint
import Theorems.hex_5e.hex_94.Thm_O3_stage9Theta_zero
import Theorems.hex_38.hex_e9.Thm_V7_Stage1E03_fullShape_failure
import Theorems.hex_80.hex_51.Thm_V7_Stage1E03_fullShape_pairs
import Theorems.hex_ed.hex_ff.Thm_V7_Stage1E03_fullShape_prefixes
import Theorems.hex_02.hex_b9.Thm_V7_Stage1E03_guardFails_of_not_checkHolds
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
import Theorems.hex_c8.hex_3d.Thm_V7_Stage1E03_sourceSchedule_kinds
import Theorems.hex_6c.hex_b7.Thm_V7_euclideanInterpolationGuard_iff_historical
import Theorems.hex_d7.hex_49.Thm_V7_upperModelGuard_of_scale_ge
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
attribute [local instance] V7.Stage1E03.certificatePropDecidable
namespace V7.Stage1E03
theorem _root_.solution (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (heps : 0 < eps) (hM : 0 < M)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0))
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report)
    (failed : ObservableGuardCheck d) (hout : report.outcome = .scale failed) :
    M < inst.L := by
  have hledger := fullShape_failure hshape hout
  have hmem : failed ∈ report.checkedGuards := by
    rcases List.getLast?_eq_some_iff.mp hledger.2.1 with ⟨front, hfront⟩
    rw [hfront]
    simp
  have hpairs := fullShape_pairs hshape failed hmem
  have htrace := fullShape_trace_exact inst eps M n report hshape
  have hfail := guardFails_of_not_checkHolds 2 M inst.oracle failed
    (htrace failed.xPair hpairs.1) (htrace failed.yPair hpairs.2) hledger.2.2.2
  let P := legacyInstance inst eps heps hG
  by_contra hnot
  have hLM : inst.L ≤ M := le_of_not_gt hnot
  cases hk : failed.kind with
  | upperModel =>
      have hf : ¬ UpperModelGuard 2 M inst.oracle
          failed.xPair.point failed.yPair.point := by
        simpa [GuardFails, ObservableGuardCheck.failure, hk] using hfail
      exact hf (upperModelGuard_of_scale_ge (by norm_num) inst hLM rfl _ _)
  | gradient =>
      have hallowed := sourceSchedule_kinds inst M n failed
        ((fullShape_prefixes hshape).2.subset hmem)
      simp [hk] at hallowed
  | cocoercivity =>
      have hallowed := sourceSchedule_kinds inst M n failed
        ((fullShape_prefixes hshape).2.subset hmem)
      simp [hk] at hallowed
  | interpolation =>
      have hf : ¬ EuclideanInterpolationGuard M inst.oracle
          failed.xPair.point failed.yPair.point := by
        simpa [GuardFails, ObservableGuardCheck.failure, hk] using hfail
      have hLMP : P.L ≤ M := by
        dsimp only [P]
        simpa using hLM
      have hold := O3.euclideanInterpolationGuard_holds_of_le P hM hLMP
        failed.xPair.point failed.yPair.point
      dsimp only [P] at hold
      exact hf ((euclideanInterpolationGuard_iff_historical M inst.oracle _ _).2
        (by simpa using hold))
  | terminalDescent =>
      rcases hshape with hA | hI | hT | hS | hR
      · rcases hA with ⟨r, hr, g, hledgerA, hpairsA, hkind, rest⟩
        have heg : g = failed := by rw [hledgerA.1] at hout; injection hout
        subst g; rw [hkind] at hk; cases hk
      · rcases hI with ⟨g, hl, hp, hkind, rest⟩
        have heg : g = failed := by rw [hl.1] at hout; injection hout
        subst g; rw [hkind] at hk; cases hk
      · rcases hT with ⟨g, hl, hp, hkind, htraceR, hguards⟩
        have heg : g = failed := by rw [hl.1] at hout; injection hout
        subst g
        have hlast := hl.2.1
        rw [hguards] at hlast
        have heq : failed = sourceTerminalGuard inst M n := by
          simpa [sourceGuardSchedule] using hlast.symm
        subst failed
        have hLMP : P.L ≤ M := by
          dsimp only [P]
          simpa using hLM
        have hold := O3.ogmgTerminalDescentCheck_holds_of_le P
          (O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n))
          rfl rfl hLMP
        have hsource := (O3.ogmgTerminalDescentCheck_source_iff
          (O3.stage9ExecutionConfig n inst.oracle M (sourceU inst M n)) hM).mp hold
        exact hledger.2.2.2 (by
          simpa [sourceTerminalGuard, terminalCheck, CheckHolds,
            O3.ogmgTerminalObservation, O3.ogmgObservation,
            O3.ogmgGradient, O3.PairOracle.observe,
            O3.stage9ExecutionConfig] using hsource)
      · rcases hS with ⟨o, ho, rest⟩; rw [ho] at hout; cases hout
      · rcases hR with ⟨o, ho, rest⟩; rw [ho] at hout; cases hout
end V7.Stage1E03
