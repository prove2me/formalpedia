-- Prove2me | solution 1 for V7.Stage1E03.source_current_analytic_bridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:06.895051+00:00
-- url     : https://prove2.me/submissions/fc51555e-c217-43af-bb34-4818f52b3c74

import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Theorems.hex_2c.hex_7f.Thm_V7_Stage1E03_positive_fstar_eq_minimizer
import Theorems.hex_af.hex_28.Thm_V7_Stage1E03_positive_fstar_eq_sInf_range
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_89.hex_75.Thm_O3_euclideanA_pos_of_one_le
import Theorems.hex_04.hex_f3.Thm_O3_euclideanA_succ
import Theorems.hex_e8.hex_19.Thm_O3_euclideanA_zero
import Theorems.hex_c9.hex_ac.Thm_O3_euclideanEstimateState_zero
import Theorems.hex_2f.hex_24.Thm_O3_euclideanGap
import Theorems.hex_11.hex_46.Thm_O3_euclideanPhaseTrace_length
import Theorems.hex_35.hex_f7.Thm_O3_euclideanTrialTrace_length
import Theorems.hex_bc.hex_5e.Thm_O3_finiteDataOGMG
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
import Theorems.hex_d3.hex_8b.Thm_V7_Stage1E03_sourcePhaseA_dynamics
import Theorems.hex_c7.hex_fc.Thm_V7_Stage1E03_sourcePhaseA_trace_exact
import Theorems.hex_58.hex_d4.Thm_V7_Stage1E03_sourcePhaseB_dynamics
import Theorems.hex_bd.hex_cb.Thm_V7_Stage1E03_sourcePhaseB_trace_exact
import Theorems.hex_a1.hex_c1.Thm_V7_Stage1E03_sourcePlannedTrace_length
import Theorems.hex_9c.hex_17.Thm_V7_Stage1E03_source_interpolation_guard_mem
import Theorems.hex_90.hex_32.Thm_V7_Stage1E03_source_phaseA_guard_mem
import Theorems.hex_ba.hex_54.Thm_V7_euclideanGap
import Theorems.hex_72.hex_2b.Thm_V7_finiteDataOGMG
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
    (eps M D : ℝ) (n : ℕ) (hM : 0 < M) (hn : 1 ≤ n)
    (hDR : inst.R ≤ D) (report : TrialReport d)
    (hall : ∀ check ∈ report.checkedGuards, CheckHolds 2 M check)
    (hguards : report.checkedGuards = sourceGuardSchedule inst M n) :
    let phaseA := sourcePhaseAData inst M D n
    let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
    (phaseA.inst.oracle.value (phaseA.x n) - phaseA.inst.fstar ≤
        phaseA.M * phaseA.D ^ (2 : ℕ) / (2 * phaseA.A n) ∧
      phaseA.M * phaseA.D ^ (2 : ℕ) / (2 * phaseA.A n) ≤
        2 * phaseA.M * phaseA.D ^ (2 : ℕ) / ((n : ℝ) + 1) ^ (2 : ℕ)) ∧
    ((lpNorm 2 (phaseB.oracle.gradient (phaseB.u n))) ^ (2 : ℕ) ≤
        2 * phaseB.M * (phaseB.oracle.value phaseB.U - phaseB.fstar) /
          (phaseB.theta 0) ^ (2 : ℕ) ∧
      phaseB.theta 0 ≥ ((n : ℝ) + 1) / Real.sqrt 2) := by
  let phaseA := sourcePhaseAData inst M D n
  let phaseB := sourcePhaseBData inst M n (sourceU inst M n)
  have hAdyn := sourcePhaseA_dynamics inst M D n hM
  have hBdyn := sourcePhaseB_dynamics inst M n (sourceU inst M n) hM hn
  have hupper : ∀ k < n,
      UpperModelGuard 2 M inst.oracle (phaseA.y k) (phaseA.x (k + 1)) := by
    intro k hk
    have hmem := source_phaseA_guard_mem inst M D n k hk
    rw [← hguards] at hmem
    have hc := hall _ hmem
    simpa [phaseA, CheckHolds, exactGuardCheck, UpperModelGuard,
      O3.PairOracle.observe] using hc
  have hinterp : ∀ i ≤ n, ∀ j ≤ n,
      EuclideanInterpolationGuard M inst.oracle (phaseB.u i) (phaseB.u j) := by
    intro i hi j hj
    have hmem := source_interpolation_guard_mem inst M n i j hi hj
    rw [← hguards] at hmem
    have hc := hall _ hmem
    simpa [phaseB, CheckHolds, exactGuardCheck, EuclideanInterpolationGuard,
      O3.PairOracle.observe] using hc
  have hterminal : TerminalDescentGuard M inst.oracle
      (phaseB.u n) (phaseB.v n) := by
    have hmem : sourceTerminalGuard inst M n ∈ report.checkedGuards := by
      rw [hguards]
      simp [sourceGuardSchedule]
    have hc := hall _ hmem
    dsimp only [phaseB, sourcePhaseBData]
    simpa [sourceTerminalGuard, terminalCheck, CheckHolds,
      TerminalDescentGuard, sourceU, O3.ogmgTerminalObservation,
      O3.ogmgObservation, O3.ogmgGradient, O3.PairOracle.observe,
      O3.stage9ExecutionConfig] using hc
  have hAass : EuclideanGapAssumptions phaseA := by
    refine ⟨hAdyn, hDR, rfl, ?_, ?_, sourcePhaseA_trace_exact inst M D n,
      rfl, hupper, ?_⟩
    · simp [phaseA, sourcePhaseAData, sourceEstimateMinimizer,
        O3.Stage8EuclideanMinimizer.euclideanPsiMinimizer]
    · exact hAdyn.2.2.2.2
    · exact O3.euclideanA_pos_of_one_le hn
  obtain ⟨xstar, hxstar⟩ := inst.minimizerNonempty
  have hfstar := positive_fstar_eq_minimizer inst hxstar
  have hBass : OGMGAssumptions phaseB := by
    rcases hBdyn with ⟨hn', hM', hthetaN, hu0, hvm1, hthetaOrd,
      htheta0, hrec, hvn⟩
    refine ⟨⟨hn', hM', hthetaN, hu0, hvm1, hthetaOrd, htheta0, hrec, hvn⟩,
      inst.convex, inst.coordinateGradient, ?_, ⟨xstar, ?_, hxstar⟩,
      hthetaN, hu0, hvm1, hthetaOrd, htheta0, hrec, hvn, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [phaseB, sourcePhaseBData] using positive_fstar_eq_sInf_range inst
    · simpa [phaseB, sourcePhaseBData] using hfstar.symm
    · change TraceExact inst.oracle
        (sourcePhaseBData inst M n (sourceU inst M n)).trace
      exact sourcePhaseB_trace_exact inst M n (sourceU inst M n)
    · rfl
    · change ∀ i ≤ n, ∀ j ≤ n,
        EuclideanInterpolationGuard M inst.oracle
          ((sourcePhaseBData inst M n (sourceU inst M n)).u i)
          ((sourcePhaseBData inst M n (sourceU inst M n)).u j)
      exact hinterp
    · simp only [phaseB, sourcePhaseBData, WasQueried,
        List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false]
      refine ⟨inst.oracle.observe
          (O3.ogmgV (O3.stage9ExecutionConfig n inst.oracle M
            (sourceU inst M n)) n), ?_, rfl⟩
      exact Or.inr rfl
    · change TerminalDescentGuard M inst.oracle
        ((sourcePhaseBData inst M n (sourceU inst M n)).u n)
        ((sourcePhaseBData inst M n (sourceU inst M n)).v n)
      exact hterminal
  have hAresult := V7.euclideanGap d n phaseA hAass
  have hBresult := V7.finiteDataOGMG d n phaseB hBass
  exact ⟨hAresult, hBresult⟩
end V7.Stage1E03
