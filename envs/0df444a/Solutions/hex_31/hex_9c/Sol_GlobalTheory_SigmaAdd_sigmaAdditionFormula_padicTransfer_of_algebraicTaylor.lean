-- Prove2me | solution 1 for GlobalTheory.SigmaAdd.sigmaAdditionFormula_padicTransfer_of_algebraicTaylor
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:18:50.018422+00:00
-- url     : https://prove2.me/submissions/f6fde694-7998-425a-bc15-bc90c97ff339

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusOneDatumModelLatticeAlgebraicData
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeColumnsModelParameterSeries
import Definitions.hex_51.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MvPowerSeriesThreeEqZeroOfSubstLines
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarAdditionFormulaPadicModelParameter
import Theorems.hex_79.hex_47.Thm_GlobalTheory_EvenTheta_Param_theta_series_map_coefficients
import Theorems.hex_99.hex_54.Thm_GlobalTheory_SigmaAdd_map_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SigmaAdd
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem solution (lam : Qbar →+* ℂ_[p]) {F G : ℂ → ℂ} (hF : AlgEnt F) (hG : AlgEnt G)
    (h : (gap (PowerSeries.mk (coef1 F)) (PowerSeries.mk (coef1 G))
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) ℂ) = 0) :
    (gap (GL3Theta.ser1 lam F) (GL3Theta.ser1 lam G)
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) ℂ_[p]) = 0 := by
  have e : ∀ {H : ℂ → ℂ}, AlgEnt H → ∃ S : PowerSeries Qbar,
      PowerSeries.mk (coef1 H) = PowerSeries.map (algebraMap Qbar ℂ) S := fun {H} hH =>
    ⟨PowerSeries.mk fun n => ⟨coef1 H n, hH.2 n⟩, by
      ext n; rw [coeff_map, coeff_mk, coeff_mk]; rfl⟩
  obtain ⟨s, hs⟩ := e hF
  obtain ⟨T, hT⟩ := e hG
  rw [hs, hT, ← map_gap] at h
  have h' : (gap s T (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) Qbar) = 0 := by
    ext d
    have := congrArg (MvPowerSeries.coeff d) h
    rw [MvPowerSeries.coeff_map, map_zero] at this
    simpa using this
  rw [Param.theta_series_map_coefficients lam _ _ hs, Param.theta_series_map_coefficients lam _ _ hT, ← map_gap, h', map_zero]
