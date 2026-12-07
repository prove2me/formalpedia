-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Ball.sup_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:24.332999+00:00
-- url     : https://prove2.me/submissions/f2cebadc-5cfb-4026-bd4a-a279b9fd1e01

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_51.hex_9a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsBisTer
import Definitions.hex_63.hex_d9.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DiscreteSeriesUnitarySmoothBasicImports
import Definitions.hex_0d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorDecompositionInjectiveParameters
import Definitions.hex_51.hex_4f.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsFRepDualStandardUnitaryRep
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_75.hex_5d.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BetaInfEqIntegralOfIntegrableCoefficientImports
import Definitions.hex_c8.hex_40.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselNormSqEqConstMulArchPairingImports
import Definitions.hex_15.hex_6a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_DecayThresholdsOfSpectralGapConditionImports
import Definitions.hex_ee.hex_9d.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselNormSqEqBigCellNormSqAltImports
import Definitions.hex_14.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyShapeGaps
import Definitions.hex_0f.hex_31.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_AemeasurableBesselNormIntegrandBigCellImports
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_6c.hex_74.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NormSqIntegralInnerWeightLeImports
import Definitions.hex_23.hex_e2.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ImportsMore
import Definitions.hex_e7.hex_78.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_SumNormSqHermTranslatesOrthonormalImports
import Definitions.hex_89.hex_5b.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_WeilFormulaIntegrableComplexImports
import Definitions.hex_70.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapCoefficientBoundStatement
import Definitions.hex_43.hex_3e.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_CasimirScalarOfCapelliDeterminantEigenvalueImpor
import Definitions.hex_1b.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_FrameWConjMatrixUnitsImports
import Definitions.hex_15.hex_ae.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ExistsLieUnitaryElementSimpleRootImports
import Definitions.hex_97.hex_6a.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ProductMomentBoundDensityMassOneImports
import Definitions.hex_1a.hex_d3.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_NumericalFamilyProductBoundConstantLeImports
import Definitions.hex_87.hex_fe.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselFunctionLocalityInvariantFactorFiniteSumIm
import Definitions.hex_c9.hex_90.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_FactorizationOfConjHomogeneousAndHomogeneous
import Definitions.hex_2f.hex_51.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_ExistsRegularRepBesselBigCellVectorEqBesselImpor
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigenDual
import Definitions.hex_3f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellExpansionSmulStatement
import Definitions.hex_6a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellExpansionOfBesselFunctionZeroStatement
import Definitions.hex_e2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BaseRepCapelliEigen
import Definitions.hex_11.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsCoefContinuousOn
import Definitions.hex_c3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_N1AddEZLe
import Definitions.hex_cd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsqNonneg
import Definitions.hex_7a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopNum
import Definitions.hex_4e.hex_db.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_FamilyThroughDiscreteSeries
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_83.hex_9e.Thm_GlobalTheory_SupMeas_isCoef_continuousOn
import Theorems.hex_ad.hex_6a.Thm_GlobalTheory_T_aemeasurable_besselNormIntegrand_bigCell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Ball
namespace CompanionTheory.WaveGrid.Ball
theorem _root_.solution : Hyps → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (R : (Fin (2 * P.r + P.k + 1) → ℤ) → Rep P.k P.r) (l : ∀ ν, (R ν).H → Wp) (l' : ∀ ν, (R ν).H → Wq) (dg : (Fin (2 * P.r + P.k + 1) → ℤ) → ℝ) (s : (Fin (2 * P.r + P.k + 1) → ℤ) → ℂ) (J : (Fin (2 * P.r + P.k + 1) → ℤ) → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (tau : (Fin (2 * P.r + P.k + 1) → ℤ) → Finset (Fin (2 * P.r + P.k + 1)) → ℂ), Num P.k P.r lam P.u b bv ga h q0 → Sup0 p lam q0 R l l' dg s J tau → ∀ ν, AEMeasurable fun c : Fin (P.r + 1) → ℂ => ENNReal.ofReal (TBB.Ew p (fun _ => 1) (J ν) (P.r + 1) [] (TBB.bigPt P.r c)) := by
  intro _ P Wp Wq _ _ _ _ _ _ p lam b bv ga h q0 R l l' dg s J tau _ hS ν
  apply GlobalTheory.T.aemeasurable_besselNormIntegrand_bigCell
  by_cases hν : n1 ν ≤ q0 ∧ NzOn (R ν) (l ν) ∧ NzOn (R ν) (l' ν)
  · exact GlobalTheory.SupMeas.isCoef_continuousOn (hS.fam ν hν.1) (hS.coef ν hν.1 hν.2.1 hν.2.2).1
  · rw [hS.zero ν hν]
    exact continuousOn_const
end CompanionTheory.WaveGrid.Ball
