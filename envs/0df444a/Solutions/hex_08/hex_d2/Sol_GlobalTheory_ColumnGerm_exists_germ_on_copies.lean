-- Prove2me | solution 1 for GlobalTheory.ColumnGerm.exists_germ_on_copies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:21:09.801019+00:00
-- url     : https://prove2.me/submissions/f01499fd-3d80-4cf1-bf6f-489ceab3b8ec

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Definitions.hex_e2.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogarithmSumIntegralAdditiveStatement
import Definitions.hex_16.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActionLinearLogCoordinatesIntegralStatement
import Definitions.hex_2a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogIntegralUnitsSubgroupExpHomProofStatement
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinearStatement
import Definitions.hex_fa.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnitStatement
import Definitions.hex_e0.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugeHermitianCombinationOfStepsStatement
import Definitions.hex_0b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesCoeffUniformlyContinuousInCoeffsProofStatement
import Definitions.hex_28.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionIntegralPointOfStepsStatement
import Definitions.hex_c1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitIsotropicFrameIntegralOfStepsStatement
import Definitions.hex_4a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeIdempotentApproximationsDVRProofStatement
import Definitions.hex_11.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitEntriesMatrixInverseClosedProof
import Definitions.hex_89.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationEqPartialLogCoordsProofStatement
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProofStatement
import Definitions.hex_b0.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitActionLieAlgebraOfPrimeIdempotentApproxStatement
import Definitions.hex_3c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaOperatorFrameSeriesOfStepsStatement
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionIntegralOfLimitStepsStatement
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRetractionOfLimitStepsStatement
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGermOnCopiesSameValue
import Theorems.hex_da.hex_b5.Thm_GlobalTheory_ColumnGerm_exists_nabX_eq
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_44.hex_35.Thm_GlobalTheory_IsoTriv_limitEntriesMatrixInverseClosed_proof
import Theorems.hex_76.hex_cc.Thm_GlobalTheory_T_action_linear_logCoordinates_integral
import Theorems.hex_20.hex_f2.Thm_GlobalTheory_T_canonGaugeBiadditive_of_logSum_actionLinear
import Theorems.hex_ee.hex_55.Thm_GlobalTheory_T_columnInclusionIntegral_of_limitSteps
import Theorems.hex_60.hex_97.Thm_GlobalTheory_T_columnInclusionRetraction_of_limitSteps
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_T_constCoeffOperatorLinearSubstitution_proof
import Theorems.hex_d5.hex_63.Thm_GlobalTheory_T_frameSeriesExpSum_of_actionLinear_logUnit
import Theorems.hex_b5.hex_e6.Thm_GlobalTheory_T_gaugeHermitianCombination_of_steps
import Theorems.hex_b2.hex_5b.Thm_GlobalTheory_T_invariantDerivationEqPartialLogCoords_proof
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_T_limitActionIntegralPoint_of_steps
import Theorems.hex_37.hex_05.Thm_GlobalTheory_T_limitActionLieAlgebra_of_primeIdempotentApprox
import Theorems.hex_dc.hex_a2.Thm_GlobalTheory_T_limitIsotropicFrameIntegral_of_steps
import Theorems.hex_1a.hex_0b.Thm_GlobalTheory_T_logIntegralUnitsSubgroupExpHom_proof
import Theorems.hex_b4.hex_f5.Thm_GlobalTheory_T_logarithm_sum_integral_additive
import Theorems.hex_d1.hex_62.Thm_GlobalTheory_T_nablaOperatorFrameSeries_of_steps
import Theorems.hex_f3.hex_b7.Thm_GlobalTheory_T_primeIdempotentApproximationsDVR_proof
import Theorems.hex_fc.hex_24.Thm_GlobalTheory_T_seriesCoeffUniformlyContinuousInCoeffs_proof
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ColumnGerm
namespace GlobalTheory.ColumnGerm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H) (Xo : Moduli Dw l) (c : Coeff l), letI := H.starRing; ∀ (p : ℕ) [Fact p.Prime] (la : PointsOfFlagModel.abelian₂ p c) (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ), OverLa la.1 T.V io e → ∀ (y : IntFr Xo c T io) (Ch : IntegralChartA3 Xo c T io y) (X : ValExt T p) (cx : Lt1 Dw → ℕ) (n : ℕ) (B : ∀ f : Lt1 Dw, Fin (rk f) → Fin n → T.V), IsCols c T io p cx B → ∀ (N k : ℕ) (f : MvPowerSeries (Σ _ : GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.Col cx, Fin (chD Ch.ch)) X.C), MvIsInt (vX_vp X) f → ∃ g : PS X.C n (chD Ch.ch), MvIsInt (vX_vp X) g ∧ (((N : ℝ) : ℝ) : WithTop ℝ) ≤ vX_vp X (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.nabX Ch X cx B k g - derivAt0 (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.polyH X.C cx) (MvPowerSeries.subst (GlobalTheory.IndefiniteRowSideFullHecke.LocalValuationColumns.expH Ch X cx) f)) := by
  intro E _ _ _ H Dw l Xo c
  letI := H.starRing
  intro p _ la T io e _ y Ch X cx n B hB N k f hf
  have hadd := GlobalTheory.T.logarithm_sum_integral_additive
  have hact := GlobalTheory.T.action_linear_logCoordinates_integral
  have hunit := GlobalTheory.T.logIntegralUnitsSubgroupExpHom_proof
  have hcont := GlobalTheory.T.seriesCoeffUniformlyContinuousInCoeffs_proof
  have hbi := GlobalTheory.T.canonGaugeBiadditive_of_logSum_actionLinear hadd hact
  have hfr := GlobalTheory.T.frameSeriesExpSum_of_actionLinear_logUnit hact hunit
  have hfin := GlobalTheory.T.gaugeHermitianCombination_of_steps hadd hact hunit hbi
  have hla := GlobalTheory.T.limitActionLieAlgebra_of_primeIdempotentApprox GlobalTheory.T.primeIdempotentApproximationsDVR_proof
  have hlp := GlobalTheory.T.limitActionIntegralPoint_of_steps hadd hact hcont
  have hlf := GlobalTheory.T.limitIsotropicFrameIntegral_of_steps hadd hact hunit hbi hfr hfin hcont
  obtain ⟨g, hg, h⟩ := exists_nabX_eq (GlobalTheory.T.nablaOperatorFrameSeries_of_steps GlobalTheory.T.invariantDerivationEqPartialLogCoords_proof GlobalTheory.T.constCoeffOperatorLinearSubstitution_proof hfr) (GlobalTheory.T.columnInclusionIntegral_of_limitSteps hla hlp hlf)
    (GlobalTheory.T.columnInclusionRetraction_of_limitSteps hla hlp GlobalTheory.IsoTriv.limitEntriesMatrixInverseClosed_proof) hunit hfr (fun _ => rfl) Ch X cx B hB k f hf
  refine ⟨g, hg, ?_⟩
  rw [h, sub_self, AddValuation.map_zero]
  exact le_top
end GlobalTheory.ColumnGerm
