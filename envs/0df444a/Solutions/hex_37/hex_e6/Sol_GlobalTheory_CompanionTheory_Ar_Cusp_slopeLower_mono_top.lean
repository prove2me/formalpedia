-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.slopeLower_mono_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T03:50:33.89668+00:00
-- url     : https://prove2.me/submissions/ac5c4f43-f6db-4ef8-9d29-c1e57f4cbf4c

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_eb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSumStatement
import Definitions.hex_b5.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHoldsStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Definitions.hex_63.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoefficientsStatement
import Definitions.hex_47.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightStatement
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_df.hex_db.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealConditionsStatement
import Definitions.hex_d9.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerI5Statement
import Definitions.hex_d3.hex_07.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerGlobalConditionsStatement
import Definitions.hex_4a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM1NefStatement
import Definitions.hex_32.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM2Statement
import Definitions.hex_e8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerGlobalExtraStatement
import Definitions.hex_fe.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealI6Statement
import Definitions.hex_b8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealExtraStatement
import Definitions.hex_76.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealAgreementStatement
import Definitions.hex_9e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerIntersectionExtraStatement
import Definitions.hex_ce.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerA1Statement
import Definitions.hex_14.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2Statement
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerI1Statement
import Definitions.hex_fa.hex_03.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FullIntersectionTowerI8IdentityStatement
import Definitions.hex_bb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneralStatement
import Definitions.hex_0e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportionalStatement
import Definitions.hex_d1.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibresStatement
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SlopeLowerBaseSettingsStatement
import Definitions.hex_81.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombinedStatement
import Definitions.hex_74.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseSettingOfGoodTowerStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_8e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VolumeTheoremOfInputs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_T_test_polynomial_shift_total
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_44.hex_62.Thm_PositivityTheory_Xgp_W_IsPt_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (T : Top.RootTower Ψ N)
    (II : IntersectionSystem) {C C' rd Lval : ℝ} (hCC : C ≤ C') (hrd : 1 ≤ rd) (hP : T.Proportional)
    (h : T.SlopeLower II C rd Lval) : T.SlopeLower II C' rd Lval := by
  intro B hB hB' hbad
  have h1 := h B hB hB' hbad
  have hJ : 0 < Top.testDeg Ψ N T.j := (GlobalTheory.T.test_polynomial_shift_total Ψ N T.j T.j_pos T.j_lt).2.1
  have hvol : 0 ≤ T.volT := Finset.sum_nonneg fun c _ => (hP.1 c).le
  have hB1 : (128 : ℝ) ≤ B := by exact_mod_cast hB
  have hL : 0 ≤ Top.bigLam B rd Lval := by
    unfold Top.bigLam
    have h2 : (1 : ℝ) ≤ B * rd := by nlinarith
    have := Real.log_nonneg h2
    positivity
  have hK : 0 ≤ (Fintype.card Ψ : ℝ) * ((min T.j (N - T.j) : ℕ) : ℝ) * Top.bigLam B rd Lval *
      (((Top.dimX Ψ N T.j : ℝ) + 1) * (T.volT * Top.testDeg Ψ N T.j)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hCC hK]
end GlobalTheory.CompanionTheory.Ar.Cusp
