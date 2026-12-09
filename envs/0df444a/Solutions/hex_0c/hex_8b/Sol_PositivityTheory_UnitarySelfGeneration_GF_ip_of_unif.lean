-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.ip_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:45.94654+00:00
-- url     : https://prove2.me/submissions/855eaf01-b2fa-40e4-9e3f-b4ae7ff377c7

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Definitions.hex_b9.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CcPreserving
import Definitions.hex_11.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfO
import Definitions.hex_8f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_UnitHmE
import Definitions.hex_c8.hex_b2.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_LowerWeightVolume
import Definitions.hex_1d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCellMongeAmpereDensityConstant
import Definitions.hex_0d.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereSingularTotalMassDegree
import Definitions.hex_25.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralParametrizedCover
import Definitions.hex_a0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCell
import Definitions.hex_c0.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityDiagonalLevi
import Definitions.hex_92.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SepCountEqFactorialDegree
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_bd.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductMapIff
import Definitions.hex_51.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExists
import Definitions.hex_6b.hex_5c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjEmbRtOfNe
import Definitions.hex_63.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_UnifMetricScalar
import Definitions.hex_24.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MetricChangeOfFrame
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_be.hex_a2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LeadMinorSmulOne
import Theorems.hex_d1.hex_a0.Thm_PositivityTheory_UnitarySelfGeneration_GF_ip_unique
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5a.hex_26.Thm_GlobalTheory_ArchMetricCompare_carry_isAH
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_0a.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isTanAt_left
import Theorems.hex_d6.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isTanAt_right
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT Formalism.L2.LamCM
open scoped Matrix ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}
namespace PositivityTheory.UnitarySelfGeneration.GF
theorem _root_.solution {z : Sp ℂ ⟶ Xo.X} (Φ : FibKey Xo ℂ z) {g : ℕ} (u : HolUnif Φ.T.t.G Φ.T.t.PP.L g)
    {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (hA : u.IsAH Hm χ)
    {v w : GlobalTheory.CompanionTheory.Ar.epsAt z ⟶ Xo.univ.t.G} {c₀ : ℂ}
    (h : GlobalTheory.CompanionTheory.Ar.HodgeIP Xo.univ.t.G Xo.univ.t.PP.L z v w c₀) {v' w' : epsR ℂ ⟶ Φ.T.t.G} {a b : Fin g → ℂ}
    (e1 : v'.left ≫ Φ.m.φ = v.left) (e2 : w'.left ≫ Φ.m.φ = w.left) (d1 : u.IsDiff a v') (d2 : u.IsDiff b w') :
    c₀ = Real.pi * hermForm Hm b a := by
  obtain ⟨w₀, hw₀, -⟩ := Φ.m.lin
  have hL := Φ.T.t.PP.isLB
  have hM := pull_isLB Xo.univ.t.PP.isLB Φ.m.φ
  let u₁ : HolUnif Φ.T.t.G (Xo.univ.t.PP.L.pull Φ.m.φ) g := GlobalTheory.ArchMetricCompare.carry u hL hM hw₀
  have hA₁ : u₁.IsAH Hm χ := GlobalTheory.ArchMetricCompare.carry_isAH hL hM hw₀ hA
  exact ip_unique Φ h ⟨h.1, h.isTanAt_left, h.isTanAt_right, Φ.T.t.G, inferInstance, Φ.m.φ, g, u₁, Hm, χ,
    v', w', a, b, Φ.m.cart, hA₁, e1, e2, d1, d2, rfl⟩
end PositivityTheory.UnitarySelfGeneration.GF
