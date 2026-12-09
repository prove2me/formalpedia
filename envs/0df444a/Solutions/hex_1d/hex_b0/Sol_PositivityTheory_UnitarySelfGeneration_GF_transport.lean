-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GF.transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T18:42:48.978294+00:00
-- url     : https://prove2.me/submissions/b148e1df-f716-4916-ba32-8ee2c10a033d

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
import Theorems.hex_3e.hex_58.Thm_PositivityTheory_UnitarySelfGeneration_GF_ip_iff
import Theorems.hex_29.hex_c3.Thm_PositivityTheory_UnitarySelfGeneration_GF_valAt_unique
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c2.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Small_tanF_hom
import Theorems.hex_3f.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_Small_tanY_hom
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_41.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Small_tanF___629e1519c217
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
    {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} {y₁ : (Σ k, J k) → Ω}
    (𝔐 : GlobalTheory.CompanionTheory.Ar.HodgeCpt Y S y₁) (z : Sp ℂ ⟶ 𝔐.X) (y : FrPt Xo c (CAt σ))
    (hz : z ≫ 𝔐.f = GlobalTheory.CompanionTheory.Ar.Small.ptY Y y) (τ : E →+* ℂ) {n : ℕ} (ιx : Fin n → Fin (Dw.mult τ))
    (b : Fin n → 𝔐.Li)
    (hb : ∀ i, ∃ v : GlobalTheory.CompanionTheory.Ar.epsAt z ⟶ 𝔐.t.G, 𝔐.M.ValAt z (b i) v ∧
      v.left ≫ 𝔐.m.φ = GlobalTheory.CompanionTheory.Ar.Small.tanY Y y τ (ιx i))
    (Γ : Matrix (Fin n) (Fin n) ℂ) (hΓ : 𝔐.M.GramAt 𝔐.t.PP.L z b Γ) :
    ∃ (z' : Sp ℂ ⟶ Xo.X) (v : Fin n → (GlobalTheory.CompanionTheory.Ar.epsAt z' ⟶ Xo.univ.t.G)), z' = y.x ∧
      (∀ i, (v i).left = y.u τ (ιx i)) ∧
      ∀ p q, GlobalTheory.CompanionTheory.Ar.HodgeIP Xo.univ.t.G Xo.univ.t.PP.L z' (v p) (v q) (Γ p q) := by
  obtain ⟨v, hv, hI⟩ := hΓ
  have e : ∀ i, (v i).left ≫ 𝔐.m.φ = GlobalTheory.CompanionTheory.Ar.Small.tanY Y y τ (ιx i) := fun i => by
    obtain ⟨w, h1, h2⟩ := hb i
    rw [valAt_unique 𝔐 z (hv i) h1, h2]
  let zY : Sp ℂ ⟶ Y.X := GlobalTheory.CompanionTheory.Ar.Small.ptY (S := CAt σ) Y y
  let zF : Sp ℂ ⟶ Xo.XF c := GlobalTheory.CompanionTheory.Ar.Small.ptF (S := CAt σ) y
  let zU : Sp ℂ ⟶ Xo.X := y.x
  let vY : Fin n → (GlobalTheory.CompanionTheory.Ar.epsAt zY ⟶ Y.t.G) := fun i =>
    Over.homMk (GlobalTheory.CompanionTheory.Ar.Small.tanY (S := CAt σ) Y y τ (ιx i)) (GlobalTheory.CompanionTheory.Ar.Small.tanY_hom Y y τ (ιx i))
  let vF : Fin n → (GlobalTheory.CompanionTheory.Ar.epsAt zF ⟶ Y.oF.t.G) := fun i =>
    Over.homMk (GlobalTheory.CompanionTheory.Ar.Small.tanF (S := CAt σ) Y y τ (ιx i)) (GlobalTheory.CompanionTheory.Ar.Small.tanF_hom Y y τ (ιx i))
  let vU : Fin n → (GlobalTheory.CompanionTheory.Ar.epsAt zU ⟶ Xo.univ.t.G) := fun i => Over.homMk (y.u τ (ιx i)) (y.tan τ (ιx i)).1
  refine ⟨zU, vU, rfl, fun _ => rfl, fun p q => ?_⟩
  have h1 := (ip_iff 𝔐.m z zY hz _ _ (vY p) (vY q) _ (e p).symm (e q).symm).1 (hI p q)
  have h2 := (ip_iff Y.m zF zY rfl (vF p) (vF q) (vY p) (vY q) _ rfl rfl).2 h1
  exact (ip_iff Y.m0.toSABMap zF zU (GlobalTheory.CompanionTheory.Ar.Small.ptF_fst y) (vF p) (vF q) (vU p) (vU q) _
    (GlobalTheory.CompanionTheory.Ar.Small.tanF_φ Y y τ (ιx p)).symm (GlobalTheory.CompanionTheory.Ar.Small.tanF_φ Y y τ (ιx q)).symm).1 h2
end PositivityTheory.UnitarySelfGeneration.GF
