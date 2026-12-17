-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.evR_ruleTop_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:39:13.309488+00:00
-- url     : https://prove2.me/submissions/1e199372-72df-4693-bdd7-c85deeff4a30

import Mathlib
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThProps
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c6.hex_ed.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsVanBdOfMemExtVanZ
import Definitions.hex_b1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonModification
import Definitions.hex_43.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoOfCoboundary
import Definitions.hex_81.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmplePullbackPowerDivOfLocallyAmpleStatement
import Definitions.hex_6e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BorelWeilFlagModelDetInverseIsAmpleLocalStatement
import Definitions.hex_48.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagNonempty
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_b7.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsNonvanishingOfToroidal
import Theorems.hex_4e.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_Rec_val_ne_zero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_8d.hex_76.Thm_GlobalTheory_ArcPts_Special_exists_chart
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_12.hex_72.Thm_GlobalTheory_ArtinKernel_exists_chart
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_fe.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_OntoDef_evR_ruleTop
import Theorems.hex_55.hex_b8.Thm_GlobalTheory_DenseFibreIso_exists_chart
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_FibreFrame_exists_chart
import Theorems.hex_bc.hex_2d.Thm_GlobalTheory_FlagMod_Frames_isLB_LL
import Theorems.hex_23.hex_73.Thm_GlobalTheory_FlagMod_frX_snd
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FlagTan_exists_chart
import Theorems.hex_0e.hex_bd.Thm_GlobalTheory_FockCompare_RealChart_exists_chart
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_63.hex_65.Thm_GlobalTheory_FrameCompare_val_ne_zero
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_db.hex_a1.Thm_GlobalTheory_KeyKa_KaHol_exists_chart
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_43.hex_05.Thm_GlobalTheory_LocM_Mdl_exists_chart
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_LocalLift_exists_chart
import Theorems.hex_3f.hex_e7.Thm_GlobalTheory_PointOfFrames_exists_frBor
import Theorems.hex_4b.hex_11.Thm_GlobalTheory_PowUnif_exists_chart
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_e7.hex_d1.Thm_GlobalTheory_RootConst_exists_chart
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_SS_WeakNeronEx_exists_chart
import Theorems.hex_3b.hex_c4.Thm_GlobalTheory_SelfCube_exists_chart
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR
import Theorems.hex_6d.hex_2a.Thm_GlobalTheory_ShFam_Descent_exists_chart
import Theorems.hex_0d.hex_15.Thm_GlobalTheory_ShFam_Descent_exists_frBor
import Theorems.hex_a1.hex_4c.Thm_GlobalTheory_ShFam_EigLoc_exists_chart
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_66.hex_9e.Thm_GlobalTheory_ThetaModelGroup_exists_chart
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9a.hex_28.Thm_GlobalTheory_ValNorm_exists_frBor
import Theorems.hex_3f.hex_28.Thm_GlobalTheory_ZH_Regular_val_ne_zero
import Theorems.hex_60.hex_09.Thm_GlobalTheory_ZH_ToImm_exists_chart
import Theorems.hex_14.hex_87.Thm_GlobalTheory_ZM_CoordChart_exists_chart
import Theorems.hex_64.hex_c0.Thm_GlobalTheory_ZM_LocalCoord_exists_chart
import Theorems.hex_bb.hex_20.Thm_GlobalTheory_ZM_OpenFamily_exists_chart
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.HSApp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ}
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution (T : TorFlag Xo c) (e : Ix Dw → ℤ) (θ : (T.X.F.LL e).Sec) (y : FrPt Xo c (CAt σ))
    (hy : ∀ s, T.X.ptY y s ∈ nonzeroLocus θ) (hO : ⊤ ≤ T.X.ptY y ⁻¹ᵁ flagOpen T.X) :
    evR Xo c (GlobalTheory.CompanionTheory.Ar.OntoDef.ruleTop T.X e (H0.ofSec (flagStr T.X) ⊤ θ)) y ≠ 0 := by
  classical
  have hr : _root_.IsReduced (CAt σ) := (inferInstance : _root_.IsReduced ℂ)
  have hsub : ∀ s s' : Sp (CAt σ), s = s' := Subsingleton.elim (α := PrimeSpectrum ℂ)
  let pt : Sp (CAt σ) := (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ)
  obtain ⟨k, hk⟩ := ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_chart (T.X.F.isLB_LL e) (T.X.ptY y pt)
  have hz : ⊤ ≤ T.X.ptY y ⁻¹ᵁ T.X.F.U k := fun s _ => by
    rw [hsub s pt]
    exact hk
  have hl := T.X.lies_ptY y
  obtain ⟨Q, hQ⟩ := T.X.top.exists_chartFr (GlobalTheory.FlagMod.frX_snd y) hl.1 k hz
  obtain ⟨t, ht⟩ := hQ.exists_frBor hl
  rw [GlobalTheory.CompanionTheory.Ar.OntoDef.evR_ruleTop _ hO hQ ht]
  let z : Sp (CAt σ) ⟶ T.X.YY := T.X.ptY y
  have h₁ := val_ne_zero (flagStr T.X) θ z k hz hy
  exact mul_ne_zero (M₀ := ℂ) (Units.ne_zero (M₀ := ℂ) (∏ ix, t ix ^ e ix : (CAt σ)ˣ)) h₁
end GlobalTheory.CompanionTheory.Ar.Rec
