-- Prove2me | solution 1 for GlobalTheory.RowClaim.RealTypeOf.formTop_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:12:00.145339+00:00
-- url     : https://prove2.me/submissions/02c8848b-93f9-4338-be37-e72923a1592c

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDataStabilizer
import Definitions.hex_85.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemLevelOfThetaDatumNeZero
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPolynomialModelCoefficientSpaceRealPoints
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealModelSq
import Theorems.hex_e3.hex_f6.Thm_GlobalTheory_RowClaim_RealTypeOf_realGL_cast_inv
import Theorems.hex_9e.hex_67.Thm_GlobalTheory_RowClaim_RealTypeOf_finHom_cast_finPart
import Theorems.hex_42.hex_f4.Thm_GlobalTheory_RowClaim_RealTypeOf_co_real
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0f.hex_5e.Thm_GlobalTheory_ChiGrid_colY_m
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_99.hex_c9.Thm_GlobalTheory_LevelNbhd_finPartG_mem_GfC
import Theorems.hex_dc.hex_24.Thm_GlobalTheory_LevelNbhd_inv_finPartG_mul_mem_GinfC
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowClaim GlobalTheory.RowClaim.RealTypeOf
open GlobalTheory.CoefModel
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.RowClaim.RealTypeOf
theorem _root_.solution (ch : Choice R) (hc : R.cX.Is)
    (j : VV ℂ (listedWt ch.G (.grid 0 D.R.m)) →ₗ[ℂ] R.cX.W) (hj : ∀ w, j (ch.S.co w) = w) (t : T) (y : (R.HX t).H)
    (g : GA D (ch.G.V (.grid 0 D.R.m))) :
    formTop ch t y g = R.prX (j (rhoK (listedWt ch.G (.grid 0 D.R.m)) (realGL ch.W.θ (ch.G.V (.grid 0 D.R.m)) g⁻¹)
      (ch.S.formC t y (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (ch.G.V (.grid 0 D.R.m)) g)))) ch.cv.v := by
  obtain ⟨g', hg'⟩ : ∃ g' : GA D D.sp.X', g' = cast (congrArg (fun X : LSp D => GA D X.sp) (colY_m R.toLevCh)) g := ⟨_, rfl⟩
  have hL : formTop ch t y g = R.prX (R.cX.ρ g'⁻¹ ((R.HX t).e y ((finHom D.sp.X').rangeRestrict g'))) ch.cv.v := by
    subst hg'
    rfl
  have hG : realGL ch.W.θ (ch.G.V (.grid 0 D.R.m)) g⁻¹ =
      fun τ => castGL (rank_zero_m ch.G) (realGL ch.W.θ D.sp.X' g'⁻¹ τ) := by
    funext τ
    have := realGL_cast_inv ch.W.θ (columnBlock R.toLevCh D.R.m) (colY_m R.toLevCh) g τ
    rw [← hg'] at this
    exact this
  have hF' : ch.S.formC t y (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (ch.G.V (.grid 0 D.R.m)) g) =
      ch.S.co ((R.HX t).e y ((finHom D.sp.X').rangeRestrict g')) := by
    have := finHom_cast_finPart (columnBlock R.toLevCh D.R.m) (colY_m R.toLevCh) g
    rw [← hg'] at this
    exact congrArg (fun z => ch.S.co ((R.HX t).e y z)) this
  obtain ⟨k, hkdef⟩ : ∃ k, k = GlobalTheory.LevelNbhd.finPartG D.sp.X' g' := ⟨_, rfl⟩
  have hk : k ∈ GfC D.sp.X' := hkdef ▸ GlobalTheory.LevelNbhd.finPartG_mem_GfC _ _
  have hu : k⁻¹ * g' ∈ GinfC D.sp.X' := hkdef ▸ GlobalTheory.LevelNbhd.inv_finPartG_mul_mem_GinfC _ _
  have hinv : g'⁻¹ = (k⁻¹ * g')⁻¹ * k⁻¹ := by group
  have hρ : R.cX.ρ g'⁻¹ = R.cX.ρ (k⁻¹ * g')⁻¹ := by rw [hinv, map_mul, hc.1 _ (inv_mem hk), mul_one]
  have hfin : realGL ch.W.θ D.sp.X' k⁻¹ = 1 := funext fun τ => by
    show Formalism.UG.bc (ch.W.θ τ) (infHom D.sp.X' k⁻¹) = 1
    rw [show infHom D.sp.X' k⁻¹ = 1 from inv_mem hk, map_one]
  have hR : realGL ch.W.θ D.sp.X' g'⁻¹ = realGL ch.W.θ D.sp.X' (k⁻¹ * g')⁻¹ := by
    rw [hinv, map_mul, hfin, mul_one]
  have h2 : realGL ch.W.θ (ch.G.V (.grid 0 D.R.m)) g⁻¹ =
      fun τ => castGL (rank_zero_m ch.G) (realGL ch.W.θ D.sp.X' (k⁻¹ * g')⁻¹ τ) := hG.trans (by rw [hR])
  have e1 : rhoK (listedWt ch.G (.grid 0 D.R.m)) (realGL ch.W.θ (ch.G.V (.grid 0 D.R.m)) g⁻¹)
      (ch.S.formC t y (GlobalTheory.IndefiniteRowSideFullHecke.BasisPolynomialParabolics.fp (ch.G.V (.grid 0 D.R.m)) g)) =
      rhoK (listedWt ch.G (.grid 0 D.R.m)) (fun τ => castGL (rank_zero_m ch.G) (realGL ch.W.θ D.sp.X' (k⁻¹ * g')⁻¹ τ))
        (ch.S.co ((R.HX t).e y ((finHom D.sp.X').rangeRestrict g'))) :=
    congr (congrArg (fun M => ⇑(rhoK (listedWt ch.G (.grid 0 D.R.m)) M)) h2) hF'
  have key := (congrArg j e1).trans ((congrArg j (co_real ch hc _ (inv_mem hu) _).symm).trans
    ((hj _).trans (LinearMap.congr_fun hρ.symm _)))
  exact hL.trans (congrArg (fun z => R.prX z ch.cv.v) key.symm)
end GlobalTheory.RowClaim.RealTypeOf
