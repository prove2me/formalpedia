-- Prove2me | Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesAtOfExpRelation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesAtOfExpRelation
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T08:48:38.537637+00:00
-- url     : https://prove2.me/theorems/e9885d4c-8549-585a-92d0-22023482ccf3
-- title:
--   Series At Of Exp Relation
-- statement:
--   Definitions and structural lemmas for Series At Of Exp Relation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesAtOfExpRelation.lean

import Mathlib
import Definitions.hex_83.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistDataAgreeAcrossCoefficientsLocalized
import Definitions.hex_60.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetupLGood
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_8a.hex_06.Thm_Formalism_FourierDecayAlt_P_A6x7_big
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_e4.hex_2c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_supp
import Theorems.hex_c2.hex_61.Thm_Formalism_FourierDecayAlt_P_G3_aux
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_scalar
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_f8.hex_18.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_scalar
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_f6.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_coef
import Theorems.hex_22.hex_25.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_coef
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_47.hex_ee.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_lam_C
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_72.hex_e5.Thm_Formalism_L2_Col_SameAt_sup
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_5b.hex_61.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_theta_eq
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_35.hex_21.Thm_Formalism_MainNotions_Lnk_Mod_reads
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_PlaneGram_CostOK_sum
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_e9.hex_32.Thm_GlobalTheory_EigFlat_sum_eq
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_43.hex_38.Thm_GlobalTheory_Ex_FamVal_th_eq
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_93.hex_5b.Thm_GlobalTheory_Ex_GtValues_theta_eq
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_FieldModel_HasModel_sup
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_75.hex_fe.Thm_GlobalTheory_GLp_Model_theta_eq
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_GeoGraft_Keeps_refl
import Theorems.hex_66.hex_ba.Thm_GlobalTheory_HeightCounting_Fin3_isDatum_eq
import Theorems.hex_34.hex_2a.Thm_GlobalTheory_HeightCounting_Fin3_pinL
import Theorems.hex_80.hex_51.Thm_GlobalTheory_HeightCounting_Fin3_setupL_good
import Theorems.hex_1d.hex_26.Thm_GlobalTheory_HeightCounting_Fin3_theta_eq
import Theorems.hex_5f.hex_79.Thm_GlobalTheory_HeightCounting_Fin3_univL
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_KS_InvField_aux
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_LocM_Per_Rel_elt
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Mem_Col2_IsSubLev_rat
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_Mem_R3_Tr_famTie_imp
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_a1.hex_b4.Thm_GlobalTheory_OneBasis_ShortSum_sum_eq
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_1c.hex_96.Thm_GlobalTheory_QBinomialSum_sum_eq
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_40.hex_65.Thm_GlobalTheory_SS_FrobField_Good_sup
import Theorems.hex_68.hex_06.Thm_GlobalTheory_SatLin_aux
import Theorems.hex_cf.hex_ee.Thm_GlobalTheory_SeriesTie_ExportTie_rat
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_d8.hex_c6.Thm_GlobalTheory_ShFam_FinalTheorems_xi_eq
import Theorems.hex_68.hex_76.Thm_GlobalTheory_ShFam_UnfFam_U_eq
import Theorems.hex_3b.hex_ed.Thm_GlobalTheory_ShFam_UnfFam_xi_eq
import Theorems.hex_51.hex_9a.Thm_GlobalTheory_ShortValueCompare_sum_eq
import Theorems.hex_b1.hex_1e.Thm_GlobalTheory_SimilTheta_theta_eq
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_ThetaValueWeight_sum_eq
import Theorems.hex_10.hex_3f.Thm_GlobalTheory_TriangularFrame_sum_eq
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_e5.hex_65.Thm_GlobalTheory_TwistChoice_SameExport_refl
import Theorems.hex_f3.hex_bb.Thm_GlobalTheory_TwistChoice_SameField_refl
import Theorems.hex_c0.hex_f4.Thm_GlobalTheory_UT_PrimPull_CoefPull_off
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
import Theorems.hex_f1.hex_a7.Thm_GlobalTheory_ZH_ClosLift_big
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_6c.hex_98.Thm_GlobalTheory_ZH_TestMap_big
import Theorems.hex_27.hex_d3.Thm_GlobalTheory_ZH_TorsCrd_big
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_f4.hex_c9.Thm_PI_QmIndepW_scalar
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum
import Theorems.hex_63.hex_11.Thm_PI_TCS_Tr_sup
import Theorems.hex_c5.hex_d6.Thm_PI_TCS_coef
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_8d.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_CubeCoordinateSums_th_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeightCounting.Fin3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top
  GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore false
set_option backward.isDefEq.lazyProjDelta false
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {P : Pre2 K w}
variable {x : St P} (L : LocAll (lay0 (Dof x)))
section
variable {S U : Formalism.BasicNotions.TH.HSp (Dof x)}
private theorem p2m_placeMap (F : GlobalTheory.ExportSeries.Frame S U) (a) :
    GlobalTheory.ExportSeries.Frame.placeMap (frL L F) a = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Frame.placeMap F (by with_unfolding_all exact (a :)) :)) := by
  delta GlobalTheory.ExportSeries.Frame.placeMap
  rewrite [placeModel_eq x.o.Z (oL x L).Z]
  exact rfl
private theorem p2m_vecAt (Z : GlobalTheory.ExportSeries.Base S U) (Q) (φ) :
    GlobalTheory.ExportSeries.Base.vecAt (baseL L Z) Q φ = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.vecAt Z (by with_unfolding_all exact (Q :)) (by with_unfolding_all exact (φ :)) :)) := by
  delta GlobalTheory.ExportSeries.Base.vecAt GlobalTheory.ExportSeries.Frame.vec
  rewrite [show (baseL L Z).F = frL L Z.F from rfl, p2m_placeMap L Z.F]
  with_unfolding_all apply rfl
private theorem p2m_vecFlat (Z : GlobalTheory.ExportSeries.Base S U) (t : GlobalTheory.ExportSeries.Twist (DL x L) Circle) :
    GlobalTheory.ExportSeries.Base.vecFlat (baseL L Z) t = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.vecFlat Z (twB L t) :)) := by
  delta GlobalTheory.ExportSeries.Base.vecFlat
  with_unfolding_all apply p2m_vecAt L Z
private theorem p2m_classSum (Z : GlobalTheory.ExportSeries.Base S U) (ω) (t : GlobalTheory.ExportSeries.Twist (DL x L) Circle) {I : Type} [Fintype I] (h : I → _) :
    GlobalTheory.ExportSeries.Base.classSum (baseL L Z) ω t h = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.classSum Z (by with_unfolding_all exact (ω :)) (twB L t) (by with_unfolding_all exact (h :)) :)) := by
  delta GlobalTheory.ExportSeries.Base.classSum
  rewrite [p2m_vecFlat L Z t]
  with_unfolding_all apply rfl
private theorem p2m_genSet (Z : GlobalTheory.ExportSeries.Base S U) (ω) (t : GlobalTheory.ExportSeries.Twist (DL x L) Circle) (h) (P) :
    GlobalTheory.ExportSeries.Base.genSet (baseL L Z) ω t h P = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.genSet Z (by with_unfolding_all exact (ω :)) (twB L t) (by with_unfolding_all exact (h :)) (by with_unfolding_all exact (P :)) :)) := by
  delta GlobalTheory.ExportSeries.Base.genSet GlobalTheory.ExportSeries.Base.gen
  rewrite [p2m_vecFlat L Z t]
  with_unfolding_all apply rfl
private theorem p2m_vecFam (Z : GlobalTheory.ExportSeries.Base S U) {C : Type} (Q) (Φ : ∀ PP, C → _) :
    GlobalTheory.ExportSeries.Base.vecFam (baseL L Z) Q Φ = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.vecFam Z (C := C) (by with_unfolding_all exact (Q :)) (by with_unfolding_all exact (Φ :)) :)) := by
  funext a
  delta GlobalTheory.ExportSeries.Base.vecFam
  with_unfolding_all apply p2m_vecAt L Z
private theorem p2m_xiCoef (Z : GlobalTheory.ExportSeries.Base S U) {C : Type} [AddCommGroup C] [Fintype C] (ω) (u : GlobalTheory.ExportSeries.UnivTwist (DL x L) C) (Q) (Φ) (h) (P) (a) :
    GlobalTheory.ExportSeries.Base.xiCoef (baseL L Z) ω u Q Φ h P a = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.xiCoef Z (by with_unfolding_all exact (ω :)) ⟨(by with_unfolding_all exact (u.del :)), (by with_unfolding_all exact (u.kap :))⟩ (by with_unfolding_all exact (Q :)) (by with_unfolding_all exact (Φ :)) (by with_unfolding_all exact (h :)) (by with_unfolding_all exact (P :)) a :)) := by
  delta GlobalTheory.ExportSeries.Base.xiCoef GlobalTheory.ExportSeries.Base.xi
  rewrite [p2m_vecFam L Z Q Φ]
  with_unfolding_all apply rfl
end
@[defeq] private theorem p2m_mtLat {S U : Formalism.BasicNotions.TH.HSp (Dof x)} (Z : GlobalTheory.ExportSeries.Base S U) {K' : Type} [Field K'] [NumberField K'] (σ : K' →+* ℂ) (emb) (O : Subring ℂ) (t : GlobalTheory.ExportSeries.Twist (DL x L) Circle) :
    GlobalTheory.ExportSeries.Base.mtLat Z σ emb O (twB L t) = (by with_unfolding_all exact (GlobalTheory.ExportSeries.Base.mtLat (baseL L Z) σ (by with_unfolding_all exact (emb :)) O t :)) := by
  with_unfolding_all apply rfl
open GlobalTheory.SeriesTie in
@[defeq] private theorem p2m_tw (ρ : Setup (Dof x).ntw) (i : (DL x L).ntw.Tw) (b : Bool) (k : ℕ) (Q) (ψ) :
    ρ.tw i b k Q ψ = twB L ((setupL L ρ).tw i b k (by with_unfolding_all exact (Q :)) (by with_unfolding_all exact (ψ :))) := by
  with_unfolding_all apply rfl
open GlobalTheory.SeriesTie in
theorem gens_eq (ρ : Setup (Dof x).ntw) :
    (setupL L ρ).gens = fun i j b k Q ψ h P => (by exact ρ.gens i j b k Q ψ h P) := by
  funext i j b k Q ψ h P
  with_unfolding_all apply p2m_genSet L (ρ.B i j b)
open GlobalTheory.SeriesTie in
theorem sum_eq (ρ : Setup (Dof x).ntw) :
    (setupL L ρ).sum = fun i j b k Q ψ => (by exact ρ.sum i j b k Q ψ) := by
  funext i j b k Q ψ
  with_unfolding_all apply p2m_classSum L (ρ.B i j b)
open GlobalTheory.SeriesTie in
theorem xi_eq (ρ : Setup (Dof x).ntw) (i : (DL x L).ntw.Tw) (j : Fin (DL x L).R.m) (b : Bool) :
    (setupL L ρ).xi i j b (DL x L).nexp =
      fun Q M h P a => (by with_unfolding_all exact (ρ.xi i j b (Dof x).nexp Q M h P a : _)) := by
  funext Q M h P a
  with_unfolding_all apply p2m_xiCoef L (ρ.B i j b)
open GlobalTheory.SeriesTie in
theorem isHeckeDatum_eq (ρ : Setup (Dof x).ntw) :
    (setupL L ρ).IsHeckeDatum =
      fun i j b k P α R z => (by exact ρ.IsHeckeDatum i j b k P α R z) := by
  funext i j b k P α R z
  refine propext ⟨fun d => ?_, fun d => ?_⟩
  · exact (by with_unfolding_all exact ((⟨(d.elt), (d.reps), (d.det)⟩ : ρ.IsHeckeDatum ((i)) ((j)) b k ((P)) ((α)) ((R)) ((z))) : _))
  · exact ⟨(by with_unfolding_all exact (d.elt :)), (by with_unfolding_all exact (d.reps :)), (by with_unfolding_all exact (d.det :))⟩
section Cell
open GlobalTheory.SeriesTie
variable {ρ : Setup (Dof x).ntw} {i : (DL x L).ntw.Tw} {j : Fin (DL x L).R.m} {c : Bool}
def rdL (rd : Rd ρ (Dof x).nexp ((i)) ((j)) c) : Rd (setupL L ρ) (DL x L).nexp i j c := (rd)
theorem rat_iff (hρ : ρ.Good) (rd : Rd ρ (Dof x).nexp ((i)) ((j)) c) :
    SeriesTie.Rat (setupL_good L hρ) (@rdL K B f T w P x L ρ i j c rd) ↔ SeriesTie.Rat hρ rd := by
  conv_lhs => delta SeriesTie.Rat RatBase RatTwist RatUniv
  rewrite [isDatum_eq L ρ, theta_eq L ρ, gens_eq L ρ, xi_eq L ρ i j c]
  (exact ((Iff.refl (SeriesTie.Rat hρ rd)) :))
theorem heckeTie_imp {rd : Rd ρ (Dof x).nexp ((i)) ((j)) c} (h : HeckeTie rd) :
    HeckeTie (@rdL K B f T w P x L ρ i j c rd) := by
  delta HeckeTie HeckeAt
  rewrite [isHeckeDatum_eq L ρ]
  exact (by with_unfolding_all exact (h :))
def cellL {hρ : ρ.Good} {rd : Rd ρ (Dof x).nexp ((i)) ((j)) c} (t : CellTie hρ (Dof x).nexp rd) :
    CellTie (setupL_good L hρ) (DL x L).nexp (i := i) (j := j) (b := c) (@rdL K B f T w P x L ρ i j c rd) where
  supp := (by with_unfolding_all exact (t.supp :))
  cls := (by with_unfolding_all exact (t.cls :))
  coef := (by with_unfolding_all exact (t.coef :))
  rdV := (by with_unfolding_all exact (t.rdV :))
  U_eq := (by with_unfolding_all (have h0 := t.U_eq; apply h0))
  psiU_eq := (by with_unfolding_all (have h0 := t.psiU_eq; apply h0))
  dat := by rewrite [isDatum_eq L ρ]; with_unfolding_all (have h0 := t.dat; apply h0)
  dat_onto := by rewrite [isDatum_eq L ρ, theta_eq L ρ]; with_unfolding_all (have h0 := t.dat_onto; apply h0)
  lev_iff := (by with_unfolding_all (have h0 := t.lev_iff; apply h0))
  th_eq := by rewrite [theta_eq L ρ]; with_unfolding_all (have h0 := t.th_eq; apply h0)
  thPsi_iff := by rewrite [gens_eq L ρ]; with_unfolding_all (have h0 := t.thPsi_iff; apply h0)
  thU_eq := by rewrite [xi_eq L ρ i j c]; (have h0 := t.thU_eq; apply h0)
  thU_off := by rewrite [xi_eq L ρ i j c]; (have h0 := t.thU_off; apply h0)
  rdV_inj := (by with_unfolding_all (have h0 := t.rdV_inj; apply h0))
  mtLat_iff := by
    have h := t.mtLat_iff
    dsimp only [SeriesTie.Setup.mt, p2m_tw L ρ, p2m_mtLat L] at h
    with_unfolding_all apply h
  thP_eq := by rewrite [sum_eq L ρ]; with_unfolding_all (have h0 := t.thP_eq; apply h0)
theorem isNormL (ρ : Setup (Dof x).ntw) (i : (DL x L).ntw.Tw) (j : Fin (DL x L).R.m) (c : Bool) (ν : ℂ) :
    IsNorm (datL x L).R (datL x L).geo.v₀ ((setupL L ρ).B i j c) ν ↔
      IsNorm x.m.z.R x.m.z.geo.v₀ (ρ.B ((i)) ((j)) c) ν := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h0, e, ⟨g, c0R, c0L, hF, u, hu, hh⟩, hn⟩ := h
    exact ⟨h0, e, ⟨(by with_unfolding_all (have h0 := g; apply h0)), (by with_unfolding_all (have h0 := c0R; apply h0)), (by with_unfolding_all (have h0 := c0L; apply h0)),
      ((by (have h0 := (famTie_imp (a := (oL x L).Z) x.o.Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF); apply h0))), (by with_unfolding_all (have h0 := u; apply h0)), (by with_unfolding_all (have h0 := hu; apply h0)), (by with_unfolding_all (have h0 := hh; apply h0))⟩, (by with_unfolding_all (have h0 := hn; apply h0))⟩
  · obtain ⟨h0, e, ⟨g, c0R, c0L, hF, u, hu, hh⟩, hn⟩ := h
    exact ⟨h0, e, ⟨(by with_unfolding_all (have h0 := g; apply h0)), (by with_unfolding_all (have h0 := c0R; apply h0)), (by with_unfolding_all (have h0 := c0L; apply h0)),
      ((by (have h0 := (famTie_imp (a := x.o.Z) (oL x L).Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hF); apply h0))), (by with_unfolding_all (have h0 := u; apply h0)), (by with_unfolding_all (have h0 := hu; apply h0)), (by with_unfolding_all (have h0 := hh; apply h0))⟩, (by with_unfolding_all (have h0 := hn; apply h0))⟩
end Cell
section Comparison₂
open GlobalTheory.SeriesTie
variable (l : LC hL x)
theorem ratL_iff {ρ : Setup (Dof x).ntw} (h : ρ.Good) (i : (DL x L).ntw.Tw) (j : Fin (DL x L).R.m) (c : Bool) (ν : ℂ) :
    SeriesTie.Rat (setupL_good L h) (realRd (ysL L l) (datL x L).geo.v₀ (setupL_good L h) i j c ν) ↔
      SeriesTie.Rat h (realRd l.b.YS x.m.z.geo.v₀ h ((i)) ((j)) c ν) :=
  (by with_unfolding_all (have h0 := (@rat_iff K B f T w P x L ρ i j c h (((realRd l.b.YS x.m.z.geo.v₀ h (((by (exact (i :))))) (((by (exact (j :))))) c ν)))); apply h0))
theorem scalarL {ρ : Setup (Dof x).ntw} {h : ρ.Good} {i : (DL x L).ntw.Tw} {j : Fin (DL x L).R.m} {c : Bool} {ν : ℂ}
    (s : IsScalar l.b.YS x.m.z.geo.v₀ h ((i)) ((j)) c ν) :
    IsScalar (ysL L l) (datL x L).geo.v₀ (setupL_good L h) i j c ν :=
  ⟨s.ne, fun ⟨ν', h'⟩ => (isNormL L ρ i j c ν).2 (s.norm ⟨ν', (isNormL L ρ i j c ν').1 h'⟩),
    fun ⟨ν', h₁, h₂⟩ => (ratL_iff L l h i j c ν).2 (s.rat ⟨ν', (isNormL L ρ i j c ν').1 h₁, (ratL_iff L l h i j c ν').1 h₂⟩)⟩
def exL : ExportTie (ysL L l) (datL x L).geo.v₀ where
  ρ := setupL L l.b.ser.ex.ρ
  good := setupL_good L l.b.ser.ex.good
  pin := pinL L l
  vec := (by with_unfolding_all (have h0 := l.b.ser.ex.vec; apply h0))
  ν := (by with_unfolding_all exact (l.b.ser.ex.ν :))
  scalar := fun i j c => scalarL L l (h := l.b.ser.ex.good) ((by with_unfolding_all (have h0 := (l.b.ser.ex.scalar ((i)) ((j)) c); apply h0)))
  tie := fun i j c => (by with_unfolding_all exact ((@cellL K B f T w P x L l.b.ser.ex.ρ i j c l.b.ser.ex.good
    (((l.b.ser.ex.rd (((by (exact (i :))))) (((by (exact (j :))))) c))) (((l.b.ser.ex.tie (((by (exact (i :))))) (((by (exact (j :))))) c)))) : _))
  hecke := fun i j c => (by with_unfolding_all (have h0 := (@heckeTie_imp K B f T w P x L l.b.ser.ex.ρ i j c
    (((l.b.ser.ex.rd (((by (exact (i :))))) (((by (exact (j :))))) c))) (((l.b.ser.ex.hecke (((by (exact (i :))))) (((by (exact (j :))))) c)))); apply h0))
  univ := univL L l
def lamL (Z : GlobalTheory.LamTie.LamDat (Dof x)) : GlobalTheory.LamTie.LamDat (DL x L) :=
  ⟨(by with_unfolding_all exact ((chFr (a := x.o.Z) (oL x L).Z ((Z.C))) : _)), (by with_unfolding_all exact (Z.q0 :)), (by with_unfolding_all exact (Z.w0 :)), (by with_unfolding_all exact (Z.c :)), (by with_unfolding_all exact (Z.chi :))⟩
theorem lamL_ok {Z : GlobalTheory.LamTie.LamDat (Dof x)} (h : Z.Ok) : (lamL L Z).Ok := ⟨(by with_unfolding_all exact (h.places :)), (by with_unfolding_all exact (h.aux :)), (by with_unfolding_all exact (h.big :))⟩
theorem lamL_tie {Z : GlobalTheory.LamTie.LamDat (Dof x)} (h : GlobalTheory.LamTie.IsLamTieFull (Dof x).ntw Z) :
    GlobalTheory.LamTie.IsLamTieFull (DL x L).ntw (lamL L Z) := (by with_unfolding_all (have h0 := h; apply h0))
theorem lamL_C {Z : GlobalTheory.LamTie.LamDat (Dof x)} (h : Z.C = cfOf x) : (lamL L Z).C = cfD x L :=
  (by with_unfolding_all (have h0 := (congrArg (fun c : CharFrame (Dof x) => chFr (a := x.o.Z) (oL x L).Z ((c))) h); apply h0))
def serL (X : Formalism.L2.NExpTied (withLoc L)) (h : ExpRel L l.b.Bs.exp X) :
    SerAt (ysL L l) (datL x L).geo.v₀ (expD L X) (pvL L l) (cfD x L) (pqD L l) where
  ex := exL L l
  bad := (by with_unfolding_all exact (l.b.ser.bad :))
  ch := (by with_unfolding_all exact (l.b.ser.ch :))
  join := fun i j b k Q ψ hA ht => (by with_unfolding_all (have h0 := (h.reads (((by (exact (i :))))) (j.1 + 1) b k (((by (exact (Q :))))) (((by (exact (ψ :))))) (Nat.le_add_left _ _) (((by (exact (j.2 :))))) (((by (exact (hA :)))))
    (l.b.ser.ex.ρ.ek (((by (exact (i :))))) b k)
    (Formalism.IndefR.Links.PolF (Dof x) (Formalism.IndefR.Links.Wc (Dof x) (((by (exact (j :)))))).rank (Formalism.IndefR.Links.Vc (Dof x) (((by (exact (j :)))))).rank)
    (fun f g => (l.b.ser.ex.tie (((by (exact (i :))))) (((by (exact (j :))))) b).rdV k (((by (exact (Q :))))) (((by (exact (ψ :))))) (((by (exact (f :)))))
      ((Formalism.L2.Theta.finHom _).rangeRestrict ((l.mt.ad.PV (((by (exact (j :)))))).ψ (((by (exact (g :))))))))
    (((by (exact ((l.b.ser.join (((by (exact (i :))))) (((by (exact (j :))))) b k (((by (exact (Q :))))) (((by (exact (ψ :))))) (((by (exact (hA :))))) (((by (exact (ht :)))))) :)))))); apply h0))
  sup := (by with_unfolding_all (have h0 := l.b.ser.sup; apply h0))
  off := (by with_unfolding_all (have h0 := l.b.ser.off; apply h0))
  lam := lamL L l.b.ser.lam
  lam_ok := lamL_ok L l.b.ser.lam_ok
  lam_teich := (by with_unfolding_all (have h0 := l.b.ser.lam_teich; apply h0))
  lam_C := lamL_C L l.b.ser.lam_C
  lam_q := (by with_unfolding_all (have h0 := l.b.ser.lam_q; apply h0))
  lam_tie := lamL_tie L l.b.ser.lam_tie
end Comparison₂
end GlobalTheory.HeightCounting.Fin3
end
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Fin3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] GlobalTheory.HeightCounting.Fin3.p2m_placeMap GlobalTheory.HeightCounting.Fin3.p2m_vecAt GlobalTheory.HeightCounting.Fin3.p2m_vecFlat GlobalTheory.HeightCounting.Fin3.p2m_classSum GlobalTheory.HeightCounting.Fin3.p2m_genSet GlobalTheory.HeightCounting.Fin3.p2m_vecFam GlobalTheory.HeightCounting.Fin3.p2m_xiCoef GlobalTheory.HeightCounting.Fin3.p2m_mtLat GlobalTheory.HeightCounting.Fin3.p2m_tw GlobalTheory.HeightCounting.Fin3.gens_eq GlobalTheory.HeightCounting.Fin3.sum_eq GlobalTheory.HeightCounting.Fin3.xi_eq GlobalTheory.HeightCounting.Fin3.isHeckeDatum_eq GlobalTheory.HeightCounting.Fin3.rat_iff GlobalTheory.HeightCounting.Fin3.heckeTie_imp GlobalTheory.HeightCounting.Fin3.isNormL GlobalTheory.HeightCounting.Fin3.ratL_iff GlobalTheory.HeightCounting.Fin3.scalarL GlobalTheory.HeightCounting.Fin3.lamL_ok GlobalTheory.HeightCounting.Fin3.lamL_tie GlobalTheory.HeightCounting.Fin3.lamL_C


