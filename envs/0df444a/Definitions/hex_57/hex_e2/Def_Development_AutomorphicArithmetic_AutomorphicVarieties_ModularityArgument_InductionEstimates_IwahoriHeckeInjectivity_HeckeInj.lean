-- Prove2me | Definitions.hex_57.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_HeckeInj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_IwahoriHeckeInjectivity_HeckeInj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:12:31.021611+00:00
-- url     : https://prove2.me/theorems/57e23443-fcbd-5931-92f8-6a0cb1c910de
-- title:
--   Hecke Inj
-- statement:
--   Definitions and structural lemmas for Hecke Inj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/InductionEstimates/IwahoriHeckeInjectivity/HeckeInj.lean

import Definitions.hex_d7.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_KillExempt
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_d0.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_BaseChangeUnits_QuadraticInductionGL2Alt
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_21.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compA
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_d8.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx7_compA
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_15.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_conj
import Theorems.hex_68.hex_45.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_conj
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f8.hex_c1.Thm_Formalism_L2_JointsS_idem
import Theorems.hex_ff.hex_18.Thm_Formalism_L2_SG_Pf_admitted_TorusPowerExponential_tens
import Theorems.hex_c0.hex_c2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SE
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_1d.hex_a8.Thm_GlobalTheory_BigOn_CoreTies_inj
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6a.hex_05.Thm_GlobalTheory_MemLoc_PdEx_fix
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_Published_DeRhamPotSemistable_pi
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d2.hex_3a.Thm_GlobalTheory_SelFun_Level_level
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_87.hex_82.Thm_PI_TOW_LiftW_inj
import Theorems.hex_69.hex_f6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_SE
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_bf.hex_aa.Thm_UpperTheory_V_Lev_Cmp_left
import Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_70.hex_9a.Thm_UpperTheory_V_Z_Bc_IndWeakQ_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo PositivityTheory.Rg.Tf.Adel PositivityTheory.Rg.Tf.IntegralApplyAeEq
open GlobalTheory.CuspRep UpperTheory.V.Published
open scoped ComplexConjugate Classical
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E
section Defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev FA (K : Type) [Field K] [NumberField K] (n : ℕ) : Type := AdelicGLn.FiniteAdelicGL K n
abbrev fin1 (h : FA K n) : G1 K n := MultiplicityOne.finProj K n h
abbrev arc1 (k : archCompact K n) : G1 K n := archP K n (k : archGroup K n)
structure IsHaarK (κ : Measure (archCompact K n)) : Prop where
  prob : IsProbabilityMeasure κ
  left : ∀ k, MeasurePreserving (k * ·) κ κ
  right : ∀ k, MeasurePreserving (· * k) κ κ
structure IdemA (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ) : Prop where
  haar : IsHaarK κ
  cont : Continuous e
  star : ∀ k, e k⁻¹ = conj (e k)
  idem : ∀ k, ∫ h, e h * e (h⁻¹ * k) ∂κ = e k
def FixA (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ) (φ : G1 K n → ℂ) : Prop :=
  ∀ g, ∫ k, e k * φ (g * arc1 k) ∂κ = φ g
def FixF (U : Subgroup (FA K n)) (φ : G1 K n → ℂ) : Prop := ∀ u ∈ U, ∀ g, φ (g * fin1 u) = φ g
def BiA (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ) (β : TI K n) : Prop :=
  ∀ g : archGroup K n, ∫ k, e k * β ((k : archGroup K n)⁻¹ * g) ∂κ = β g ∧ ∫ k, β (g * (k : archGroup K n)⁻¹) * e k ∂κ = β g
def pOp (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ) (v : LL μ) : LL μ :=
  ∫ k, e k • rightRegularRep (Gam K n) μ (arc1 k) v ∂κ
def RankInf (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (τ : Submodule ℂ (LL μ)) (κ : Measure (archCompact K n))
    (e : archCompact K n → ℂ) : Prop :=
  IdemA κ e ∧ (∃ v ∈ τ, v ≠ 0 ∧ pOp μ κ e v = v) ∧ ∀ g : archGroup K n, ∃ c : ℂ, ∀ v ∈ τ, pOp μ κ e v = v →
    pOp μ κ e (rightRegularRep (Gam K n) μ (archP K n g) v) = c • v
def hop (U : Subgroup (FA K n)) (h : FA K n) (φ : G1 K n → ℂ) (x : G1 K n) : ℂ :=
  ∑ᶠ c ∈ {c : FA K n ⧸ U | ∃ u ∈ U, c = QuotientGroup.mk (u * h)}, φ (x * fin1 c.out)
def Lev (U : ∀ w : Pl K, Subgroup (Gw n w)) : Prop := ∀ w, CO (U w) ∧ U w ≤ GLnLocal.integralGL (w.adicCompletion K) n
def SphOff (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (τ : Submodule ℂ (LL μ)) (S : Set (Pl K)) : Prop :=
  ∀ w ∉ S, τ ⊓ fixL μ w (GLnLocal.integralGL (w.adicCompletion K) n) ≠ ⊥
variable {μ₂ : Measure (G1 K 2)} [μ₂.IsHaarMeasure]
structure ArchLine (τ₁ τ₂ : Submodule ℂ (L2 μ₂)) (κ : Measure (archCompact K (2 + 2))) (e : archCompact K (2 + 2) → ℂ)
    (κ₂ : Measure (archCompact K 2)) (p₁ p₂ : archCompact K 2 → ℂ) (k₀ : archCompact K (2 + 2)) : Prop where
  idem : IdemA κ e
  rank₁ : RankInf μ₂ τ₁ κ₂ p₁
  rank₂ : RankInf μ₂ τ₂ κ₂ p₂
  val : ∀ f, IsSec τ₁ τ₂ f → FixA κ e f → ∀ h : FA K (2 + 2),
    (∀ m₂, FixA κ₂ p₁ fun m₁ => f (lv m₁ m₂ 0 * arc1 k₀ * fin1 h)) ∧ ∀ m₁, FixA κ₂ p₂ fun m₂ => f (lv m₁ m₂ 0 * arc1 k₀ * fin1 h)
  inj : ∀ f, IsSec τ₁ τ₂ f → FixA κ e f → (∀ (h : FA K (2 + 2)) m₁ m₂, f (lv m₁ m₂ 0 * arc1 k₀ * fin1 h) = 0) → f = 0
  ex : ∀ S : Finset (Pl K), SphOff μ₂ τ₁ S → SphOff μ₂ τ₂ S →
    ∃ (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)) (f : G1 K (2 + 2) → ℂ), Lev U ∧ f ≠ 0 ∧ IsSec τ₁ τ₂ f ∧ FixA κ e f ∧ FixF (levOn S U) f
structure IsTy (D : TypeDat K n) (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ) (U : Subgroup (FA K n)) : Prop where
  level : D.Level U
  fix : ∀ f : G1 K n → ℂ, Continuous f → (D.Fix f ↔ FixA κ e f ∧ FixF U f)
  hecke : ∀ (β : TI K n) (φ : TF K n), BiA κ e β → (∀ u ∈ U, ∀ x, φ (u * x) = φ x ∧ φ (x * u) = φ x) → D.Hecke (tens β φ)
variable {μ : Measure (G1 K (2 + 2))} {τ₁ τ₂ : Submodule ℂ (L2 μ₂)} {D : TypeDat K (2 + 2)} {d : ℕ}
def HeckeAt (A : Line μ τ₁ τ₂ D d) (U : Subgroup (FA K (2 + 2))) (h : FA K (2 + 2)) (M : Eu d →ₗ[ℂ] Eu d) : Prop :=
  ∀ v, flat 0 (A.sec (M v)) = hop U h (flat 0 (A.sec v))
end Defs
def SplitBad (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Algebra F E]
    (π : CuspSub E 2) : Prop :=
  ∀ v : Pl F, ¬ GM.Split E v → GM.Unr E v ∧ ∀ w : Pl E, w.under (𝓞 F) = v → ∃ B, (CG.mk π).HasSat w B
def IndCs : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M],
    Module.finrank K M = 2 → ∀ π : CuspSub M 2, Z.Bc.MixWtC K π → SplitBad K π →
    ∃ P : CuspSub K (2 * 2), Z.Bc.IndSys (CG.mk π).HasSat (CG.mk P).HasSat ∧ ∀ (τ τ' : M →+* ℂ) (m m' : Multiset ℂ), τ ≠ τ' →
      τ.comp (algebraMap K M) = τ'.comp (algebraMap K M) → π.HasInfChar τ m → π.HasInfChar τ' m' →
      P.HasInfChar (τ.comp (algebraMap K M)) (m + m')
def ForSwap (p : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (_ : E ≃ₐ[F] E) (_ _ : Submodule ℂ (L2 (BW.mu1 E 2))) (_ : Twist (BW.mu1 E 2)), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), Module.finrank F E = 2 → (∀ τ, τ ∈ Subgroup.zpowers σ) →
    ∀ (τ₁ τ₂ : Submodule ℂ (L2 (BW.mu1 E 2))) (θ₂ : Twist (BW.mu1 E 2)), Pair (BW.mu1 E 2) τ₁ τ₂ → UpperTheory.ConvolutionTheory.K.IsGal σ.toRingEquiv θ₂ →
      τ₁.map (θ₂.U : L2 (BW.mu1 E 2) →ₗ[ℂ] L2 (BW.mu1 E 2)) = τ₂ → τ₂.map (θ₂.U : L2 (BW.mu1 E 2) →ₗ[ℂ] L2 (BW.mu1 E 2)) = τ₁ →
      p F E σ τ₁ τ₂ θ₂
def IsSq {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E ≃ₐ[F] E} (D : InfD σ 1) {n : ℕ}
    (eF : archCompact F n → ℂ) (e : archCompact E n → ℂ) : Prop :=
  ∀ (k : archCompact E n) (kk : Fin 2 → archCompact F n), (∀ i, (kk i : archGroup F n) = compA D n i k) → e k = ∏ i, eF (kk i)
def ArchEx : Prop := ForSwap fun F E _ _ _ _ _ _ _ _ σ τ₁ τ₂ _ => ∀ D : InfD σ 1,
  ∃ (κF : Measure (archCompact F (2 + 2))) (eF : archCompact F (2 + 2) → ℂ) (κ : Measure (archCompact E (2 + 2)))
    (e : archCompact E (2 + 2) → ℂ) (κ₂ : Measure (archCompact E 2)) (p₁ p₂ : archCompact E 2 → ℂ) (k₀ : archCompact E (2 + 2)),
    IdemA κF eF ∧ IsSq D eF e ∧ ArchLine τ₁ τ₂ κ e κ₂ p₁ p₂ k₀
def IrrW : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2))
    [μ₂.IsHaarMeasure] (τ₁ τ₂ : Submodule ℂ (L2 μ₂)), Pair μ₂ τ₁ τ₂ → ∀ κ e κ₂ p₁ p₂ k₀, ArchLine τ₁ τ₂ κ e κ₂ p₁ p₂ k₀ →
    ∀ (S : Finset (Pl K)) (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)), Lev U → ∀ (D : TypeDat K (2 + 2)), IsTy D κ e (levOn S U) →
    ∀ (d : ℕ) (A : Line μ τ₁ τ₂ D d) (P : Submodule ℂ (Eu d)),
      (∀ w ∈ S, ∀ (g : Gw (2 + 2) w) M, HeckeAt A (levOn S U) (AdelicGLn.localEmbedding w g) M → ∀ v ∈ P, M v ∈ P) → P = ⊥ ∨ P = ⊤
def HeckeEx : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2))
    [μ₂.IsHaarMeasure] (τ₁ τ₂ : Submodule ℂ (L2 μ₂)), Pair μ₂ τ₁ τ₂ → ∀ κ e, IdemA κ e →
    ∀ (S : Finset (Pl K)) (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)), Lev U → ∀ (D : TypeDat K (2 + 2)), IsTy D κ e (levOn S U) →
    ∀ (d : ℕ) (A : Line μ τ₁ τ₂ D d), (∀ h, ∃! M, HeckeAt A (levOn S U) h M) ∧
      (∀ w w' : Pl K, w ≠ w' → ∀ g g' M M', HeckeAt A (levOn S U) (AdelicGLn.localEmbedding w g) M →
        HeckeAt A (levOn S U) (AdelicGLn.localEmbedding w' g') M' → Commute M M') ∧
      ∀ (b : TI K (2 + 2)) (φ : TF K (2 + 2)) (β : ℝ → Eu d →L[ℂ] Eu d), (∀ x, φ x = (levOn S U : Set (FA K (2 + 2))).indicator 1 x) →
        ActsBy μ A (tens b φ) β → ∀ h M, HeckeAt A (levOn S U) h M → Commute M (symb β 0 : Eu d →ₗ[ℂ] Eu d)
def HeckeInj : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (μ : Measure (G1 K (2 + 2))) [μ.IsHaarMeasure] (μ₂ : Measure (G1 K 2))
    [μ₂.IsHaarMeasure] (τ₁ τ₂ : Submodule ℂ (L2 μ₂)), Pair μ₂ τ₁ τ₂ → ∀ κ e, IdemA κ e →
    ∀ (S : Finset (Pl K)) (U : ∀ w : Pl K, Subgroup (Gw (2 + 2) w)), Lev U → ∀ (D : TypeDat K (2 + 2)), IsTy D κ e (levOn S U) →
    ∀ (d : ℕ) (A : Line μ τ₁ τ₂ D d), ∀ w ∈ S, U w = GLnLocal.iwahori (w.adicCompletion K) (2 + 2) → ∀ ν : Fin (2 + 2) → ℤ, Antitone ν →
      ∀ M, HeckeAt A (levOn S U) (AdelicGLn.localEmbedding w (Cartan.diagPow (w.adicCompletion K) (2 + 2) ν)) M → Function.Injective M
def TypeOf : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (κ : Measure (archCompact K n)) (e : archCompact K n → ℂ), IdemA κ e →
    ∀ U : Subgroup (FA K n), U ≤ AdelicGLn.integralFiniteGL K n → IsOpen (U : Set (FA K n)) →
    ∃ D : TypeDat K n, IsTy D κ e U ∧ ∀ (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (θ : Twist μ),
      (∀ k : archCompact K n, ∃ k' : archCompact K n, θ.e (arc1 k) = arc1 k' ∧ e k' = e k) →
      (∀ u ∈ U, ∃ u' ∈ U, θ.e (fin1 u) = fin1 u') → (∀ g, θ.e (θ.e g) = g) → Stable D θ
def AmpEx : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F] [IsTotallyComplex E]
    (σ : E ≃ₐ[F] E) (D : InfD σ 1) (n : ℕ), 0 < n → ∀ (κF : Measure (archCompact F n)) (eF : archCompact F n → ℂ)
    (κ : Measure (archCompact E n)) (e : archCompact E n → ℂ), IdemA κF eF → IdemA κ e → IsSq D eF e →
    ∀ (νE : Measure (archGroup E n)) [νE.IsHaarMeasure] (νF : Measure (archGroup F n)) [νF.IsHaarMeasure],
      νE = Measure.map (glueA D n) (Measure.pi fun _ => νF) →
    ∀ φ : G1 E n → ℂ, Continuous φ → φ ≠ 0 → FixA κ e φ →
      ∃ (b a : TI F n) (aE : TI E n) (aF : TI F n), ArchSlot D νE νF b a aE aF ∧ BiA κ e aE ∧
        ∃ g, ∫ y, aE y * φ (g * archP E n y) ∂νE ≠ 0
def TensAmp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (n : ℕ), 0 < n → ∀ (μ : Measure (G1 K n)) [μ.IsHaarMeasure] (𝔞 : Amp μ)
    (φ : TF K n), (∀ x, φ x = (𝔞.U : Set (FA K n)).indicator 1 x) →
    (∃ c : ℝ, 0 < c ∧ (∀ Θ : G1 K n → ℂ, Continuous Θ → FixF 𝔞.U Θ → ∀ x, ∫ g, tens 𝔞.a₀ φ g * Θ (x * g) ∂μ =
      c * ∫ y, 𝔞.a₀ y * Θ (x * archP K n y) ∂𝔞.ν) ∧ Rop μ (tens 𝔞.a₀ φ) = (c : ℂ) • 𝔞.A) ∧
    ∀ c : ℂ, IsLeftSmooth (c • tens 𝔞.a₀ φ : TG K n)
def FinTw : Prop :=
  ∀ (W X : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W] (T : Fin 2 → X → Module.End ℂ W),
    (∀ x y, Commute (T 0 x) (T 1 y)) → (∀ P : Submodule ℂ W, (∀ i x, ∀ w ∈ P, T i x w ∈ P) → P = ⊥ ∨ P = ⊤) →
    ∀ U : W ≃ₗ[ℂ] W, (∀ i x w, U (T (i + 1) x w) = T i x (U w)) → ∀ i x, Function.Injective (T i x) →
      ∃ᶠ j : ℕ in atTop, LinearMap.trace ℂ W ((T i x ^ j) ∘ₗ (U : W →ₗ[ℂ] W)) ≠ 0
def SwapAt : Prop := ForSwap fun F E _ _ _ _ _ _ _ _ σ τ₁ τ₂ _ =>
  (∀ (τ : E →+* ℂ) m, SInf (BW.mu1 E 2) τ₂ τ m ↔ SInf (BW.mu1 E 2) τ₁ (τ.comp σ.toRingEquiv.toRingHom) m) ∧
  ∀ w w' : Pl E, w.under (𝓞 F) = w'.under (𝓞 F) → (w ≠ w' ∨ ¬ GM.Split E (w.under (𝓞 F))) →
    ∀ B, SSat (BW.mu1 E 2) τ₂ w B ↔ SSat (BW.mu1 E 2) τ₁ w' B
def RigidE : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (τ₁ τ₂ : Submodule ℂ (L2 (BW.mu1 E 2))), Pair (BW.mu1 E 2) τ₁ τ₂ →
    ∀ (S : Set (Pl E)), S.Finite → ∀ m₁ m₂ B₁ B₂, At (BW.mu1 E 2) S τ₁ m₁ B₁ → At (BW.mu1 E 2) S τ₂ m₂ B₂ →
    (∀ b : Datum E (2 + 2), b.Pt S (fun τ => m₁ τ + m₂ τ) (fun w => B₁ w + B₂ w) →
      b.r = 2 ∧ (∀ i, b.d i = 2) ∧ ∃ i j, i ≠ j ∧ At (b.μ i) S (b.V i) m₁ B₁ ∧ At (b.μ j) S (b.V j) m₂ B₂) ∧
    ∀ (μ : Measure (G1 E (2 + 2))) [μ.IsHaarMeasure] (V : Submodule ℂ (LL μ)), IsSummand μ V →
      ¬ At μ S V (fun τ => m₁ τ + m₂ τ) fun w => B₁ w + B₂ w
def RigidF : Prop := ForSwap fun F E _ _ _ _ _ _ _ _ _ τ₁ τ₂ _ =>
  ∀ (SE : Set (Pl E)) (SF : Set (Pl F)), SE.Finite → SF.Finite → ∀ m₁ m₂ B₁ B₂, At (BW.mu1 E 2) SE τ₁ m₁ B₁ → At (BW.mu1 E 2) SE τ₂ m₂ B₂ →
    ∀ (b : Datum F (2 + 2)) Λ' t', b.Pt SF Λ' t' → ¬ ∀ w ∉ SE, B₁ w + B₂ w = bcSat t' w
def LocSm : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), Module.finrank F E = 2 → (∀ τ, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (q : Pl F) (w₀ : PlacesOver E q) (S : Finset (Pl F)), q ∉ S → (∀ v ∉ S, GM.Unr E v) → (∀ v ∈ S, GM.Split E v) →
    ∀ U₀ : ∀ w : Pl E, Subgroup (Gw n w), Lev U₀ → ∀ SE : Finset (Pl E), (∀ w, w ∈ SE ↔ w.under (𝓞 F) ∈ S ∨ w.under (𝓞 F) = q) →
    ∃ (L : GM.Loc σ n q w₀) (U : ∀ w : Pl E, Subgroup (Gw n w)), L.S = S ∧ Lev U ∧ (∀ w : Pl E, w.under (𝓞 F) ∈ S → U w ≤ U₀ w) ∧
      (∀ w : Pl E, w.under (𝓞 F) = q → U w = GLnLocal.iwahori (w.adicCompletion E) n) ∧ GM.levE L.UE = levOn SE U ∧
      (∀ v, L.φ v = (L.UE v : Set (GL (Fin n) (CompletionsOver E v))).indicator 1) ∧
      ∀ (μ : Measure (G1 E n)) [μ.IsHaarMeasure] (θ : Twist μ), IsGalTwist σ θ →
        ∀ u ∈ levOn SE U, ∃ u' ∈ levOn SE U, θ.e (fin1 u) = fin1 u'
def GalLoc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), Module.finrank F E = 2 → (∀ τ, τ ∈ Subgroup.zpowers σ) → ∀ n : ℕ, 0 < n →
    ∀ (μ : Measure (G1 E n)) [μ.IsHaarMeasure] (θ : Twist μ), (IsGalTwist σ θ ↔ UpperTheory.ConvolutionTheory.K.IsGal σ.toRingEquiv θ) ∧ (IsGalTwist σ θ →
      (∀ g, θ.e (θ.e g) = g) ∧
      (∀ (D : InfD σ 1) (eF : archCompact F n → ℂ) (e : archCompact E n → ℂ), IsSq D eF e →
        ∀ k : archCompact E n, ∃ k' : archCompact E n, θ.e (arc1 k) = arc1 k' ∧ e k' = e k) ∧
      ∀ v : Pl F, GM.Split E v → ∃ w : Fin 2 ≃ PlacesOver E v, ∀ (i : Fin 2) (g : Gw n v),
        θ.e (fin1 (AdelicGLn.localEmbedding (w i).1 (mapGL n (completionMap v (w i).1) g))) =
          fin1 (AdelicGLn.localEmbedding (w (i + 1)).1 (mapGL n (completionMap v (w (i + 1)).1) g)))
def FamNe : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), Module.finrank F E = 2 → (∀ τ, τ ∈ Subgroup.zpowers σ) →
    ∀ (μ : Measure (G1 E (2 + 2))) [μ.IsHaarMeasure] (θ : Twist μ), IsGalTwist σ θ → ∀ (𝔢 : Side θ 2) (𝔵 : Fam 𝔢) κ e κ₂ p₁ p₂ k₀,
      ArchLine 𝔵.τ₁ 𝔵.τ₂ κ e κ₂ p₁ p₂ k₀ → ∀ (S : Finset (Pl E)) (U : ∀ w : Pl E, Subgroup (Gw (2 + 2) w)), Lev U →
      (∀ w ∈ S, GM.Split E (w.under (𝓞 F)) ∧ ∀ w' : Pl E, w'.under (𝓞 F) = w.under (𝓞 F) → w' ∈ S) →
      𝔢.U = levOn S U → IsTy 𝔵.D κ e (levOn S U) → (∀ u ∈ levOn S U, ∃ u' ∈ levOn S U, θ.e (fin1 u) = fin1 u') →
      ∀ w₀ ∈ S, U w₀ = GLnLocal.iwahori (w₀.adicCompletion E) (2 + 2) → ∀ ν : Fin (2 + 2) → ℤ, Antitone ν → 𝔢.Uq 0 = Uiw μ w₀ ν →
      ∀ φ : TF E (2 + 2), (∀ x, φ x = (levOn S U : Set (FA E (2 + 2))).indicator 1 x) → 𝔢.g = tens 𝔢.a₀ φ → (∃ c : ℂ, c ≠ 0 ∧ 𝔢.a = c • 𝔢.g) → BiA κ e 𝔢.a₀ →
      (∃ v g, ∫ y, 𝔢.a₀ y * flat 0 (𝔵.A.sec v) (g * archP E (2 + 2) y) ∂𝔢.ν ≠ 0) →
      ∀ N : Eu 𝔵.d' ≃ₗᵢ[ℂ] Eu 𝔵.d, (∀ (Y : L2 μ →L[ℂ] L2 μ) s s', Act 𝔵.A.J Y s → Act 𝔵.A'.J Y s' → ∀ w, N (s' 0 w) = s 0 (N w)) →
      ∃ x : ℝ, 0 < x ∧ ∃ᶠ j : ℕ in atTop, 𝔵.tr N x j ≠ 0
def CoreInd : Prop := ForSwap fun F E _ _ _ _ _ _ _ _ _ τ₁ τ₂ _ =>
  ∀ S : Finset (Pl F), (∀ v ∈ S, GM.Split E v) → (∀ v ∉ S, GM.Unr E v) → ∀ m₁ m₂ B₁ B₂,
    At (BW.mu1 E 2) {w | w.under (𝓞 F) ∈ S} τ₁ m₁ B₁ → At (BW.mu1 E 2) {w | w.under (𝓞 F) ∈ S} τ₂ m₂ B₂ →
    ∀ (μF : Measure (G1 F (2 + 2))) [μF.IsHaarMeasure], ∃ (V : Submodule ℂ (LL μF)) (Λ : (F →+* ℂ) → Multiset ℂ) (t : Pl F → Multiset ℂ),
      IsSummand μF V ∧ T.AtAE μF V Λ t ∧ (fun τ => m₁ τ + m₂ τ) = bcInf Λ ∧ ∀ᶠ w in cofinite, B₁ w + B₂ w = bcSat t w
def SignMs : Prop :=
  ∀ (A B : Multiset ℂˣ), A.card = 4 → B.card = 2 → A.map (fun x => -x) = A → A.map (· ^ 2) = B + B →
    ∃ B' : Multiset ℂˣ, B = B'.map (· ^ 2) ∧ A = B' + B'.map fun b => -b
def SysOf : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M] [IsGalois K M],
    Module.finrank K M = 2 → ∀ (π π' : CG M 2) (P : CG K (2 * 2)),
    (∀ w w' : Pl M, w.under (𝓞 K) = w'.under (𝓞 K) → (w ≠ w' ∨ ¬ GM.Split M (w.under (𝓞 K))) → ∀ B, π'.HasSat w B ↔ π.HasSat w' B) →
    WeakBC P.HasSat (R.sumSat (m := fun _ : Fin 2 => 2) ![π, π']) → Z.Bc.IndSys π.HasSat P.HasSat
def IndNorm : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field M] [NumberField M] [IsTotallyComplex M] [Algebra K M] [IsGalois K M],
    Module.finrank K M = 2 → ∀ π : CuspSub M 2, GlobalTheory.DiscSpec.IsNormalised π →
    (∀ σ : M ≃ₐ[K] M, σ ≠ 1 → ¬ (UpperTheory.CBC.Cusp.cx π).ConjIso σ.toRingEquiv) → SplitBad K π →
    ∃ P : CuspSub K (2 * 2), Z.Bc.IndSys (CG.mk π).HasSat (CG.mk P).HasSat ∧ ∀ (τ τ' : M →+* ℂ) (m m' : Multiset ℂ), τ ≠ τ' →
      τ.comp (algebraMap K M) = τ'.comp (algebraMap K M) → π.HasInfChar τ m → π.HasInfChar τ' m' →
      P.HasInfChar (τ.comp (algebraMap K M)) (m + m')
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.E


