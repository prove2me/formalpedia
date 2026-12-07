-- Prove2me | solution 1 for GlobalTheory.UnipComm.char_trivial_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:28:10.179195+00:00
-- url     : https://prove2.me/submissions/fc32b89e-2701-4d73-8654-7023625ca869

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
import Definitions.hex_4c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviTorusHyperbolicPairStatement
import Definitions.hex_76.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizer
import Theorems.hex_b7.hex_d4.Thm_GlobalTheory_UnipComm_tv_mulVec
import Theorems.hex_34.hex_af.Thm_GlobalTheory_UnipComm_tv_mul
import Theorems.hex_f3.hex_0d.Thm_GlobalTheory_UnipComm_tv_unitary
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_UnipComm_nondeg
import Theorems.hex_b4.hex_8c.Thm_P2M_GlobalTheory_UnipComm_sesq_sub_left__ea6af09c4155
import Theorems.hex_33.hex_3a.Thm_GlobalTheory_UnipComm_det_ne_of_skew
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_UnipComm_char_comm
import Theorems.hex_48.hex_a1.Thm_GlobalTheory_UnipComm_sesq_UA
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_bf.hex_23.Thm_GlobalTheory_LeviTorusExists_cA_cA
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_LeviTorusExists_cA_inclR
import Theorems.hex_e0.hex_34.Thm_GlobalTheory_LeviTorusExists_sesq_add_left
import Theorems.hex_c5.hex_9f.Thm_GlobalTheory_LeviTorusExists_sesq_add_right
import Theorems.hex_31.hex_1d.Thm_GlobalTheory_LeviTorusExists_sesq_incV
import Theorems.hex_39.hex_32.Thm_GlobalTheory_LeviTorusExists_sesq_skew
import Theorems.hex_39.hex_80.Thm_GlobalTheory_LeviTorusExists_sesq_smul_left
import Theorems.hex_9b.hex_12.Thm_GlobalTheory_LeviTorusExists_sesq_smul_right
import Theorems.hex_3f.hex_c4.Thm_GlobalTheory_LeviTorusExists_torusMat_mul
import Theorems.hex_c8.hex_ea.Thm_GlobalTheory_LeviTorusExists_torusMat_mulVec
import Theorems.hex_d7.hex_e9.Thm_GlobalTheory_LeviTorusExists_torusMat_unitary
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_1b.hex_b9.Thm_GlobalTheory_T_levi_torus_hyperbolic_pair
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ec.hex_36.Thm_GlobalTheory_UnipEv_unip_le_stabP
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_e9.hex_b8.Thm_GlobalTheory_UnitaryTransvection_tv_mulVec
import Theorems.hex_5b.hex_83.Thm_GlobalTheory_UnitaryTransvection_tv_unitary
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipComm
open Matrix GlobalTheory.LeviTorusExists
open Matrix GlobalTheory.LeviTorusExists
namespace GlobalTheory.UnipComm
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d : ℕ) (W : Spc F E d)
    (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' r₁ s₁ : ℕ), B.IsGood σ → W.IsSkew σ B r' s' → W₁.IsSkew σ B r₁ s₁ →
      H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ c : UA σ W.J → ℂ,
        (∀ g ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', ∀ h ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H', c (g * h) = c g * c h) → c 1 = 1 →
        ∀ u ∈ unip σ W H', c u = 1 := by
  intro F E _ _ _ _ _ σ B d W d₁ W₁ H' i₀ i₁ r' s' r₁ s₁ hB hW hW₁ hH c hc hc1
  classical
  have hcm : IsCMExt F E σ := hB.cm
  set cc : AE F E →+* AE F E := (cA σ).toRingHom with hcc_def
  have hcc : ∀ z, cc (cc z) = z := fun z => cA_cA hcm z
  have hj : ∀ i k, cc (incM F W.J k i) = -incM F W.J i k := by
    intro i k
    simp [cc, incM, cA_inclR, hW.skew i k]
  have hxx : sesq cc (incM F W.J) (incV F H'.x) (incV F H'.x) = 0 := by rw [sesq_incV, hH.xx, map_zero]
  have hyy : sesq cc (incM F W.J) (incV F H'.y) (incV F H'.y) = 0 := by rw [sesq_incV, hH.yy, map_zero]
  have hxy : sesq cc (incM F W.J) (incV F H'.x) (incV F H'.y) = 1 := by rw [sesq_incV, hH.xy, map_one]
  have hyx : sesq cc (incM F W.J) (incV F H'.y) (incV F H'.x) = -1 := by rw [sesq_skew hcc hj, hxy, map_one]
  have hT : ∀ (z : Fin d₁ → AE F E) (u : Fin d → AE F E), (incM F H'.ι *ᵥ z) ⬝ᵥ u = z ⬝ᵥ ((incM F H'.ι)ᵀ *ᵥ u) := by
    intro z u
    rw [mulVec_transpose, dotProduct_comm z, dotProduct_comm (incM F H'.ι *ᵥ z), dotProduct_mulVec]
  have hcol : ∀ k, incM F H'.ι *ᵥ Pi.single k 1 = incV F (H'.ι *ᵥ Pi.single k 1) := by
    intro k; ext i; simp [mulVec_single_one, incV, incM]
  have horth : ∀ z, sesq cc (incM F W.J) (incM F H'.ι *ᵥ z) (incV F H'.x) = 0 ∧
      sesq cc (incM F W.J) (incM F H'.ι *ᵥ z) (incV F H'.y) = 0 := by
    intro z
    have key : ∀ w : Fin d → E, (∀ u, form σ W.J (H'.ι *ᵥ u) w = 0) →
        sesq cc (incM F W.J) (incM F H'.ι *ᵥ z) (incV F w) = 0 := by
      intro w hw
      rw [sesq, hT]
      have : (incM F H'.ι)ᵀ *ᵥ (incM F W.J *ᵥ fun i => cc (incV F w i)) = 0 := by
        ext k
        have h2 : sesq cc (incM F W.J) (incM F H'.ι *ᵥ Pi.single k 1) (incV F w) = 0 := by
          rw [hcol, sesq_incV, hw, map_zero]
        rw [sesq, hT] at h2
        simpa using h2
      rw [this, dotProduct_zero]
    exact ⟨key _ fun u => (hH.orth u).1, key _ fun u => (hH.orth u).2⟩
  have hxι : ∀ z, sesq cc (incM F W.J) (incV F H'.x) (incM F H'.ι *ᵥ z) = 0 := by
    intro z; rw [sesq_skew hcc hj, (horth z).1, map_zero, neg_zero]
  have hgram : (incM F H'.ι)ᵀ * incM F W.J * (incM F H'.ι).map cc = incM F W₁.J := by
    rw [← hH.gram]
    simp only [incM, Matrix.map_mul, Matrix.transpose_map, Matrix.map_map]
    congr 2
  have hdet : IsUnit (incM F W₁.J).det := by
    have h0 : W₁.J.det ≠ 0 := GlobalTheory.UnipComm.det_ne_of_skew B W₁.J hW₁.sig
    have e := RingHom.map_det (inclR (F := F) (AF F)) W₁.J
    rw [RingHom.mapMatrix_apply] at e
    show IsUnit (W₁.J.map (inclR (AF F))).det
    rw [← e]
    exact (Ne.isUnit h0).map _

  set h2 : AE F E := inclR (AF F) ((2 : E)⁻¹) with hh2
  have h2two : (2 : AE F E) * h2 = 1 := by
    rw [hh2, ← map_ofNat (inclR (F := F) (AF F)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hc2 : cc 2 = 2 := map_ofNat cc 2
  have hch2 : cc h2 = h2 := by
    rw [hh2, hcc_def]; show cA σ (inclR (AF F) ((2 : E)⁻¹)) = _; rw [cA_inclR, map_inv₀, map_ofNat]
  set m := torusMat cc (incM F W.J) (incV F H'.x) (incV F H'.y) 2 h2 with hm
  set m' := torusMat cc (incM F W.J) (incV F H'.x) (incV F H'.y) h2 2 with hm'
  have hmm' : m * m' = 1 := torusMat_mul hcc hj hxx hyy hxy h2two (by rw [mul_comm, h2two])
  have hm'm : m' * m = 1 := torusMat_mul hcc hj hxx hyy hxy (by rw [mul_comm, h2two]) h2two
  have hmU : mᵀ * incM F W.J * m.map cc = incM F W.J :=
    torusMat_unitary hcc hj hxx hyy hxy (by rw [hch2, h2two]) (by rw [hc2, h2two])
  let mg : UA σ W.J := ⟨⟨m, m', hmm', hm'm⟩, hmU⟩
  have hmat : mat mg = m := rfl
  have hmat' : mat mg⁻¹ = m' := rfl
  have hmx : m *ᵥ incV F H'.x = (2 : AE F E) • incV F H'.x := by
    rw [hm, torusMat_mulVec, hxy, hxx]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmι : ∀ z, m *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z := by
    intro z; rw [hm, torusMat_mulVec, (horth z).1, (horth z).2]; simp
  have hm'x : m' *ᵥ incV F H'.x = h2 • incV F H'.x := by
    rw [hm', torusMat_mulVec, hxy, hxx]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm'ι : ∀ z, m' *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z := by
    intro z; rw [hm', torusMat_mulVec, (horth z).1, (horth z).2]; simp
  have hm's : ∀ v, sesq cc (incM F W.J) (m' *ᵥ v) (incV F H'.x) = 2 * sesq cc (incM F W.J) v (incV F H'.x) := by
    intro v; rw [hm', torusMat_mulVec, sesq_add_left, sesq_add_left, sesq_smul_left, sesq_smul_left, hxx, hyx]; ring
  have hmm'v : ∀ v, m *ᵥ (m' *ᵥ v) = v := fun v => by rw [mulVec_mulVec, hmm', one_mulVec]
  let u2 : (AE F E)ˣ := ⟨2, h2, h2two, by rw [mul_comm]; exact h2two⟩
  have hmS : mg ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H' := by
    refine ⟨⟨u2, ?_⟩, fun z => ⟨0, ?_⟩⟩
    · rw [hmat, hmx]
    · rw [hmat, hmι, zero_smul, add_zero]
  have hU : ∀ (g : UA σ W.J) (u v : Fin d → AE F E),
      sesq cc (incM F W.J) (mat g *ᵥ u) (mat g *ᵥ v) = sesq cc (incM F W.J) u v := fun g u v => sesq_UA W.J g u v
  have hyι : ∀ z, sesq cc (incM F W.J) (incV F H'.y) (incM F H'.ι *ᵥ z) = 0 := by
    intro z; rw [sesq_skew hcc hj, (horth z).2, map_zero, neg_zero]
  have hdec := GlobalTheory.T.levi_torus_hyperbolic_pair _ cc d d₁ (incM F W.J) (incM F W₁.J) (incV F H'.x) (incV F H'.y) (incM F H'.ι) hcc hj hH.rank
    hxx hyy hxy horth hgram hdet

  have hZ : ∀ w : UA σ W.J, mat w *ᵥ incV F H'.x = incV F H'.x → (∀ z, mat w *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z) →
      ∃ β : AE F E, cc β = β ∧ ∀ v, mat w *ᵥ v = v + (-(sesq cc (incM F W.J) v (incV F H'.x) * β)) • incV F H'.x := by
    intro w hwx hwι
    set q := mat w *ᵥ incV F H'.y - incV F H'.y with hq
    have hqx : sesq cc (incM F W.J) q (incV F H'.x) = 0 := by
      have := hU w (incV F H'.y) (incV F H'.x)
      rw [hwx] at this
      rw [hq, sesq_sub_left', this, sub_self]
    have hqι : ∀ z, sesq cc (incM F W.J) q (incM F H'.ι *ᵥ z) = 0 := by
      intro z
      have := hU w (incV F H'.y) (incM F H'.ι *ᵥ z)
      rw [hwι] at this
      rw [hq, sesq_sub_left', this, sub_self]
    obtain ⟨zq, hzq⟩ := hdec q
    rw [hqx, zero_smul, sub_zero] at hzq
    have hz0 : zq = 0 := nondeg hgram hdet zq (fun z' => by
      have := hqι z'
      rw [hzq, sesq_add_left, sesq_smul_left, hxι, mul_zero, zero_add] at this
      exact this)
    rw [hz0, mulVec_zero, add_zero] at hzq
    have hwy : mat w *ᵥ incV F H'.y = incV F H'.y + sesq cc (incM F W.J) q (incV F H'.y) • incV F H'.x := by
      rw [← hzq, hq]; abel
    refine ⟨sesq cc (incM F W.J) q (incV F H'.y), ?_, fun v => ?_⟩
    · have h1 := hU w (incV F H'.y) (incV F H'.y)
      rw [hwy] at h1
      simp only [sesq_add_left, sesq_add_right, sesq_smul_left, sesq_smul_right, hxx, hyy, hxy, hyx] at h1
      linear_combination -h1
    · obtain ⟨z, hz⟩ := hdec v
      generalize sesq cc (incM F W.J) v (incV F H'.y) = a at hz
      generalize hb : sesq cc (incM F W.J) v (incV F H'.x) = b at hz ⊢
      subst hz
      rw [mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, hwx, hwι, hwy]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

  have htvU : ∀ b : AE F E, cc b = b → ∃ g : UA σ W.J, mat g = tv cc (incM F W.J) (incV F H'.x) b ∧
      mat g⁻¹ = tv cc (incM F W.J) (incV F H'.x) (-b) := by
    intro b hb
    have h1 : tv cc (incM F W.J) (incV F H'.x) b * tv cc (incM F W.J) (incV F H'.x) (-b) = 1 := by
      rw [tv_mul hxx, add_neg_cancel]; simp [tv]
    have h2 : tv cc (incM F W.J) (incV F H'.x) (-b) * tv cc (incM F W.J) (incV F H'.x) b = 1 := by
      rw [tv_mul hxx, neg_add_cancel]; simp [tv]
    exact ⟨⟨⟨_, _, h1, h2⟩, tv_unitary hcc hj hxx hb⟩, rfl, rfl⟩
  set h3 : AE F E := inclR (AF F) ((3 : E)⁻¹) with hh3
  have h3three : (3 : AE F E) * h3 = 1 := by
    rw [hh3, ← map_ofNat (inclR (F := F) (AF F)) 3, ← map_mul, mul_inv_cancel₀ three_ne_zero, map_one]
  have hch3 : cc h3 = h3 := by
    rw [hh3, hcc_def]; show cA σ (inclR (AF F) ((3 : E)⁻¹)) = _; rw [cA_inclR, map_inv₀, map_ofNat]

  have hgen : ∀ u : UA σ W.J, (mat u *ᵥ incV F H'.x = incV F H'.x ∧ ∀ z, ∃ a : AE F E,
      mat u *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x) → c u = 1 := by
    intro u hu
    have huS : u ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H' := GlobalTheory.UnipEv.unip_le_stabP W H' (Subgroup.subset_closure hu)
    choose a ha using hu.2
    have hinv : ∀ v, mat u⁻¹ *ᵥ (mat u *ᵥ v) = v := fun v => by
      rw [mulVec_mulVec, GlobalTheory.UnipEv.mat_inv_mul', one_mulVec]
    have hux' : mat u⁻¹ *ᵥ incV F H'.x = incV F H'.x := by
      have := hinv (incV F H'.x); rwa [hu.1] at this
    have huι' : ∀ z, mat u⁻¹ *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z - a z • incV F H'.x := by
      intro z
      have := hinv (incM F H'.ι *ᵥ z)
      rw [ha z, mulVec_add, mulVec_smul, hux'] at this
      exact eq_sub_of_add_eq this
    set wc := u⁻¹ * (mg * u * mg⁻¹ * u⁻¹) with hwc
    have hwcx : mat wc *ᵥ incV F H'.x = incV F H'.x := by
      simp only [hwc, GlobalTheory.UnipEv.mat_mul', ← mulVec_mulVec, hmat, hmat', hux', mulVec_smul, hm'x, hu.1, hmx, smul_smul]
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (incV F H'.x i) * h2two
    have hwcι : ∀ z, mat wc *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z := by
      intro z
      simp only [hwc, GlobalTheory.UnipEv.mat_mul', ← mulVec_mulVec, hmat, hmat', huι', mulVec_sub, mulVec_add, mulVec_smul,
        hm'ι, hm'x, ha, hu.1, hmι, hmx, hux', smul_smul]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(a z * incV F H'.x i)) * h2two
    obtain ⟨β, hβc, hβ⟩ := hZ wc hwcx hwcι
    obtain ⟨w', hw', hw'i⟩ := htvU (h3 * β) (by rw [map_mul, hch3, hβc])
    have hw'S : w' ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H' := by
      refine ⟨⟨1, ?_⟩, fun z => ⟨0, ?_⟩⟩
      · rw [hw', tv_mulVec, hxx]; simp
      · rw [hw', tv_mulVec, (horth z).1]; simp
    have hcomm : mg * w' * mg⁻¹ * w'⁻¹ = wc := by
      apply Subtype.ext; apply Units.ext
      show mat (mg * w' * mg⁻¹ * w'⁻¹) = mat wc
      refine Matrix.ext_of_mulVec_single fun k => ?_
      generalize (Pi.single k 1 : Fin d → AE F E) = v
      rw [hβ v]
      simp only [GlobalTheory.UnipEv.mat_mul', ← mulVec_mulVec, hmat, hmat', hw', hw'i]
      simp only [tv_mulVec, mulVec_add, mulVec_smul, hm'x, hmx, hmm'v, sesq_add_left, sesq_smul_left, hm's, hxx]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (sesq cc (incM F W.J) v (incV F H'.x) * β * h3 * incV F H'.x i) * h2two -
        (sesq cc (incM F W.J) v (incV F H'.x) * β * incV F H'.x i) * h3three
    have hwcS : wc ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H' :=
      mul_mem (inv_mem huS) (mul_mem (mul_mem (mul_mem hmS huS) (inv_mem hmS)) (inv_mem huS))
    have e1 : c wc = 1 := by rw [← hcomm]; exact char_comm c hc hc1 hmS hw'S
    have e2 : c wc = c u⁻¹ := by
      rw [hwc, hc _ (inv_mem huS) _ (mul_mem (mul_mem (mul_mem hmS huS) (inv_mem hmS)) (inv_mem huS)),
        char_comm c hc hc1 hmS huS, mul_one]
    have hinvu : c u * c u⁻¹ = 1 := by rw [← hc u huS u⁻¹ (inv_mem huS), mul_inv_cancel, hc1]
    rw [← e2, e1, mul_one] at hinvu
    exact hinvu
  intro u hu
  have key : ∀ g ∈ unip σ W H', g ∈ GlobalTheory.UnipEv.stabilizer₂ σ W H' ∧ c g = 1 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨GlobalTheory.UnipEv.unip_le_stabP W H' (Subgroup.subset_closure hg), hgen g hg⟩
    | one => exact ⟨one_mem _, hc1⟩
    | mul a b _ _ ha hb => exact ⟨mul_mem ha.1 hb.1, by rw [hc _ ha.1 _ hb.1, ha.2, hb.2, one_mul]⟩
    | inv a _ ha =>
      refine ⟨inv_mem ha.1, ?_⟩
      have := hc a ha.1 a⁻¹ (inv_mem ha.1)
      rw [mul_inv_cancel, hc1, ha.2, one_mul] at this
      exact this.symm
  exact (key u hu).2
end GlobalTheory.UnipComm
