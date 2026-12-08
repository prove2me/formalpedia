-- Prove2me | solution 1 for GlobalTheory.T.isotropic_plane_constant_term_moderate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T00:03:01.181942+00:00
-- url     : https://prove2.me/submissions/7f8027fa-eaf5-4c15-b39d-cc05798b2337

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Definitions.hex_1a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximation
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_9c.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermModerate
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_ca.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_NumCmp_k5
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_0d.hex_0a.Thm_GlobalTheory_ArchGlueMat_exists_unitary_glue
import Theorems.hex_a8.hex_ca.Thm_GlobalTheory_ArchInj_eq_zero_of_at_of_piInf
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
import Theorems.hex_ef.hex_57.Thm_GlobalTheory_AutFunCounterexample_ext_unitary
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_63.hex_b8.Thm_GlobalTheory_BesselChar_Unip_inv
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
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
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_43.hex_71.Thm_GlobalTheory_FockCompare_kfin_iff
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_64.hex_73.Thm_GlobalTheory_InfTypeLocal_exists_ext
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_LeviUnitary_ext_mul
import Theorems.hex_18.hex_d5.Thm_GlobalTheory_LeviUnitary_ext_unitary
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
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
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_34.hex_15.Thm_GlobalTheory_RealPlaceConj_piInf_cA_eq_star
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec
import Theorems.hex_07.hex_c3.Thm_GlobalTheory_ThK_PlaneEv_AdaptedJ_piInf_inclR
import Theorems.hex_4e.hex_b4.Thm_GlobalTheory_ThK_PlaneEv_ei_apply
import Theorems.hex_57.hex_21.Thm_GlobalTheory_ThK_PlaneEv_evA_apply
import Theorems.hex_4d.hex_e9.Thm_GlobalTheory_ThK_PlaneEv_ev_apply
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_86.hex_6e.Thm_GlobalTheory_UAut_kfin_iff
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_kInf_one_mul_commute_finPt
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
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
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
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] GlobalTheory.ThK.PlaneEv.ei_apply
attribute [local simp] GlobalTheory.ThK.PlaneEv.evA_apply
attribute [local simp] GlobalTheory.ThK.PlaneEv.ev_apply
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


section
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
namespace GlobalTheory.ThK.DescB.GenKFin
section Local
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
private theorem exists_ext (c : R →+* R) (hc : ∀ z, c (c z) = z) {J θ : Matrix (Fin n) (Fin n) R}
    {J₁ θ₁ k k' : Matrix (Fin m) (Fin m) R} {ι : Matrix (Fin n) (Fin m) R} (sk : J.map c = -Jᵀ)
    (gram : ιᵀ * J * ι.map c = J₁) (hdet : IsUnit J₁.det) (t1 : θ * θ = 1) (t2 : θᵀ * J * θ.map c = J)
    (s1 : θ₁ * θ₁ = 1) (s2 : θ₁ᵀ * J₁ * θ₁.map c = J₁) (tie : θ * ι = ι * θ₁) (hk : k * k' = 1)
    (hku : kᵀ * J₁ * k.map c = J₁) (hkc : Commute k θ₁) :
    ∃ κ κ' : Matrix (Fin n) (Fin n) R, κ * κ' = 1 ∧ κᵀ * J * κ.map c = J ∧ Commute κ θ ∧ κ * ι = ι * k ∧
      ∀ z : Fin n → R, (ιᵀ * J) *ᵥ (fun i => c (z i)) = 0 → κ *ᵥ z = z := by
  have mm : ∀ {k l : ℕ} (A : Matrix (Fin k) (Fin l) R), (A.map c).map c = A := fun A => by
    ext i j; exact hc _
  have sk₁ : J₁.map c = -J₁ᵀ := by
    rw [← gram, Matrix.map_mul, Matrix.map_mul, mm, sk, transpose_mul, transpose_mul, transpose_transpose]
    simp [Matrix.mul_assoc, Matrix.transpose_map]
  set P : Matrix (Fin m) (Fin n) R := J₁⁻¹ * (ιᵀ * J) with hP
  have h2 : ιᵀ * J = J₁ * P := by rw [hP, Matrix.mul_nonsing_inv_cancel_left _ _ hdet]
  have q1 : P.map c * ι = 1 := by
    have : P * ι.map c = 1 := by rw [hP, Matrix.mul_assoc, gram, Matrix.nonsing_inv_mul _ hdet]
    rw [← mm ι, ← Matrix.map_mul, this]
    exact Matrix.map_one _ (map_zero c) (map_one c)
  have q2 : J * ι.map c = (P.map c)ᵀ * J₁ := by
    have := congrArg (fun A => (Matrix.map A c)ᵀ) h2
    simp only [Matrix.map_mul, sk, sk₁, transpose_mul, transpose_neg, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, neg_inj] at this
    exact this
  have q3 : ιᵀ * J = J₁ * (P.map c).map c := by rw [mm, h2]
  have inv : ∀ {l : ℕ} {A T : Matrix (Fin l) (Fin l) R}, T * T = 1 → Tᵀ * A * T.map c = A → A * T.map c = Tᵀ * A := by
    intro l A T h1 h2
    have h3 : T.map c * T.map c = 1 := by
      rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero c) (map_one c)]
    calc A * T.map c = Tᵀ * A * T.map c * T.map c := by rw [h2]
      _ = Tᵀ * A := by rw [Matrix.mul_assoc, h3, Matrix.mul_one]
  have hPθ : P * θ.map c = θ₁.map c * P := by
    have e : J₁ * (P * θ.map c) = J₁ * (θ₁.map c * P) := by
      rw [← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, inv t1 t2, ← Matrix.mul_assoc, ← transpose_mul, tie, transpose_mul,
        Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← inv s1 s2, Matrix.mul_assoc]
    have := congrArg (fun A => J₁⁻¹ * A) e
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ hdet] using this
  have hπθ : P.map c * θ = θ₁ * P.map c := by
    have := congrArg (fun A => Matrix.map A c) hPθ
    simpa only [Matrix.map_mul, mm] using this
  refine ⟨1 + ι * (k - 1) * P.map c, 1 + ι * (k' - 1) * P.map c, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [GlobalTheory.LeviUnitary.ext_mul q1, hk]; simp
  · exact GlobalTheory.LeviUnitary.ext_unitary c q1 q2 q3 hku
  · have hk' : Commute (k - 1) θ₁ := hkc.sub_left (Commute.one_left _)
    show (1 + ι * (k - 1) * P.map c) * θ = θ * (1 + ι * (k - 1) * P.map c)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hπθ, ← Matrix.mul_assoc,
      Matrix.mul_assoc ι, hk'.eq, ← Matrix.mul_assoc ι, ← tie]
    simp only [Matrix.mul_assoc]
  · rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, q1, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
      add_sub_cancel]
  · have e2 : P *ᵥ (fun i => c (z i)) = 0 := by rw [hP, ← mulVec_mulVec, hz, mulVec_zero]
    have e3 : P.map c *ᵥ z = 0 := by
      funext j
      have := congrArg c (congrFun e2 j)
      simpa [mulVec, dotProduct, map_sum, map_mul, hc] using this
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec, e3, mulVec_zero, add_zero]
private theorem exists_ext_line (c : R →+* R) (hc : ∀ z, c (c z) = z) {J θ : Matrix (Fin n) (Fin n) R}
    {J₁ θ₁ k k' : Matrix (Fin m) (Fin m) R} {ι : Matrix (Fin n) (Fin m) R} {x : Fin n → R} {a : Fin m → R}
    (sk : J.map c = -Jᵀ) (hxx : x ⬝ᵥ J *ᵥ (fun i => c (x i)) = 0) (hιx : (ιᵀ * J) *ᵥ (fun i => c (x i)) = 0)
    (gram : ιᵀ * J * ι.map c = J₁) (hdet : IsUnit J₁.det) (t1 : θ * θ = 1) (t2 : θᵀ * J * θ.map c = J)
    (s1 : θ₁ * θ₁ = 1) (s2 : θ₁ᵀ * J₁ * θ₁.map c = J₁)
    (tie : θ * (ι + vecMulVec x a) = (ι + vecMulVec x a) * θ₁) (hk : k * k' = 1)
    (hku : kᵀ * J₁ * k.map c = J₁) (hkc : Commute k θ₁) :
    ∃ κ κ' : Matrix (Fin n) (Fin n) R, κ * κ' = 1 ∧ κᵀ * J * κ.map c = J ∧ Commute κ θ ∧ κ *ᵥ x = x ∧
      ∃ b, κ * ι = ι * k + vecMulVec x b := by
  have h1 : ((ι + vecMulVec x a)ᵀ * J) *ᵥ (fun i => c (x i)) = 0 := by
    rw [transpose_add, Matrix.add_mul, add_mulVec, hιx, zero_add, transpose_vecMulVec, ← mulVec_mulVec,
      vecMulVec_mulVec, hxx]
    simp
  have h2 : (x ᵥ* J) ᵥ* ι.map c = 0 := by
    funext j
    have := congrArg c (congrFun hιx j)
    have skij : ∀ i l, c (J i l) = -J l i := fun i l => congrFun (congrFun sk i) l
    simp only [mulVec, dotProduct, Matrix.mul_apply, map_sum, map_mul, hc, skij, transpose_apply, Pi.zero_apply,
      map_zero, Finset.sum_mul] at this
    simp only [vecMul, dotProduct, map_apply, Pi.zero_apply, Finset.sum_mul]
    rw [← neg_eq_zero, ← this, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have gram' : (ι + vecMulVec x a)ᵀ * J * (ι + vecMulVec x a).map c = J₁ := by
    have e : (vecMulVec x a).map c = vecMulVec (fun i => c (x i)) (fun i => c (a i)) := by
      ext i j; simp [vecMulVec_apply]
    rw [Matrix.map_add _ (map_add c), Matrix.mul_add, e, mul_vecMulVec, h1, zero_vecMulVec, add_zero, transpose_add,
      Matrix.add_mul, Matrix.add_mul, gram, transpose_vecMulVec, vecMulVec_mul, vecMulVec_mul, h2, vecMulVec_zero,
      add_zero]
  obtain ⟨κ, κ', k1, k2, k3, k4, k5⟩ := exists_ext c hc sk gram' hdet t1 t2 s1 s2 tie hk hku hkc
  have hx := k5 x h1
  refine ⟨κ, κ', k1, k2, k3, hx, a ᵥ* k - a, ?_⟩
  rw [Matrix.mul_add, mul_vecMulVec, hx, Matrix.add_mul, vecMulVec_mul] at k4
  rw [vecMulVec_sub, ← add_sub_assoc, ← k4, add_sub_cancel_right]
end Local
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
private theorem det_ne_zero {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (e : E →+* ℂ) {θ : Matrix (Fin n) (Fin n) ℂ}
    (h : IsCartan (Complex.I • J.map e) θ) : J.det ≠ 0 := by
  intro hd
  have h0 : (J.map e).det = 0 := by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hx : star z ≠ 0 := fun h' => hz0 (by simpa using congrArg star h')
  have := h.2.2 (star z) hx
  rw [star_star, Matrix.smul_mulVec, hz, smul_zero, dotProduct_zero, Complex.zero_re] at this
  exact lt_irrefl _ this
private theorem isLevi_mul_one {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {γ h₁ : UA σ Y₁.J}
    {m m' : UA σ Y.J} (h : IsLevi (W₁ := Y₁) H 1 γ m) (h' : IsLevi (W₁ := Y₁) H 1 h₁ m') :
    IsLevi (W₁ := Y₁) H 1 (γ * h₁) (m * m') := by
  have e : mat (m * m') = mat m * mat m' := rfl
  have e1 : mat (γ * h₁) = mat γ * mat h₁ := rfl
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  refine ⟨?_, ?_, ?_⟩
  · rw [e, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, h1, smul_smul, Units.val_one, one_mul]
  · rw [e, ← Matrix.mulVec_mulVec, h2', Matrix.mulVec_smul, h2, smul_smul, inv_one, Units.val_one, map_one, one_mul]
  · rw [e, e1, Matrix.mul_assoc, h3', ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
private theorem levi_conj_mem {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {γ : UA σ Y₁.J}
    {m : UA σ Y.J} (hm : IsLevi (W₁ := Y₁) H 1 γ m) {u : UA σ Y.J} (hu : u ∈ unip σ Y H) :
    m * u * m⁻¹ ∈ unip σ Y H := by
  obtain ⟨hx, -, hι⟩ := hm
  rw [Units.val_one, one_smul] at hx
  set x := incV F H.x with hxdef
  set A := incM F H.ι with hAdef
  have hinv : mat m⁻¹ * mat m = 1 := Units.inv_mul m.1
  have hγ : mat γ * mat γ⁻¹ = 1 := Units.mul_inv γ.1
  have hxi : mat m⁻¹ *ᵥ x = x := by
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hAi : mat m⁻¹ * A = A * mat γ⁻¹ := by
    calc mat m⁻¹ * A = mat m⁻¹ * (A * mat γ) * mat γ⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc A, hγ, Matrix.mul_one]
      _ = A * mat γ⁻¹ := by rw [← hι, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hle : unip σ Y H ≤ (unip σ Y H).comap (MulAut.conj m).toMonoidHom := by
    unfold unip
    rw [Subgroup.closure_le]
    rintro w ⟨hwx, hwz⟩
    refine Subgroup.subset_closure ?_
    have e : mat ((MulAut.conj m).toMonoidHom w) = mat m * mat w * mat m⁻¹ := rfl
    refine ⟨?_, fun z => ?_⟩
    · rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxi, hwx, hx]
    · obtain ⟨a, ha⟩ := hwz (mat γ⁻¹ *ᵥ z)
      refine ⟨a, ?_⟩
      have e1 : mat m⁻¹ *ᵥ (A *ᵥ z) = A *ᵥ (mat γ⁻¹ *ᵥ z) := by
        rw [Matrix.mulVec_mulVec, hAi, Matrix.mulVec_mulVec]
      have e2 : mat m *ᵥ (A *ᵥ (mat γ⁻¹ *ᵥ z)) = A *ᵥ z := by
        rw [Matrix.mulVec_mulVec, hι, Matrix.mulVec_mulVec, Matrix.mul_assoc, hγ, Matrix.mul_one]
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, ha, Matrix.mulVec_add, e2, Matrix.mulVec_smul, hx]
  exact hle hu
private theorem exists_unip_mul_mem_kInf {B : Base F E} (hCM : IsCMExt F E σ) {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁}
    {P : Plane E n n₁} (hsk : ∀ i j, σ (Y.J j i) = -Y.J i j) (hx0 : P.x ≠ 0) (hxx : form σ Y.J P.x P.x = 0)
    (horth : ∀ u, form σ Y.J (P.ι *ᵥ u) P.x = 0) (hgram : P.ιᵀ * Y.J * P.ι.map σ = Y₁.J)
    (hcart : ∀ w, IsCartan (Complex.I • Y.J.map (B.emb w).1) (Y.θ w)) (hmaj : InducedMaj B P Y Y₁)
    {k₁ : UA σ Y₁.J} (hk₁ : k₁ ∈ KInf σ Y₁ B.emb) {m : UA σ Y.J} (hm : IsLevi (W₁ := Y₁) P 1 k₁ m) :
    ∃ u ∈ unip σ Y P, u * m ∈ KInf σ Y B.emb := by
  have hτσ : ∀ w (e : E), (B.emb w).1 (σ e) = starRingEnd ℂ ((B.emb w).1 e) := fun w e => hCM.2.2.2 (B.emb w).1 e
  have hinc : ∀ w {k l : ℕ} (A : Matrix (Fin k) (Fin l) E), (incM F A).map (piInf (B.emb w)) = A.map (B.emb w).1 :=
    fun w _ _ A => by ext i j; simp [incM, GlobalTheory.ThK.PlaneEv.AdaptedJ.piInf_inclR]
  have hv : ∀ w, (piInf (B.emb w)) ∘ incV F P.x = fun j => (B.emb w).1 (P.x j) := fun w => by
    funext j; simp [incV, GlobalTheory.ThK.PlaneEv.AdaptedJ.piInf_inclR]
  have hcan : ∀ {l : ℕ} {A T : Matrix (Fin l) (Fin l) ℂ}, Tᵀ * (Complex.I • A) * T.map star = Complex.I • A →
      Tᵀ * A * T.map (starRingEnd ℂ) = A := fun {l A T} h => by
    rw [Matrix.mul_smul, Matrix.smul_mul] at h
    exact smul_right_injective _ Complex.I_ne_zero h
  have hdet : Y₁.J.det ≠ 0 := det_ne_zero (B.emb (Classical.arbitrary (InfinitePlace F))).1 (hmaj.cartan _)
  have hloc : ∀ w : InfinitePlace F, ∃ κ κ' : Matrix (Fin n) (Fin n) ℂ, κ * κ' = 1 ∧
      κᵀ * Y.J.map (B.emb w).1 * κ.map (starRingEnd ℂ) = Y.J.map (B.emb w).1 ∧ Commute κ (Y.θ w) ∧
      κ *ᵥ (fun j => (B.emb w).1 (P.x j)) = (fun j => (B.emb w).1 (P.x j)) ∧
      ∃ b, κ * P.ι.map (B.emb w).1 = P.ι.map (B.emb w).1 * (mat k₁).map (piInf (B.emb w)) +
        Matrix.vecMulVec (fun j => (B.emb w).1 (P.x j)) b := by
    intro w
    obtain ⟨a, ha⟩ := hmaj.tie w
    refine exists_ext_line (J₁ := Y₁.J.map (B.emb w).1) (k' := (mat k₁⁻¹).map (piInf (B.emb w))) (starRingEnd ℂ)
      (fun z => Complex.conj_conj z) ?_ ?_ ?_ ?_ ?_ (hcart w).1 (hcan (hcart w).2.1) (hmaj.cartan w).1
      (hcan (hmaj.cartan w).2.1) ha ?_ ?_ (hk₁.2 w)
    · ext i j
      simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.transpose_apply, ← hτσ, hsk, map_neg]
    · have := congrArg (B.emb w).1 hxx
      simpa [form, dotProduct, Matrix.mulVec, map_sum, map_mul, hτσ] using this
    · funext j
      have := congrArg (B.emb w).1 (horth (Pi.single j 1))
      rw [form, Matrix.mulVec_single_one] at this
      rw [← Matrix.mulVec_mulVec]
      simpa [dotProduct, Matrix.mulVec, map_sum, map_mul, hτσ] using this
    · rw [← hgram, Matrix.map_mul, Matrix.map_mul]
      congr 1
      ext i j
      simp only [Matrix.map_apply, hτσ]
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_iff_ne_zero]
      exact (map_ne_zero _).2 hdet
    · have hinv : mat k₁ * mat k₁⁻¹ = 1 := Units.mul_inv k₁.1
      rw [← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero _) (map_one _)]
    · have h2 : (mat k₁)ᵀ * incM F Y₁.J * (mat k₁).map (cA σ) = incM F Y₁.J := k₁.2
      have hmapc : ((mat k₁).map (cA σ)).map (piInf (B.emb w)) =
          ((mat k₁).map (piInf (B.emb w))).map (starRingEnd ℂ) := by
        ext i j; exact GlobalTheory.RealPlaceConj.piInf_cA_eq_star F E σ hCM w (B.emb w) _
      have := congrArg (fun A => A.map (piInf (B.emb w))) h2
      simp only [Matrix.map_mul, ← Matrix.transpose_map, hinc, hmapc] at this
      exact this
  choose κ κ' hκ1 hκ2 hκ3 hκ4 b hκ5 using hloc
  obtain ⟨K, hKat, hKmap⟩ := GlobalTheory.ArchGlueMat.exists_unitary_glue σ B.emb Y.J κ κ' hCM hκ1 hκ2
  set x := incV F P.x with hxdef
  set A := incM F P.ι with hAdef
  have hKx : mat K *ᵥ x = x := by
    funext i
    apply sub_eq_zero.1
    apply GlobalTheory.ArchInj.eq_zero_of_at_of_piInf F E σ hCM B.emb
    · intro u hu
      have e : (mat K *ᵥ x) i - x i = ((mat K - 1) *ᵥ x) i := by simp [Matrix.sub_mulVec]
      rw [e, ← Pi.smul_apply, ← Matrix.smul_mulVec, hKat u hu, Matrix.zero_mulVec, Pi.zero_apply]
    · intro w
      rw [map_sub, RingHom.map_mulVec, hKmap, hv, hκ4]
      exact sub_eq_zero.2 (congrFun (hv w) i).symm
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hx0
  have hi₀' : P.x i₀ ≠ 0 := hi₀
  set D := mat K * A - A * mat k₁ with hD
  have hDat : At (evI F) D := by
    intro u hu
    have e : D = (mat K - 1) * A - A * (mat k₁ - 1) := by
      rw [hD, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rw [e, smul_sub, ← Matrix.smul_mul, hKat u hu, ← Matrix.mul_smul, hk₁.1 u hu, Matrix.zero_mul, Matrix.mul_zero, sub_self]
  have hDw : ∀ w i j, piInf (B.emb w) (D i j) = (B.emb w).1 (P.x i) * b w j := by
    intro w i j
    have : D.map (piInf (B.emb w)) = Matrix.vecMulVec (fun j => (B.emb w).1 (P.x j)) (b w) := by
      rw [hD, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hKmap, hinc, hκ5, add_sub_cancel_left]
    exact congrFun (congrFun this i) j
  have hDx : D = Matrix.vecMulVec x fun j => inclR (F := F) (AF F) (P.x i₀)⁻¹ * D i₀ j := by
    ext i j
    apply sub_eq_zero.1
    apply GlobalTheory.ArchInj.eq_zero_of_at_of_piInf F E σ hCM B.emb
    · intro u hu
      have h1 : ∀ i j, u • D i j = 0 := fun i j => congrFun (congrFun (hDat u hu) i) j
      rw [Matrix.vecMulVec_apply, smul_sub, h1, ← mul_smul_comm, ← mul_smul_comm, h1, mul_zero, mul_zero, sub_zero]
    · intro w
      have h0 : (B.emb w).1 (P.x i₀) ≠ 0 := (map_ne_zero _).2 hi₀'
      have h1 : piInf (B.emb w) (x i) = (B.emb w).1 (P.x i) := congrFun (hv w) i
      rw [Matrix.vecMulVec_apply, map_sub, map_mul, map_mul, hDw, hDw, h1, GlobalTheory.ThK.PlaneEv.AdaptedJ.piInf_inclR, map_inv₀,
        inv_mul_cancel_left₀ h0, sub_self]
  obtain ⟨hx, -, hι⟩ := hm
  rw [Units.val_one, one_smul, ← hxdef] at hx
  rw [← hAdef] at hι
  have hinv : mat m⁻¹ * mat m = 1 := Units.inv_mul m.1
  have hγ : mat k₁ * mat k₁⁻¹ = 1 := Units.mul_inv k₁.1
  have hxi : mat m⁻¹ *ᵥ x = x := by
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hAi : mat m⁻¹ * A = A * mat k₁⁻¹ := by
    calc mat m⁻¹ * A = mat m⁻¹ * (A * mat k₁) * mat k₁⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc A, hγ, Matrix.mul_one]
      _ = A * mat k₁⁻¹ := by rw [← hι, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  refine ⟨K * m⁻¹, Subgroup.subset_closure ⟨?_, fun z => ?_⟩, ?_⟩
  · show (mat K * mat m⁻¹) *ᵥ x = x
    rw [← Matrix.mulVec_mulVec, hxi, hKx]
  · refine ⟨(fun j => inclR (F := F) (AF F) (P.x i₀)⁻¹ * D i₀ j) ⬝ᵥ (mat k₁⁻¹ *ᵥ z), ?_⟩
    show (mat K * mat m⁻¹) *ᵥ (A *ᵥ z) = A *ᵥ z + _ • x
    have e : mat K * A = A * mat k₁ + Matrix.vecMulVec x fun j => inclR (F := F) (AF F) (P.x i₀)⁻¹ * D i₀ j := by
      rw [← hDx, hD]; abel
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAi, ← Matrix.mul_assoc, e, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, hγ, Matrix.mul_one, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  · rw [inv_mul_cancel_right]
    exact ⟨hKat, fun w => by rw [hKmap w]; exact hκ3 w⟩
end GlobalTheory.ThK.DescB.GenKFin
end
end

set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.ThK.DescB.GenKFin
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E), B.IsGood σ →
    ∀ (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (P : Plane E n n₁), (∀ i j, σ (Y.J j i) = -Y.J i j) →
      IsIsoPlane σ B P Y Y₁ →
      ∀ (c : E) (hc : c ≠ 0), σ c = -c →
      ∀ fa : UA σ Y.J → ℂ, (∀ K : Subgroup (GAd σ (c • Y.J.map σ)), (∀ x ∈ K, (toGAd hσ Y.J hc).symm x ∈ KInf σ Y B.emb) →
        IsAutOn σ (c • Y.J.map σ) ((unip σ Y P).map (toGAd hσ Y.J hc).toMonoidHom) K (fun x => fa ((toGAd hσ Y.J hc).symm x))) →
      ∀ h ∈ finK σ Y B.emb, (∀ h₁ : UA σ Y₁.J, ∃ m : UA σ Y.J, IsLevi (W₁ := Y₁) P 1 h₁ m) →
      ∀ g : UA σ Y₁.J → ℂ, (∀ h₁ m, IsLevi (W₁ := Y₁) P 1 h₁ m → g h₁ = fa (m * h)) →
      ∀ K₁ : Subgroup (GAd σ (c • Y₁.J.map σ)), (∀ x ∈ K₁, (toGAd hσ Y₁.J hc).symm x ∈ KInf σ Y₁ B.emb) →
        FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K₁ => fun x => (fun x => g ((toGAd hσ Y₁.J hc).symm x)) (x * k))) := by
  intro F E _ _ _ _ _ σ hσ B hB n n₁ Y Y₁ P hsk hI c hc hcσ fa hfa h hh hlev g hg K₁ hK₁
  obtain ⟨hn, hxx, hyy, hxy, horth, hgram, hcart, hmaj⟩ := hI
  obtain ⟨k₀, hk₀, g₀, hg₀, rfl⟩ := hh
  have hx0 : P.x ≠ 0 := by
    intro e
    rw [e] at hxy
    simp [form] at hxy
  set T := toGAd hσ Y.J hc with hT
  set T₁ := toGAd hσ Y₁.J hc with hT₁
  let K : Subgroup (GAd σ (c • Y.J.map σ)) := (kInfGrp σ Y B.emb).comap T.symm.toMonoidHom
  have hA := hfa K (fun x hx => hx)
  have hfin := kfin_iff.2 hA.kfin
  have hleft : ∀ u ∈ unip σ Y P, ∀ y, fa (u * y) = fa y := by
    intro u hu y
    have := hA.left (T u) ⟨u, hu, rfl⟩ (T y)
    simpa using this
  choose M hM using hlev
  let L : (GAd σ (c • Y.J.map σ) → ℂ) →ₗ[ℂ] (GAd σ (c • Y₁.J.map σ) → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun x => T (M (T₁.symm x) * (k₀ * g₀))
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k : K => fun y =>
    (fun x => fa (T.symm x)) (y * k))).map L) ?_
  rw [Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨u, hu, hκ⟩ := exists_unip_mul_mem_kInf hB.cm hsk hx0 hxx (fun v => (horth v).1) hgram hcart hmaj
    (hK₁ k k.2) (hM (T₁.symm k))
  have hκ' : k₀⁻¹ * (u * M (T₁.symm k)) * k₀ ∈ kInfGrp σ Y B.emb :=
    mul_mem (mul_mem (inv_mem (show k₀ ∈ kInfGrp σ Y B.emb from hk₀)) hκ) hk₀
  have hcomm := (GlobalTheory.kInf_one_mul_commute_finPt F E σ n Y B.emb).2.2 g₀ hg₀ _ hκ'
  refine ⟨_, Submodule.subset_span ⟨⟨T (k₀⁻¹ * (u * M (T₁.symm k)) * k₀), ?_⟩, rfl⟩, ?_⟩
  · show T.symm (T _) ∈ kInfGrp σ Y B.emb
    rw [MulEquiv.symm_apply_apply]
    exact hκ'
  · funext x
    show fa (T.symm (T (M (T₁.symm x) * (k₀ * g₀)) * T (k₀⁻¹ * (u * M (T₁.symm k)) * k₀))) = g (T₁.symm (x * k))
    rw [← map_mul, MulEquiv.symm_apply_apply, map_mul T₁.symm, hg _ _ (isLevi_mul_one (hM _) (hM _)),
      ← hleft _ (levi_conj_mem (hM (T₁.symm x)) hu) (M (T₁.symm x) * M (T₁.symm k) * (k₀ * g₀)),
      mul_assoc (M (T₁.symm x)) (k₀ * g₀), mul_assoc k₀ g₀, hcomm]
    congr 1
    group
end _root_.GlobalTheory.T
