-- Prove2me | solution 1 for GlobalTheory.ConeSmallMidJB.exists_levi_swap_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:38.857682+00:00
-- url     : https://prove2.me/submissions/717e0258-7ded-4ec0-88f7-8390d63de3e5

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
import Definitions.hex_c8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirst
import Theorems.hex_15.hex_a1.Thm_GlobalTheory_SwapShear_swapM_mulVec
import Theorems.hex_9b.hex_61.Thm_GlobalTheory_SwapShear_shM_mulVec
import Theorems.hex_b2.hex_58.Thm_GlobalTheory_SwapShear_mul_eq_self
import Theorems.hex_67.hex_f1.Thm_GlobalTheory_SwapShear_fm_mulVec_mulVec
import Theorems.hex_75.hex_d0.Thm_GlobalTheory_SwapShear_swapM_invol
import Theorems.hex_fc.hex_6e.Thm_GlobalTheory_SwapShear_swapM_unitary
import Theorems.hex_90.hex_53.Thm_GlobalTheory_SwapShear_shM_mul
import Theorems.hex_ab.hex_af.Thm_GlobalTheory_SwapShear_shM_unitary
import Theorems.hex_8f.hex_45.Thm_GlobalTheory_SwapShear_map_inc_mulVec
import Theorems.hex_96.hex_4a.Thm_GlobalTheory_SwapShear_incM_mulVec_single
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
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
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_79.hex_95.Thm_GlobalTheory_LeviPlane_cA_inclR
import Theorems.hex_2b.hex_df.Thm_GlobalTheory_LeviPlane_cA_invol
import Theorems.hex_da.hex_86.Thm_GlobalTheory_LeviPlane_cAr_inclR
import Theorems.hex_06.hex_73.Thm_GlobalTheory_LeviPlane_fm_inc
import Theorems.hex_48.hex_44.Thm_GlobalTheory_LeviPlane_fm_skew
import Theorems.hex_86.hex_2c.Thm_GlobalTheory_LeviPlane_fm_sub_left
import Theorems.hex_fc.hex_b8.Thm_GlobalTheory_LeviPlane_fm_sub_right
import Theorems.hex_a1.hex_7d.Thm_GlobalTheory_LeviPlane_fm_yx
import Theorems.hex_44.hex_83.Thm_GlobalTheory_LeviPlane_sigma_invol
import Theorems.hex_bb.hex_a1.Thm_GlobalTheory_LeviTorus_cA_invol
import Theorems.hex_8f.hex_b7.Thm_GlobalTheory_LeviTorus_sigma_invol
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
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
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_db.hex_01.Thm_GlobalTheory_ThK_exists_isLevi_unitary_smaller
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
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
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory.LeviPlane GlobalTheory.SwapShear
namespace GlobalTheory.ConeSmallMidJB
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (V : Spc F E a) (V' : Spc F E b) (W₁' : Spc F E (a + b)), IsTriple B (reG G₁ V V' W₁') X om₁ om₁' →
    ∀ (e : ℕ) (W₂ : Spc F E e) (H₂ : Plane E (a + b) e) (i₀ i₁ : ℕ), H₂.IsAdapted σ B (reG G₁ V V' W₁').W W₂ i₀ i₁ →
    ∃ emb : UA σ G₁.W.J → UA σ G.W.J, (∀ h₁, IsLevi H' 1 h₁ (emb h₁)) ∧ (∃ w : UA σ G.W.J, IsSwap H' H₂ w) ∧
      ∃ nn : AE F E → UA σ G.W.J, IsShear H' H₂ nn := by
  intro F E _ _ _ _ _ σ B a b G G₁ H H' hC X om om' om₁ om₁' hT hT₁ V V' W₁' hT' e W₂ H₂ i₀ i₁ hH₂
  have hσ : ∀ x, σ (σ x) = x := sigma_invol hT.base.cm
  have hH' := hC.hH'
  let c : E →+* E := σ.toRingHom
  have hc : ∀ x, c (c x) = x := hσ
  have hJ : ∀ i j, c (G.W.J j i) = -G.W.J i j := fun i j => hT.geo.hW.skew i j
  have gram : ∀ u v, fm c G.W.J (H'.ι *ᵥ u) (H'.ι *ᵥ v) = fm c G₁.W.J u v := by
    intro u v; rw [fm_mulVec_mulVec]; congr 1; exact hH'.gram
  have hxx : fm c G.W.J H'.x H'.x = 0 := hH'.xx
  have hyy : fm c G.W.J H'.y H'.y = 0 := hH'.yy
  have hxy : fm c G.W.J H'.x H'.y = 1 := hH'.xy
  have hyx : fm c G.W.J H'.y H'.x = -1 := fm_yx hc hJ hxx hyy hxy
  have oX : ∀ u, fm c G.W.J (H'.ι *ᵥ u) H'.x = 0 := fun u => (hH'.orth u).1
  have oY : ∀ u, fm c G.W.J (H'.ι *ᵥ u) H'.y = 0 := fun u => (hH'.orth u).2
  have skew0 : ∀ p q, fm c G.W.J p q = 0 → fm c G.W.J q p = 0 := by
    intro p q h; rw [fm_skew c hc G.W.J hJ, h, map_zero, neg_zero]
  have h2xx : fm c G₁.W.J H₂.x H₂.x = 0 := hH₂.xx
  have h2yy : fm c G₁.W.J H₂.y H₂.y = 0 := hH₂.yy
  have h2xy : fm c G₁.W.J H₂.x H₂.y = 1 := hH₂.xy
  have h2oX : ∀ u, fm c G₁.W.J (H₂.ι *ᵥ u) H₂.x = 0 := fun u => (hH₂.orth u).1
  have h2oY : ∀ u, fm c G₁.W.J (H₂.ι *ᵥ u) H₂.y = 0 := fun u => (hH₂.orth u).2
  have hx'x' : fm c G.W.J (H'.ι *ᵥ H₂.x) (H'.ι *ᵥ H₂.x) = 0 := by rw [gram, h2xx]
  have hy'y' : fm c G.W.J (H'.ι *ᵥ H₂.y) (H'.ι *ᵥ H₂.y) = 0 := by rw [gram, h2yy]
  have hx'y' : fm c G.W.J (H'.ι *ᵥ H₂.x) (H'.ι *ᵥ H₂.y) = 1 := by rw [gram, h2xy]
  have hy'x' : fm c G.W.J (H'.ι *ᵥ H₂.y) (H'.ι *ᵥ H₂.x) = -1 := fm_yx hc hJ hx'x' hy'y' hx'y'
  have hx'x : fm c G.W.J (H'.ι *ᵥ H₂.x) H'.x = 0 := oX _
  have hx'y : fm c G.W.J (H'.ι *ᵥ H₂.x) H'.y = 0 := oY _
  have hy'x : fm c G.W.J (H'.ι *ᵥ H₂.y) H'.x = 0 := oX _
  have hy'y : fm c G.W.J (H'.ι *ᵥ H₂.y) H'.y = 0 := oY _
  have hxx' := skew0 _ _ hx'x
  have hyx' := skew0 _ _ hx'y
  have hxy' := skew0 _ _ hy'x
  have hyy' := skew0 _ _ hy'y

  have cX : ∀ j, fm c G.W.J (H'.ι *ᵥ (H₂.ι *ᵥ Pi.single j 1)) H'.x = 0 := fun j => oX _
  have cY : ∀ j, fm c G.W.J (H'.ι *ᵥ (H₂.ι *ᵥ Pi.single j 1)) H'.y = 0 := fun j => oY _
  have cX' : ∀ j, fm c G.W.J (H'.ι *ᵥ (H₂.ι *ᵥ Pi.single j 1)) (H'.ι *ᵥ H₂.x) = 0 := fun j => by
    rw [gram, h2oX]
  have cY' : ∀ j, fm c G.W.J (H'.ι *ᵥ (H₂.ι *ᵥ Pi.single j 1)) (H'.ι *ᵥ H₂.y) = 0 := fun j => by
    rw [gram, h2oY]
  refine ⟨fun h₁ => (exists_isLevi_unitary_smaller F E σ B (a + (b + 2)) (a + b) G.W G₁.W H' a (a + b + 1) _ _ _ _
      hT.base hT.geo.hW hT₁.geo.hW hH' h₁).choose,
    fun h₁ => (exists_isLevi_unitary_smaller F E σ B (a + (b + 2)) (a + b) G.W G₁.W H' a (a + b + 1) _ _ _ _
      hT.base hT.geo.hW hT₁.geo.hW hH' h₁).choose_spec, ?_, ?_⟩
  ·
    let S := swapM c G.W.J (H'.ι *ᵥ H₂.x - H'.x) (H'.ι *ᵥ H₂.y - H'.y)
    have haa : fm c G.W.J (H'.ι *ᵥ H₂.x - H'.x) (H'.ι *ᵥ H₂.x - H'.x) = 0 := by
      simp only [fm_sub_left, fm_sub_right, hxx, hx'x', hxx', hx'x]; ring
    have hbb : fm c G.W.J (H'.ι *ᵥ H₂.y - H'.y) (H'.ι *ᵥ H₂.y - H'.y) = 0 := by
      simp only [fm_sub_left, fm_sub_right, hyy, hy'y', hyy', hy'y]; ring
    have hab : fm c G.W.J (H'.ι *ᵥ H₂.x - H'.x) (H'.ι *ᵥ H₂.y - H'.y) = 2 := by
      simp only [fm_sub_left, fm_sub_right, hxy, hx'y', hxy', hx'y]; ring
    have hba : fm c G.W.J (H'.ι *ᵥ H₂.y - H'.y) (H'.ι *ᵥ H₂.x - H'.x) = -2 := by
      simp only [fm_sub_left, fm_sub_right, hyx, hy'x', hyx', hy'x]; ring
    have hSS : S * S = 1 := swapM_invol hc hJ haa hbb hab hba
    have hSU : Sᵀ * G.W.J * S.map c = G.W.J := swapM_unitary hc hJ haa hbb hab hba
    have sx : S *ᵥ H'.x = H'.ι *ᵥ H₂.x := by
      rw [swapM_mulVec]; simp only [fm_sub_right, hxx, hxy, hxx', hxy']; ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have sy : S *ᵥ H'.y = H'.ι *ᵥ H₂.y := by
      rw [swapM_mulVec]; simp only [fm_sub_right, hyx, hyy, hyx', hyy']; ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have sx' : S *ᵥ (H'.ι *ᵥ H₂.x) = H'.x := by
      rw [swapM_mulVec]; simp only [fm_sub_right, hx'x, hx'y, hx'x', hx'y']; ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have sy' : S *ᵥ (H'.ι *ᵥ H₂.y) = H'.y := by
      rw [swapM_mulVec]; simp only [fm_sub_right, hy'x, hy'y, hy'x', hy'y']; ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have scol : S * (H'.ι * H₂.ι) = H'.ι * H₂.ι := by
      apply mul_eq_self
      intro j
      rw [← Matrix.mulVec_mulVec, swapM_mulVec]
      simp only [fm_sub_right, cX j, cY j, cX' j, cY' j, sub_zero, zero_smul, add_zero]
    let gE : GL (Fin (a + (b + 2))) E := ⟨S, S, hSS, hSS⟩
    have hU : Matrix.GeneralLinearGroup.map (inclR (F := F) (AF F)) gE ∈ GlobalTheory.WeilM.UG (cA σ) (incM F G.W.J) := by
      show (S.map (inclR (F := F) (AF F)))ᵀ * incM F G.W.J * (S.map (inclR (F := F) (AF F))).map (cA σ) = incM F G.W.J
      have e1 : (S.map (inclR (F := F) (AF F))).map (cA σ) = (S.map c).map (inclR (F := F) (AF F)) := by
        ext k l; simp only [Matrix.map_apply]; exact cA_inclR σ _
      rw [e1]
      show (S.map (inclR (F := F) (AF F)))ᵀ * G.W.J.map (inclR (F := F) (AF F)) * (S.map c).map (inclR (F := F) (AF F)) =
        G.W.J.map (inclR (F := F) (AF F))
      rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hSU]
    let w : UA σ G.W.J := ⟨Matrix.GeneralLinearGroup.map (inclR (F := F) (AF F)) gE, hU⟩
    have hmat : mat w = S.map (inclR (F := F) (AF F)) := rfl
    refine ⟨w, Subgroup.mem_subgroupOf.2 ⟨gE, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmat, map_inc_mulVec, sx]
    · rw [hmat, map_inc_mulVec, sy]
    · rw [hmat, map_inc_mulVec, sx']
    · rw [hmat, map_inc_mulVec, sy']
    · rw [hmat]
      show S.map (inclR (F := F) (AF F)) * (H'.ι * H₂.ι).map (inclR (F := F) (AF F)) = (H'.ι * H₂.ι).map (inclR (F := F) (AF F))
      rw [← Matrix.map_mul, scol]
  ·
    let ca : AE F E →+* AE F E := (cA σ).toRingHom
    have hca : ∀ z, ca (ca z) = z := fun z => cA_invol hσ z
    have hJA : ∀ i j, ca (incM F G.W.J j i) = -incM F G.W.J i j := by
      intro i j
      simp only [ca, incM, Matrix.map_apply, cAr_inclR, hT.geo.hW.skew, map_neg]
    have inc : ∀ p q r, fm c G.W.J p q = r →
        fm ca (incM F G.W.J) (incV F p) (incV F q) = inclR (F := F) (AF F) r := by
      intro p q r h
      rw [fm_inc]
      have h' : form σ G.W.J p q = r := h
      rw [h']
    have hPP : fm ca (incM F G.W.J) (incV F H'.x) (incV F H'.x) = 0 := by rw [inc _ _ _ hxx, map_zero]
    have hQQ : fm ca (incM F G.W.J) (incV F (H'.ι *ᵥ H₂.y)) (incV F (H'.ι *ᵥ H₂.y)) = 0 := by
      rw [inc _ _ _ hy'y', map_zero]
    have hPQ : fm ca (incM F G.W.J) (incV F H'.x) (incV F (H'.ι *ᵥ H₂.y)) = 0 := by rw [inc _ _ _ hxy', map_zero]
    let N : AE F E → Matrix _ _ (AE F E) := fun t => shM ca (incM F G.W.J) (incV F H'.x) (incV F (H'.ι *ᵥ H₂.y)) t
    have hN : ∀ t, N t * N (-t) = 1 := fun t => shM_mul hca hJA hPP hQQ hPQ t
    have hN' : ∀ t, N (-t) * N t = 1 := fun t => by simpa using hN (-t)
    have hNU : ∀ t, ⟨N t, N (-t), hN t, hN' t⟩ ∈ GlobalTheory.WeilM.UG (cA σ) (incM F G.W.J) := fun t =>
      shM_unitary hca hJA hPP hQQ hPQ t
    refine ⟨fun t => ⟨⟨N t, N (-t), hN t, hN' t⟩, hNU t⟩, fun t => ?_⟩
    have hm : mat (⟨⟨N t, N (-t), hN t, hN' t⟩, hNU t⟩ : UA σ G.W.J) = N t := rfl
    simp only [hm]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show shM ca _ _ _ t *ᵥ _ = _
      rw [shM_mulVec, hPQ, hPP]; simp
    · show shM ca _ _ _ t *ᵥ _ = _
      rw [shM_mulVec, inc _ _ _ hx'y', inc _ _ _ hx'x, map_one, map_zero]; simp
    · show shM ca _ _ _ t *ᵥ _ = _
      rw [shM_mulVec, hQQ, inc _ _ _ hy'x, map_zero]; simp
    · show shM ca _ _ _ t *ᵥ _ = _
      rw [shM_mulVec, inc _ _ _ hyy', inc _ _ _ hyx, map_zero, map_neg, map_one]
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, zero_mul, add_zero]
      rw [show ca t = cA σ t from rfl]; ring
    · apply mul_eq_self
      intro j
      rw [incM_mulVec_single, ← Matrix.mulVec_mulVec]
      show shM ca _ _ _ t *ᵥ _ = _
      rw [shM_mulVec, inc _ _ _ (cY' j), inc _ _ _ (cX j), map_zero]; simp
end GlobalTheory.ConeSmallMidJB
