-- Prove2me | Definitions.hex_63.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_OptInEqSome
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:00:17.438408+00:00
-- url     : https://prove2.me/theorems/63965531-451a-56f0-a038-dac736711a77
-- title:
--   Opt In Eq Some
-- statement:
--   Definitions and structural lemmas for Opt In Eq Some, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/OptInEqSome.lean

import Definitions.hex_54.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_RhoBar
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Theorems.hex_80.hex_fb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_congr
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ab.hex_8b.Thm_Formalism_NG_epsMap_apply
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_76.hex_35.Thm_GlobalTheory_Cmp_SmallJumps_mult_eq
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_9a.hex_03.Thm_GlobalTheory_HilbertModel_coe_equivSub
import Theorems.hex_ec.hex_d5.Thm_GlobalTheory_HilbertModel_e_equivSub_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
import Theorems.hex_bb.hex_c2.Thm_UpperTheory_GalC_Alg_cutAct_inj
import Theorems.hex_8b.hex_1a.Thm_UpperTheory_GalC_Alg_cutM_free
import Theorems.hex_d0.hex_41.Thm_UpperTheory_GalC_Alg_cutT_local
import Theorems.hex_fb.hex_63.Thm_UpperTheory_GalC_Alg_eig_ne
import Theorems.hex_75.hex_73.Thm_UpperTheory_GalC_Alg_mult_eq
import Theorems.hex_1b.hex_21.Thm_UpperTheory_GalC_Alg_qK_surj
import Theorems.hex_c8.hex_91.Thm_UpperTheory_GalC_Alg_qK_tmul
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.NG.epsMap_apply
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HilbertModel.coe_equivSub
attribute [local simp] GlobalTheory.HilbertModel.e_equivSub_symm
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
namespace UpperTheory.GalC
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual NumberField IsDedekindDomain GlobalTheory.HeightCounting Alg
section Layer
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
open Classical in
set_option maxHeartbeats 2000000 in

def ndCut (N : NData R H what₂) (keep : N.Loc → Prop) (Xs : ∀ i, Set (N.X i)) (ne : ∀ i, keep i → (Xs i).Nonempty) :
    NData R H what₂ :=
  { N with
    Loc := {i // keep i}
    locs := fun j w => (N.locs j w).subtype keep
    locs_mem := fun j w i => Finset.mem_subtype.trans (N.locs_mem j w i.1)
    l := fun i => @NData.l R H what₂ N i.1
    lPrime := fun i => @NData.lPrime R H what₂ N i.1
    j := fun i => @NData.j R H what₂ N i.1
    j_range := fun i => @NData.j_range R H what₂ N i.1
    mu := fun i => @NData.mu R H what₂ N i.1
    w := fun i => @NData.w R H what₂ N i.1
    w_l := fun i => @NData.w_l R H what₂ N i.1
    mu_w := fun i => @NData.mu_w R H what₂ N i.1
    w_tw := fun i => @NData.w_tw R H what₂ N i.1
    O := fun i => @NData.O R H what₂ N i.1
    instO := fun i => @NData.instO R H what₂ N i.1
    domO := fun i => @NData.domO R H what₂ N i.1
    dvrO := fun i => @NData.dvrO R H what₂ N i.1
    algO := fun i => @NData.algO R H what₂ N i.1
    finO := fun i => @NData.finO R H what₂ N i.1
    topO := fun i => @NData.topO R H what₂ N i.1
    trO := fun i => @NData.trO R H what₂ N i.1
    O_adic := fun i => @NData.O_adic R H what₂ N i.1
    O_complete := fun i => @NData.O_complete R H what₂ N i.1
    embK := fun i => @NData.embK R H what₂ N i.1
    embK_w := fun i => @NData.embK_w R H what₂ N i.1
    chi := fun i => @NData.chi R H what₂ N i.1
    chi_cont := fun i => @NData.chi_cont R H what₂ N i.1
    chi_def := fun i => @NData.chi_def R H what₂ N i.1
    s0 := fun i => @NData.s0 R H what₂ N i.1
    restNLevelExponent_of_odd := fun i => @NData.restNLevelExponent_of_odd R H what₂ N i.1
    restNLevelExponent_of_two := fun i => @NData.restNLevelExponent_of_two R H what₂ N i.1
    S := fun i => @NData.S R H what₂ N i.1
    Q := fun i => @NData.Q R H what₂ N i.1
    SQ_split := fun i => @NData.SQ_split R H what₂ N i.1
    SQ_disj := fun i => @NData.SQ_disj R H what₂ N i.1
    SQ_l := fun i => @NData.SQ_l R H what₂ N i.1
    S_def := fun i => @NData.S_def R H what₂ N i.1
    gam0 := fun i => @NData.gam0 R H what₂ N i.1
    locNd_chebotarevPlace_mem := fun i => @NData.locNd_chebotarevPlace_mem R H what₂ N i.1
    restN_tameGenerator_generates := fun i => @NData.restN_tameGenerator_generates R H what₂ N i.1
    chi_ram_Q := fun i => @NData.chi_ram_Q R H what₂ N i.1
    Bj := fun i => @NData.Bj R H what₂ N i.1
    acgBj := fun i => @NData.acgBj R H what₂ N i.1
    modBj := fun i => @NData.modBj R H what₂ N i.1
    freeBj := fun i => @NData.freeBj R H what₂ N i.1
    finBj := fun i => @NData.finBj R H what₂ N i.1
    X := fun i => Xs i.1
    finX := fun i => Fintype.ofFinite _
    neX := fun i => (ne i.1 i.2).to_subtype
    T := fun i => cutT (N.T i.1) (Xs i.1)
    T_local := fun i => by
      haveI := (ne i.1 i.2).to_subtype; haveI := N.T_local i.1
      exact cutT_local _ _
    T_sep := fun i x y h => by
      obtain ⟨f, hf, e⟩ := N.T_sep i.1 x.1 y.1 (fun k => h (Subtype.ext k))
      exact ⟨_, ⟨f, hf, rfl⟩, e⟩
    Mt := fun i => cutM (N.T i.1) (N.act i.1) (Xs i.1)
    acgMt := fun i => inferInstance
    modMt := fun i => inferInstance
    freeMt := fun i => cutM_free _ _ _
    finMt := fun i => inferInstance
    act := fun i => cutAct (N.T i.1) (N.act i.1) (Xs i.1)
    act_inj := fun i => cutAct_inj _ _ _ (N.T_sep i.1) (N.act_inj i.1)
    prMt := fun i => (qK (N.T i.1) (N.act i.1) (Xs i.1)).comp (N.prMt i.1)
    prMt_span := fun i => by
      have := congrArg (Submodule.map (qK (N.T i.1) (N.act i.1) (Xs i.1))) (N.prMt_span i.1)
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 (qK_surj _ _ _)] at this
      exact this
    prMt_lat := fun i => by
      have := congrArg (Submodule.map ((qK (N.T i.1) (N.act i.1) (Xs i.1)).restrictScalars (N.O i.1))) (N.prMt_lat i.1)
      rw [Submodule.map_span, ← Set.image_comp] at this
      refine Eq.trans this ?_
      ext v
      constructor
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        exact ⟨_, (qK_tmul _ _ _ 1 m).symm⟩
      · rintro ⟨m, rfl⟩
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
        exact ⟨_, ⟨m, rfl⟩, qK_tmul _ _ _ 1 m⟩
    eig_ne := fun i x => Alg.eig_ne _ _ _ (N.T_sep i.1) x (N.eig_ne i.1 x.1)
    Z := fun i => (N.Z i.1).subtype _
    Zgood := fun i => (N.Zgood i.1).subtype _
    hT := fun i v k => resT _ _ (N.hT i.1 v k)
    T_gen := fun i => by
      have := congrArg (Subalgebra.map (resA (N.O i.1) (Xs i.1))) (N.T_gen i.1)
      rw [AlgHom.map_adjoin] at this
      refine Eq.trans (congrArg _ ?_) this
      ext f
      constructor
      · rintro ⟨v, k, a, b, c, d, e, g, rfl⟩
        exact ⟨_, ⟨v, k, a, b, c, d, e, g, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨v, k, a, b, c, d, e, g, rfl⟩, rfl⟩
        exact ⟨v, k, a, b, c, d, e, g, rfl⟩ }
open Classical in

def optIn {X : Type} (S : Set X) (o : Option X) : Option S := o.bind fun x => if h : x ∈ S then some ⟨x, h⟩ else none
theorem optIn_eq_some {X : Type} {S : Set X} {o : Option X} {x : S} : optIn S o = some x ↔ o = some x.1 := by
  cases o with
  | none => simp [optIn]
  | some y =>
    simp only [optIn, Option.bind_some, Option.some.injEq]
    split_ifs with h
    · simp [Subtype.ext_iff]
    · simp only [false_iff]; rintro rfl; exact h x.2
set_option maxHeartbeats 2000000 in

def nautCut {N : NData R H what₂} (A : NAut N) (keep : N.Loc → Prop) (Xs : ∀ i, Set (N.X i))
    (ne : ∀ i, keep i → (Xs i).Nonempty) : NAut (ndCut N keep Xs ne) :=
  { A with
    iotaQ := fun i => @NAut.iotaQ R H what₂ N A i.1
    iotaQC := fun i => @NAut.iotaQC R H what₂ N A i.1
    iota_LL := fun i => @NAut.iota_LL R H what₂ N A i.1
    iotaQ_alg := fun i => @NAut.iotaQ_alg R H what₂ N A i.1
    muC := fun i => @NAut.muC R H what₂ N A i.1
    muC_csd := fun i => @NAut.muC_csd R H what₂ N A i.1
    AV := fun i => @NAut.AV R H what₂ N A i.1
    finAV := fun i => @NAut.finAV R H what₂ N A i.1
    typeV := fun i => @NAut.typeV R H what₂ N A i.1
    typeV_ne := fun i => @NAut.typeV_ne R H what₂ N A i.1
    typeV_indep := fun i => @NAut.typeV_indep R H what₂ N A i.1
    typeV_top := fun i => @NAut.typeV_top R H what₂ N A i.1
    locV := fun i => @NAut.locV R H what₂ N A i.1
    satV := fun i => @NAut.satV R H what₂ N A i.1
    locV_unr := fun i => @NAut.locV_unr R H what₂ N A i.1
    infWt := fun i => @NAut.infWt R H what₂ N A i.1
    locW := fun i => @NAut.locW R H what₂ N A i.1
    satW := fun i => @NAut.satW R H what₂ N A i.1
    lab_loc := fun i => @NAut.lab_loc R H what₂ N A i.1
    wdOf := fun i => @NAut.wdOf R H what₂ N A i.1
    wdOf_dim := fun i => @NAut.wdOf_dim R H what₂ N A i.1
    wdOf_unr := fun i => @NAut.wdOf_unr R H what₂ N A i.1
    wdOf_frob := fun i => @NAut.wdOf_frob R H what₂ N A i.1
    wdOf_ine := fun i => @NAut.wdOf_ine R H what₂ N A i.1
    wdOf_mono0 := fun i => @NAut.wdOf_mono0 R H what₂ N A i.1
    IsCrysW := fun i => @NAut.IsCrysW R H what₂ N A i.1
    IsPotCrysW := fun i => @NAut.IsPotCrysW R H what₂ N A i.1
    IsdRW := fun i => @NAut.IsdRW R H what₂ N A i.1
    jumpsW := fun i => @NAut.jumpsW R H what₂ N A i.1
    wdOf_unrL := fun i => @NAut.wdOf_unrL R H what₂ N A i.1
    wdOf_mono0L := fun i => @NAut.wdOf_mono0L R H what₂ N A i.1
    jumpsInf := fun i => @NAut.jumpsInf R H what₂ N A i.1
    locAutHodgeTateWeightsLevelZero := fun i => @NAut.locAutHodgeTateWeightsLevelZero R H what₂ N A i.1
    jumpsInf_def := fun i => @NAut.jumpsInf_def R H what₂ N A i.1
    locAut_hodgeTateWeightsLevelZero_def := fun i => @NAut.locAut_hodgeTateWeightsLevelZero_def R H what₂ N A i.1
    chi_mu := fun i => @NAut.chi_mu R H what₂ N A i.1
    kFbar := fun i => @NAut.kFbar R H what₂ N A i.1
    ptV := fun i P => optIn (Xs i.1) (A.ptV i.1 P)
    pt_surj := fun i x => (A.pt_surj i.1 x.1).imp fun _ h => optIn_eq_some.2 h
    eig_dim := fun i x => by
      have e : {P | optIn (Xs i.1) (A.ptV i.1 P) = some x} = {P | A.ptV i.1 P = some x.1} := Set.ext fun _ => optIn_eq_some
      refine (mult_eq _ _ _ (N.T_sep i.1) x).trans ((A.eig_dim i.1 x.1).trans ?_)
      rw [← e]; rfl
    pt_loc := fun i P x h => A.pt_loc i.1 P x.1 (optIn_eq_some.1 h) }
end Layer
set_option maxHeartbeats 4000000 in

def layCut (D : D7) (c : CutD D) : Lay0 D :=
  { loc := D.loc, locA := D.locA, locT := D.locT
    nd := ndCut D.nd c.keep c.Xs c.ne
    ntw := { D.ntw with
      twOf := fun i => D.ntw.twOf i.1
      twSide := fun i => D.ntw.twSide i.1
      psiL := fun i => D.ntw.psiL i.1
      twOf_l := fun i => D.ntw.twOf_l i.1
      twist₂ := fun i => D.ntw.twist₂ i.1
      twO_emb := fun i => D.ntw.twO_emb i.1
      psiL_ord := fun i => D.ntw.psiL_ord i.1
      psiL_open := fun i => D.ntw.psiL_open i.1
      psiL_anti := fun i => D.ntw.psiL_anti i.1
      psiL_ram := fun i => D.ntw.psiL_ram i.1
      psiL_l := fun i => D.ntw.psiL_l i.1
      chi_tw := fun i => D.ntw.chi_tw i.1 }
    naut := nautCut D.naut c.keep c.Xs c.ne
    nbc := { D.nbc with
      embAV := fun i => D.nbc.embAV i.1
      embAV_inj := fun i => D.nbc.embAV_inj i.1
      embAV_loc := fun i => D.nbc.embAV_loc i.1
      embAV_sat := fun i => D.nbc.embAV_sat i.1
      embAV_sph := fun i => D.nbc.embAV_sph i.1
      embAV_inf := fun i => D.nbc.embAV_inf i.1 }
    nexp := { D.nexp with }
    ntypes := { D.ntypes with
      heckeLoc_gamma_places := fun i => D.ntypes.heckeLoc_gamma_places i.1
      chiT_tg := fun i => D.ntypes.chiT_tg i.1 }
    nStage_trivialCharacter_compat := D.nStage_trivialCharacter_compat, nStage_trivialCharacter_coeff_eq := D.nStage_trivialCharacter_coeff_eq
    nth := { D.nth with }
    nbr := fun i => D.nbr i.1, nbr_ind := fun i => D.nbr_ind i.1, self_good := fun i => D.self_good i.1
    ntwbr := D.ntwbr, ntwbr_ind := D.ntwbr_ind
    loc_tie := fun i => D.loc_tie i.1, bc_tie := fun i => D.bc_tie i.1, rbar_tie := fun i => D.rbar_tie i.1
    mtpar_tie := fun i => D.mtpar_tie i.1 }
theorem layerCut_admissible (D : D7) (c : CutD D) : (layCut D c).ZOk := by
  classical
  have z : ∀ (i : {i // c.keep i}) (x : c.Xs i.1), x ∈ ZN (layCut D c).nd (layCut D c).naut i ↔ x.1 ∈ ZN D.nd D.naut i.1 :=
    fun i x => exists_congr fun P => and_congr optIn_eq_some Iff.rfl
  refine ⟨fun i x => ?_, fun i x => ?_⟩
  · exact (Finset.mem_subtype.trans (D.Z_tie i.1 x.1)).trans (z i x).symm
  · refine (Finset.mem_subtype.trans (D.Zgood_tie i.1 x.1)).trans (and_congr (z i x).symm ?_)
    exact exists_congr fun Sig => and_congr (exists_congr fun P => and_congr optIn_eq_some.symm Iff.rfl) Iff.rfl
def cut (D : D7) (c : CutD D) : D7 :=
  setRaw D (layCut D c).eta (layCut D c).eta_nonneg ((layCut D c).reEta _ (layCut D c).eta_nonneg)
    ((layerCut_admissible D c).reEta _ _) (layCut D c).etaOk_reEta
end UpperTheory.GalC


