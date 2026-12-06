-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.one_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:02.921356+00:00
-- url     : https://prove2.me/submissions/a41a30af-a7fe-4206-bc64-ed76573e2e23

import Mathlib
import Definitions.hex_35.hex_32.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalOne
import Definitions.hex_42.hex_3a.Def_Development_DiscreteGroups_GlobalIrreducibility_OneRatio
import Theorems.hex_b6.hex_ee.Thm_DiscreteGroups_sglob_DzCliff_eig_unique
import Theorems.hex_04.hex_7e.Thm_DiscreteGroups_sglob_DzType_addChar_eq_trace
import Theorems.hex_95.hex_02.Thm_DiscreteGroups_sglob_DzType_coe_resW
import Theorems.hex_07.hex_4a.Thm_DiscreteGroups_sglob_DzType_eps_ind_step
import Theorems.hex_a3.hex_85.Thm_DiscreteGroups_sglob_DzType_exists_H_eigen
import Theorems.hex_49.hex_69.Thm_DiscreteGroups_sglob_DzType_exists_addChar
import Theorems.hex_d9.hex_3f.Thm_DiscreteGroups_sglob_DzType_exists_eigenChar
import Theorems.hex_4a.hex_25.Thm_DiscreteGroups_sglob_DzType_g_not_mem_sq
import Theorems.hex_36.hex_98.Thm_DiscreteGroups_sglob_DzType_gal_unit_compat
import Theorems.hex_fd.hex_a8.Thm_DiscreteGroups_sglob_DzType_gs_scaled
import Theorems.hex_20.hex_40.Thm_DiscreteGroups_sglob_DzType_hasExponent_one_of_res
import Theorems.hex_cc.hex_0c.Thm_DiscreteGroups_sglob_DzType_index_degDvd
import Theorems.hex_2d.hex_3d.Thm_DiscreteGroups_sglob_DzType_isTotallyComplex_of_algebra
import Theorems.hex_35.hex_58.Thm_DiscreteGroups_sglob_DzType_liftsChar_pow
import Theorems.hex_e3.hex_f6.Thm_DiscreteGroups_sglob_DzType_lpOfChar_congr
import Theorems.hex_7a.hex_d6.Thm_DiscreteGroups_sglob_DzType_lpTwist_lpTwist
import Theorems.hex_c8.hex_1e.Thm_DiscreteGroups_sglob_DzType_mem_degDvd
import Theorems.hex_59.hex_05.Thm_DiscreteGroups_sglob_DzType_normV_eq_of_padic
import Theorems.hex_49.hex_99.Thm_DiscreteGroups_sglob_DzType_regular_mul_nm_ne_one
import Theorems.hex_5c.hex_5d.Thm_DiscreteGroups_sglob_DzType_regular_ne_one
import Theorems.hex_53.hex_dc.Thm_DiscreteGroups_sglob_DzType_tate_exp_one
import Theorems.hex_24.hex_b9.Thm_DiscreteGroups_sglob_DzType_unram_place
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_21.hex_72.Thm_GlobalTheory_DecFrobPow_exists_place
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_ae.hex_90.Thm_GlobalTheory_EllipticCM_torsionIncl_mk
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_LGrp_unrChar_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_66.hex_cd.Thm_GlobalTheory_LocLanglands_EpsUnique_exists_addChar
import Theorems.hex_eb.hex_23.Thm_GlobalTheory_LocLanglands_EpsUnique_exists_place
import Theorems.hex_ae.hex_96.Thm_GlobalTheory_LocLanglands_EpsUnique_index_eq_finrank
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_a1.hex_68.Thm_GlobalTheory_LocLanglands_resCard_eq_normV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_a7.hex_e7.Thm_GlobalTheory_SerSys_LabParam_char
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply
import Theorems.hex_4c.hex_de.Thm_GlobalTheory_T_exists_localExtension_of_finiteIndex_weilSubgroup
import Theorems.hex_c7.hex_f7.Thm_GlobalTheory_T_weil_group_restriction
import Theorems.hex_22.hex_9d.Thm_GlobalTheory_WDTransport_pull_N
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
import Theorems.hex_34.hex_59.Thm_GlobalTheory_WeilRestrict_resG_apply
import Theorems.hex_4a.hex_04.Thm_GlobalTheory_WeilTransport_conjAlg_apply
import Theorems.hex_d3.hex_08.Thm_GlobalTheory_WeilTransport_conj_apply
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
import Theorems.hex_36.hex_c4.Thm_P2M_GlobalTheory_WDTransport_pull___d8e1d9ecf0ce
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.coe_resW
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.EllipticCM.torsionIncl_mk
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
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
attribute [local simp] GlobalTheory.WDTransport.pull_N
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
attribute [local simp] GlobalTheory.WeilRestrict.resG_apply
attribute [local simp] GlobalTheory.WeilTransport.conjAlg_apply
attribute [local simp] GlobalTheory.WeilTransport.conj_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
attribute [local simp] P2M_GlobalTheory_WDTransport_pull___d8e1d9ecf0ce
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel GlobalTheory.SmGL GlobalTheory.Whittaker
set_option linter.all false
set_option maxHeartbeats 4000000
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hQ : ResIso) (hA : ArtExists) (hTR : TameRec) {E E' Ω : Type} [Field E] [NumberField E]
    [IsTotallyComplex E] [Field E'] [NumberField E'] [Field Ω] [Algebra E E'] [Algebra E Ω] [Algebra E' Ω]
    [IsScalarTower E E' Ω] [IsAlgClosure E Ω] [IsAlgClosure E' Ω] (g : ℕ) [Fact g.Prime]
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w')
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i) (n : ℕ) (hn2 : 2 ≤ n)
    (hg : ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2) (hN : normV w' = g ^ n)
    (a' : Weil h' →* (w'.adicCompletion E')ˣ) (ha' : IsLocalArtin h' a')
    (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K) (hr : Function.Surjective red)
    (hk : RingHom.ker red = w'.asIdeal)
    (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (ε : EpsFamily A) (hε : IsDeligneEps ε)
    (ψ₀ : AddChar (ZMod g) Circle) (h₀ : ψ₀ ≠ 1) (ψ : AddChar (w.adicCompletion E) Circle) (hψc : Continuous ψ)
    (hψ1 : ψ ≠ 1) (y : WD h) (hirr : IsIrrWD y) (htame : IsTameWD y) (hdim : y.lpDim = n)
    (ξ : Kˣ →* ℂˣ) (hξ : GlobalTheory.Published.IsRegularChar g n ξ)
    (hξf : ∀ (t : Ine (F := E') A) (x : 𝓞 E') (z : Kˣ), red x = z →
        Valued.v ((a' (ineIncl h' t) : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x : E')) < 1 →
        y.inePol (AlgEquiv.restrictScalars E (t : G E' Ω)) =
          ∏ j ∈ Finset.range n, (X - C ((ξ (z ^ g ^ j) : ℂˣ) : ℂ)))
    (χ₀ : (ZMod g)ˣ →* ℂˣ) (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) (hlc : LiftsChar i χ₀ χ)
    (c : ℂˣ) :
    ∃ r : ℕ, 0 < r ∧
      ((ε E w h ψ ((y.lpTwist (χ.comp a) (ha.smooth hχ)).lpTwist (unrChar h c) (isSmooth_unrChar h c)) : ℂ) *
        gs ψ₀ ξ⁻¹) ^ r =
      ((ε E w h ψ (y.lpTwist (unrChar h c) (isSmooth_unrChar h c)) : ℂ) * gs ψ₀ (ξ * nmChar K χ₀)⁻¹) ^ r := by
  classical
  have hn : 0 < n := by omega
  have hq : normV w = g := normV_eq_of_padic w g i hi
  have hgw2 : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2 := g_not_mem_sq w g i hi
  have hcardK : Nat.card K = g ^ n := by
    have e : (𝓞 E' ⧸ w'.asIdeal) ≃+* K :=
      (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hr)
    rw [← hN, normV, Nat.card_congr e.toEquiv]
  haveI : Finite K := Nat.finite_of_card_ne_zero (by rw [hcardK]; exact (pow_pos (Fact.out : g.Prime).pos n).ne')
  haveI : IsTotallyComplex E' := isTotallyComplex_of_algebra (E := E) (L := E')

  set μ := unrChar h c with hμdef
  have hμ : IsSmooth μ := isSmooth_unrChar h c
  set χ' := χ.comp a with hχ'def
  have hχ' : IsSmooth χ' := ha.smooth hχ
  have hν₂ : IsSmooth (χ' * μ) := IsSmooth.of_le₂ hχ' hμ fun σ h1 h2 => by simp [h1, h2]
  rw [lpTwist_lpTwist y χ' μ hχ' hμ hν₂]

  obtain ⟨m, b, hyb, hbirr⟩ := hirr
  obtain ⟨m2, b2, hyb2, htame2⟩ := htame
  have hiso : b2.Iso b := WD.mk_eq_mk.mp (hyb2.trans hyb.symm)
  have htame_b : ∀ σ : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) → b.ρ σ = 1 :=
    fun σ hσ => hiso.ρ_eq_one (htame2 σ hσ)
  have hm : finrank ℂ (Fin m → ℂ) = n := by rw [← hdim, ← hyb, WD.lpDim_mk]
  have hmn : m = n := by simpa using hm
  subst hyb
  obtain ⟨v₀, χH, hv₀, hH, hIne, hsp⟩ := exists_H_eigen g A w h w' h' i hi n hn hg hN a' ha' K red hr hk m b hbirr
    htame_b hm ξ hξf

  set H := degDvd h n with hHdef
  have hHidx : H.index = n := index_degDvd hn
  haveI hFI : H.FiniteIndex := ⟨by rw [hHidx]; exact hn.ne'⟩
  have hHo : IsOpen {σ : Ine (F := E) A | ineIncl h σ ∈ H} := by
    convert isOpen_univ
    ext σ
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [mem_degDvd, deg_ineIncl]
    exact dvd_zero _
  obtain ⟨L, hfin, hL, hHL⟩ := GlobalTheory.T.exists_localExtension_of_finiteIndex_weilSubgroup E Ω A w h H hFI hHo
  haveI : NumberField L := NumberField.of_module_finite E L
  haveI : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed E, Algebra.IsAlgebraic.tower_top (K := E) L⟩
  haveI : IsTotallyComplex L := isTotallyComplex_of_algebra (E := E) (L := L)
  obtain ⟨v, hv⟩ := EpsUnique.exists_place h L
  obtain ⟨ψL, hcL, h1L, hψL⟩ := EpsUnique.exists_addChar L hv hL hψc hψ1
  obtain ⟨r, hrr, hrs⟩ := GlobalTheory.T.weil_group_restriction E L Ω A w v h hv
  have hnL : n = Module.finrank E L := hHidx.symm.trans (EpsUnique.index_eq_finrank E L Ω A w h hL H hHL)
  have hrH : ∀ σ, (n : ℤ) ∣ deg (r σ) := fun σ =>
    (hHL _).2 fun x => by rw [hrr]; exact (σ : G L Ω).commutes x
  have hIfix : ∀ σ ∈ Ine (F := E) A, ∀ x : L, (σ : G E Ω) (algebraMap L Ω x) = algebraMap L Ω x := by
    intro σ hσ x
    have h1 : ineIncl h ⟨σ, hσ⟩ ∈ H := by rw [mem_degDvd, deg_ineIncl]; exact dvd_zero _
    exact (hHL _).1 h1 x
  obtain ⟨hgv, hgv2, hvN⟩ := unram_place g A w h v hv hL hIfix hgw2 hq
  rw [← hnL] at hvN

  obtain ⟨ξL₀, hξL₀⟩ := exists_eigenChar b.ρ r hv₀ (fun σ => ⟨χH (r σ), hH _ (hrH σ)⟩)
  have hξLv : ∀ σ, ((ξL₀ σ : ℂˣ) : ℂ) = χH (r σ) := fun σ =>
    DzCliff.eig_unique hv₀ (hξL₀ σ) (hH _ (hrH σ))
  obtain ⟨hs₁, hs₂, hind⟩ := eps_ind_step h hv hL hε hψc hψ1 hcL hψL r hrr hrs (hmn.trans hnL) b v₀ hsp ξL₀ hξL₀
    μ (χ' * μ) hμ hν₂

  obtain ⟨aL, haL⟩ := hA L Ω A v hv
  obtain ⟨ζ₁, hζ₁, hζ₁e⟩ := haL.factor (ξL₀ * μ.comp r) hs₁
  obtain ⟨ζ₂, hζ₂, hζ₂e⟩ := haL.factor (ξL₀ * (χ' * μ).comp r) hs₂
  have T₁ := hε.char L v hv ψL hcL h1L aL haL ζ₁ hζ₁
  have T₂ := hε.char L v hv ψL hcL h1L aL haL ζ₂ hζ₂
  rw [← lpOfChar_congr hv hζ₁e hs₁] at T₁
  rw [← lpOfChar_congr hv hζ₂e hs₂] at T₂
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (k := Ω) ((g : ℕ) : Ω)
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (Fact.out : g.Prime).one_lt))
  obtain ⟨κ, hκ⟩ := hQ L E' Ω g n A v hv w' h' hvN hN K red hr hk
  obtain ⟨cL, ψb, hψb, htate⟩ := tate_exp_one (k := v.adicCompletion L) ψL hcL h1L

  set ζb₁ : 𝓀[v.adicCompletion L]ˣ →* ℂˣ := ξ.comp (Units.map (κ : 𝓀[v.adicCompletion L] →* K)) with hζb₁
  set ζb₂ : 𝓀[v.adicCompletion L]ˣ →* ℂˣ := (ξ * nmChar K χ₀).comp (Units.map (κ : 𝓀[v.adicCompletion L] →* K))
    with hζb₂
  have hκs : Function.Surjective (Units.map (κ : 𝓀[v.adicCompletion L] →* K)) := fun z =>
    ⟨Units.map (κ.symm : K →* 𝓀[v.adicCompletion L]) z, Units.ext (by simp)⟩
  have hζb₁1 : ζb₁ ≠ 1 := by
    intro h1
    apply regular_ne_one hn2 hξ
    ext z
    obtain ⟨z', rfl⟩ := hκs z
    have := congrArg (fun f : 𝓀[v.adicCompletion L]ˣ →* ℂˣ => ((f z' : ℂˣ) : ℂ)) h1
    simpa [hζb₁] using this
  have hζb₂1 : ζb₂ ≠ 1 := by
    intro h1
    apply regular_mul_nm_ne_one hn2 hξ χ₀
    ext z
    obtain ⟨z', rfl⟩ := hκs z
    have := congrArg (fun f : 𝓀[v.adicCompletion L]ˣ →* ℂˣ => ((f z' : ℂˣ) : ℂ)) h1
    simpa [hζb₂] using this
  have hcomp := fun x => gal_unit_compat hTR g n hn A w h w' h' v hv i hi hg hN hgv hgv2 hvN a ha a' ha' aL haL K red hr hk
    π hπ r hrr κ hκ χ₀ χ hlc x
  have hμr : ∀ t : Ine (F := E') A, μ (ineIncl h (resI t)) = 1 := fun t => by
    rw [hμdef, GlobalTheory.WeilDeligne.unrChar_apply, deg_ineIncl, zpow_zero]
  have hξr : ∀ (t : Ine (F := L) A) (t' : Ine (F := E') A) (x' : 𝓞 E') (hx0 : red x' ≠ 0),
      r (ineIncl hv t) = ineIncl h (resI t') →
      Valued.v ((a' (ineIncl h' t') : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x' : E')) < 1 →
      ξL₀ (ineIncl hv t) = ξ (Units.mk0 (red x') hx0) := by
    intro t t' x' hx0 hrt hx'
    apply Units.ext
    rw [hξLv, hrt]
    exact hIne t' x' _ rfl hx'
  have hc₁ : ∀ x : 𝒪[v.adicCompletion L]ˣ,
      ζ₁ (Units.map (algebraMap 𝒪[v.adicCompletion L] (v.adicCompletion L) :
        𝒪[v.adicCompletion L] →* v.adicCompletion L) x) =
      ζb₁ (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion L] :
        𝒪[v.adicCompletion L] →* 𝓀[v.adicCompletion L]) x) := by
    intro x
    obtain ⟨t, t', x', hx0, hat, hrt, hx', hκz, -⟩ := hcomp x
    rw [← hat, ← MonoidHom.comp_apply, ← hζ₁e, hζb₁, MonoidHom.comp_apply, hκz, MonoidHom.mul_apply,
      MonoidHom.comp_apply, hrt, hμr, mul_one, hξr t t' x' hx0 hrt hx']
  have hc₂ : ∀ x : 𝒪[v.adicCompletion L]ˣ,
      ζ₂ (Units.map (algebraMap 𝒪[v.adicCompletion L] (v.adicCompletion L) :
        𝒪[v.adicCompletion L] →* v.adicCompletion L) x) =
      ζb₂ (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion L] :
        𝒪[v.adicCompletion L] →* 𝓀[v.adicCompletion L]) x) := by
    intro x
    obtain ⟨t, t', x', hx0, hat, hrt, hx', hκz, hχz⟩ := hcomp x
    rw [← hat, ← MonoidHom.comp_apply, ← hζ₂e, hζb₂, MonoidHom.comp_apply, hκz, MonoidHom.mul_apply,
      MonoidHom.comp_apply, MonoidHom.mul_apply, hχ'def, MonoidHom.comp_apply, hχz, hrt, hμr, mul_one,
      hξr t t' x' hx0 hrt hx', MonoidHom.mul_apply]
    rfl
  have hE₁ := htate ζ₁ ζb₁ (hasExponent_one_of_res ζ₁ ζb₁ hc₁ hζb₁1) hc₁ _ T₁
  have hE₂ := htate ζ₂ ζb₂ (hasExponent_one_of_res ζ₂ ζb₂ hc₂ hζb₂1) hc₂ _ T₂

  let ψK : AddChar K Circle := ψb.compAddMonoidHom (κ.symm : K ≃+* 𝓀[v.adicCompletion L]).toAddMonoidHom
  obtain ⟨β, hβ⟩ := addChar_eq_trace ψ₀ h₀ ψK
  have hψbK : ∀ z : 𝓀[v.adicCompletion L], ψb z = ψ₀ (Algebra.trace (ZMod g) K (β * κ z)) := fun z => by
    rw [← hβ]; simp [ψK]
  have hβ0 : β ≠ 0 := by
    intro h0
    apply hψb
    ext z
    rw [hψbK, h0, zero_mul, map_zero, AddChar.map_zero_eq_one]
    rfl
  set β' : Kˣ := Units.mk0 β hβ0 with hβ'
  have key : ∀ η : Kˣ →* ℂˣ, ∑ᶠ z : 𝓀[v.adicCompletion L]ˣ,
      ((((η.comp (Units.map (κ : 𝓀[v.adicCompletion L] →* K))) z)⁻¹ : ℂˣ) : ℂ) * (ψb (z : 𝓀[v.adicCompletion L]) : ℂ) =
      (η β' : ℂ) * gs ψ₀ η⁻¹ := by
    intro η
    let e : 𝓀[v.adicCompletion L]ˣ ≃ Kˣ := (Units.mapEquiv (κ : 𝓀[v.adicCompletion L] ≃* K)).toEquiv
    have hfe := finsum_comp_equiv e (f := fun z' : Kˣ => (((η z')⁻¹ : ℂˣ) : ℂ) *
      (ψ₀ (Algebra.trace (ZMod g) K ((β' : K) * (z' : K))) : ℂ))
    refine (finsum_congr fun z => ?_).trans (hfe.trans (gs_scaled ψ₀ η β'))
    have he : e z = Units.map (κ : 𝓀[v.adicCompletion L] →* K) z := rfl
    simp only [MonoidHom.comp_apply, he, hψbK, hβ', Units.val_mk0, Units.coe_map, MonoidHom.coe_coe]
  have hS₁ : ∑ᶠ z : 𝓀[v.adicCompletion L]ˣ, (((ζb₁ z)⁻¹ : ℂˣ) : ℂ) * (ψb (z : 𝓀[v.adicCompletion L]) : ℂ) =
      (ξ β' : ℂ) * gs ψ₀ ξ⁻¹ := by rw [hζb₁]; exact key ξ
  have hS₂ : ∑ᶠ z : 𝓀[v.adicCompletion L]ˣ, (((ζb₂ z)⁻¹ : ℂˣ) : ℂ) * (ψb (z : 𝓀[v.adicCompletion L]) : ℂ) =
      ((ξ * nmChar K χ₀) β' : ℂ) * gs ψ₀ (ξ * nmChar K χ₀)⁻¹ := by rw [hζb₂]; exact key (ξ * nmChar K χ₀)
  rw [hS₁] at hE₁
  rw [hS₂] at hE₂

  obtain ⟨σc, hσc⟩ := haL.surj cL
  have hz1 : ζ₁ cL = ξL₀ σc * μ (r σc) := by
    rw [← hσc, ← MonoidHom.comp_apply, ← hζ₁e, MonoidHom.mul_apply, MonoidHom.comp_apply]
  have hz2 : ζ₂ cL = ζ₁ cL * χ' (r σc) := by
    rw [hz1, ← hσc, ← MonoidHom.comp_apply, ← hζ₂e, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.mul_apply]
    rw [mul_comm (χ' (r σc)) (μ (r σc)), mul_assoc]

  have hind' := congrArg (fun u : ℂˣ => (u : ℂ)) hind
  simp only [Units.val_mul] at hind'
  rw [hE₁, hE₂] at hind'
  rw [WD.lpTwist_mk, WD.lpTwist_mk]
  set Q := (resCard (v.adicCompletion L) : ℂ) ^ (-(1 : ℂ) / 2) with hQdef
  have hQ0 : Q ≠ 0 := by
    rw [hQdef, Ne, Complex.cpow_eq_zero_iff, not_and_or]
    left
    rw [resCard_eq_normV v, hvN]
    exact_mod_cast (pow_pos (Fact.out : g.Prime).pos n).ne'
  have hz2' : ((ζ₂ cL : ℂˣ) : ℂ) = ((ζ₁ cL : ℂˣ) : ℂ) * ((χ' (r σc) : ℂˣ) : ℂ) := by rw [hz2, Units.val_mul]
  have hη2 : (((ξ * nmChar K χ₀) β' : ℂˣ) : ℂ) = ((ξ β' : ℂˣ) : ℂ) * ((nmChar K χ₀ β' : ℂˣ) : ℂ) := by
    rw [MonoidHom.mul_apply, Units.val_mul]
  simp only [Units.val_inv_eq_inv_val] at hind'
  rw [hz2', hη2] at hind'
  have hz10 : ((ζ₁ cL : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hca0 : ((χ' (r σc) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hxb0 : ((ξ β' : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  have hρ0 := liftsChar_pow i hi χ₀ χ hlc (a (r σc))
  have hnb : (nmChar K χ₀ β') ^ (g - 1) = 1 := by
    rw [nmChar, MonoidHom.comp_apply, ← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
  generalize (ε E w h ψ (WD.mk (b.twist μ hμ)) : ℂ) = A1 at hind' ⊢
  generalize (ε E w h ψ (WD.mk (b.twist (χ' * μ) hν₂)) : ℂ) = A2 at hind' ⊢
  generalize gs ψ₀ ξ⁻¹ = G1 at hind' ⊢
  generalize gs ψ₀ (ξ * nmChar K χ₀)⁻¹ = G2 at hind' ⊢
  have hca1 : ((χ' (r σc) : ℂˣ) : ℂ) ^ (g - 1) = 1 := by
    have := congrArg (fun u : ℂˣ => (u : ℂ)) hρ0
    simpa [hχ'def, Units.val_pow_eq_pow_val] using this
  have hnb1 : ((nmChar K χ₀ β' : ℂˣ) : ℂ) ^ (g - 1) = 1 := by
    have := congrArg (fun u : ℂˣ => (u : ℂ)) hnb
    simpa [Units.val_pow_eq_pow_val] using this
  generalize ((ζ₁ cL : ℂˣ) : ℂ) = z1 at hind' hz10
  generalize ((χ' (r σc) : ℂˣ) : ℂ) = ca at hind' hca0 hca1
  generalize ((ξ β' : ℂˣ) : ℂ) = xb at hind' hxb0
  generalize ((nmChar K χ₀ β' : ℂˣ) : ℂ) = nb at hind' hnb1
  have hQ' : Q * z1⁻¹ * xb ≠ 0 := mul_ne_zero (mul_ne_zero hQ0 (inv_ne_zero hz10)) hxb0
  have e3 : A2 * (Q * z1⁻¹ * (xb * G1)) = (Q * z1⁻¹ * xb) * (A2 * G1) := by ring
  have e4 : A1 * (Q * (z1 * ca)⁻¹ * (xb * nb * G2)) = (Q * z1⁻¹ * xb) * (ca⁻¹ * nb * (A1 * G2)) := by
    rw [mul_inv]; ring
  rw [e3, e4] at hind'
  have keyr : A2 * G1 = ca⁻¹ * nb * (A1 * G2) := (mul_left_cancel₀ hQ' hind').symm
  have hg2 : 2 ≤ g := (Fact.out : g.Prime).two_le
  refine ⟨g - 1, by omega, ?_⟩
  have hρ : (ca⁻¹ * nb) ^ (g - 1) = 1 := by
    rw [mul_pow, inv_pow, hca1, hnb1, inv_one, one_mul]
  rw [keyr, mul_pow, hρ, one_mul]
end DiscreteGroups.sglob.DzType
