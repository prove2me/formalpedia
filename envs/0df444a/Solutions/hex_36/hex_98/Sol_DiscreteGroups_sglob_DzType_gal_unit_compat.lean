-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.gal_unit_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:13:59.077991+00:00
-- url     : https://prove2.me/submissions/fb06b077-2c21-4d04-a00b-5e55e66e747d

import Mathlib
import Definitions.hex_9a.hex_d6.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalTR
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_9b.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalFin
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_01.hex_04.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousResI
import Definitions.hex_1b.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalW
import Definitions.hex_71.hex_02.Def_Development_DiscreteGroups_GlobalIrreducibility_GalUnitCompat
import Theorems.hex_be.hex_a8.Thm_DiscreteGroups_sglob_DzIso_norm_le_iff
import Theorems.hex_39.hex_2b.Thm_DiscreteGroups_sglob_DzIso_norm_lt_iff
import Theorems.hex_bd.hex_14.Thm_DiscreteGroups_sglob_DzType_algebraMap_norm_eq_pow
import Theorems.hex_95.hex_02.Thm_DiscreteGroups_sglob_DzType_coe_resW
import Theorems.hex_c2.hex_d2.Thm_DiscreteGroups_sglob_DzType_exists_ine_of_v_eq_one
import Theorems.hex_c5.hex_9a.Thm_DiscreteGroups_sglob_DzType_exists_int_approx_compl
import Theorems.hex_4a.hex_25.Thm_DiscreteGroups_sglob_DzType_g_not_mem_sq
import Theorems.hex_72.hex_22.Thm_DiscreteGroups_sglob_DzType_ine_lift
import Theorems.hex_26.hex_fb.Thm_DiscreteGroups_sglob_DzType_natCast_mem_of_normV
import Theorems.hex_59.hex_05.Thm_DiscreteGroups_sglob_DzType_normV_eq_of_padic
import Theorems.hex_9d.hex_44.Thm_DiscreteGroups_sglob_DzType_red_ne_zero_of_approx
import Theorems.hex_16.hex_21.Thm_DiscreteGroups_sglob_DzType_tr_base
import Theorems.hex_e8.hex_eb.Thm_DiscreteGroups_sglob_DzType_tr_match
import Theorems.hex_73.hex_de.Thm_DiscreteGroups_sglob_DzType_val_artin_ine
import Theorems.hex_3c.hex_1a.Thm_DiscreteGroups_sglob_DzType_val_eq_one_iff
import Theorems.hex_e5.hex_09.Thm_DiscreteGroups_sglob_DzType_val_lt_one_of_norm_lt_one
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
  GlobalTheory.PRep GlobalTheory.SplitWeil Module ValuativeRel
set_option linter.all false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (hTR : TameRec) {E E' L Ω : Type} [Field E] [NumberField E] [IsTotallyComplex E]
    [Field E'] [NumberField E'] [IsTotallyComplex E'] [Field L] [NumberField L] [IsTotallyComplex L] [Field Ω]
    [Algebra E E'] [Algebra E Ω] [Algebra E' Ω] [IsScalarTower E E' Ω] [Algebra L Ω]
    [IsAlgClosure E Ω] [IsAlgClosure E' Ω] [IsAlgClosure L Ω] (g : ℕ) [Fact g.Prime] (n : ℕ) (hn : 0 < n)
    (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
    (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A w') (v : HeightOneSpectrum (𝓞 L)) (hv : IsPlaceOver A v)
    (i : ℚ_[g] ≃+* w.adicCompletion E) (hi : Continuous i)
    (hg : ((g : ℕ) : 𝓞 E') ∉ w'.asIdeal ^ 2) (hN : normV w' = g ^ n)
    (hgv : ((g : ℕ) : 𝓞 L) ∈ v.asIdeal) (hgv2 : ((g : ℕ) : 𝓞 L) ∉ v.asIdeal ^ 2) (hvN : normV v = g ^ n)
    (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a)
    (a' : Weil h' →* (w'.adicCompletion E')ˣ) (ha' : IsLocalArtin h' a')
    (aL : Weil hv →* (v.adicCompletion L)ˣ) (haL : IsLocalArtin hv aL)
    (K : Type) [Field K] [Algebra (ZMod g) K] (red : 𝓞 E' →+* K) (hr : Function.Surjective red)
    (hk : RingHom.ker red = w'.asIdeal)
    (π : Ω) (hπ : π ^ (g ^ n - 1) = (g : Ω))
    (r : Weil hv →* Weil h) (hrr : ∀ (σ : Weil hv) (z : Ω), (r σ : G E Ω) z = (σ : G L Ω) z)
    (κ : 𝓀[v.adicCompletion L] ≃+* K)
    (hκ : ∀ (u : 𝒪[v.adicCompletion L]) (y : 𝓞 L) (x : 𝓞 E'),
      Valued.v ((u : v.adicCompletion L) - algebraMap L (v.adicCompletion L) (y : L)) < 1 →
      A.valuation (algebraMap L Ω (y : L) - algebraMap E' Ω (x : E')) < 1 →
      κ (IsLocalRing.residue 𝒪[v.adicCompletion L] u) = red x)
    (χ₀ : (ZMod g)ˣ →* ℂˣ) (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hlc : LiftsChar i χ₀ χ)
    (x : 𝒪[v.adicCompletion L]ˣ) :
    ∃ (t : Ine (F := L) A) (t' : Ine (F := E') A) (x' : 𝓞 E') (hx0 : red x' ≠ 0),
      aL (ineIncl hv t) = Units.map (algebraMap 𝒪[v.adicCompletion L] (v.adicCompletion L) :
        𝒪[v.adicCompletion L] →* v.adicCompletion L) x ∧
      r (ineIncl hv t) = ineIncl h (resI t') ∧
      Valued.v ((a' (ineIncl h' t') : w'.adicCompletion E') - algebraMap E' (w'.adicCompletion E') (x' : E')) < 1 ∧
      Units.map (κ : 𝓀[v.adicCompletion L] →* K)
        (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion L] : 𝒪[v.adicCompletion L] →* 𝓀[v.adicCompletion L]) x) =
        Units.mk0 (red x') hx0 ∧
      χ (a (r (ineIncl hv t))) = χ₀ (Units.map (Algebra.norm (ZMod g) : K →* ZMod g) (Units.mk0 (red x') hx0)) := by
  classical
  set k := v.adicCompletion L
  have hq : normV w = g := normV_eq_of_padic w g i hi
  have hgw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal := natCast_mem_of_normV w g 1 one_pos (by rw [hq, pow_one])
  have hgw2 : ((g : ℕ) : 𝓞 E) ∉ w.asIdeal ^ 2 := g_not_mem_sq w g i hi
  have hgw' : ((g : ℕ) : 𝓞 E') ∈ w'.asIdeal := natCast_mem_of_normV w' g n hn hN
  have hcardK : Nat.card K = g ^ n := by
    have e : (𝓞 E' ⧸ w'.asIdeal) ≃+* K :=
      (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hr)
    rw [← hN, normV, Nat.card_congr e.toEquiv]

  set u : kˣ := Units.map (algebraMap 𝒪[k] k : 𝒪[k] →* k) x with hu
  have hu1 : Valued.v (u : k) = 1 := by
    have h1 : valuation k ((x : 𝒪[k]) : k) = 1 :=
      ((Valuation.integer.integers (valuation k)).isUnit_iff_valuation_eq_one).mp x.isUnit
    exact (val_eq_one_iff (u : k)).mp h1
  obtain ⟨t, ht⟩ := exists_ine_of_v_eq_one haL u hu1
  set s := r (ineIncl hv t) with hs
  have hsI : (s : G E Ω) ∈ Ine (F := E) A :=
    ⟨Weil_le_Dec h s.2, fun z hz => by rw [hs, hrr]; exact t.2.2 z hz⟩
  obtain ⟨t'0, ht'0, hres⟩ := ine_lift g A w h w' h' n hn hg hN (s : G E Ω) hsI
  let t' : Ine (F := E') A := ⟨t'0, ht'0⟩
  have htt : ∀ z : Ω, (t : G L Ω) z = (t' : G E' Ω) z := fun z => by
    have e1 := hrr (ineIncl hv t) z
    have e2 : (r (ineIncl hv t) : G E Ω) z = t'0 z := by
      show (s : G E Ω) z = t'0 z
      rw [← hres]; rfl
    exact e1.symm.trans e2
  have hrt : r (ineIncl hv t) = ineIncl h (resI t') := Subtype.ext (by
    show (s : G E Ω) = AlgEquiv.restrictScalars E t'0
    exact hres.symm)
  obtain ⟨x', hx'⟩ := exists_int_approx_compl w' _ (val_artin_ine ha' t').le
  have hx0 : red x' ≠ 0 := red_ne_zero_of_approx ha' hk hx'
  refine ⟨t, t', x', hx0, ht, hrt, hx', ?_, ?_⟩
  · obtain ⟨yL, hyL⟩ := exists_int_approx_compl v ((aL (ineIncl hv t) : kˣ) : k) (by rw [ht, hu1])
    have hm := tr_match hTR g n A v hv w' h' hgv hgv2 hgw' hg hvN hN aL haL a' ha' π hπ t t' htt yL hyL x' hx'
    have hyL' : Valued.v (((x : 𝒪[k]) : k) - algebraMap L k (yL : L)) < 1 := by
      have e : ((x : 𝒪[k]) : k) = ((aL (ineIncl hv t) : kˣ) : k) := by rw [ht]; rfl
      rw [e]; exact hyL
    exact Units.ext (hκ (x : 𝒪[k]) yL x' hyL' hm)
  ·
    let sI : Ine (F := E) A := ⟨s, hsI⟩
    have hsi : s = ineIncl h sI := Subtype.ext rfl
    have hva : Valued.v ((a s : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := by
      rw [hsi]; exact val_artin_ine ha sI
    set xq := i.symm ((a s : (w.adicCompletion E)ˣ) : w.adicCompletion E) with hxq
    have hixq : i xq = ((a s : (w.adicCompletion E)ˣ) : w.adicCompletion E) := by
      rw [hxq, RingEquiv.apply_symm_apply]
    have hnorm1 : ‖xq‖ = 1 := by
      have h1 : ‖i xq‖ ≤ 1 := by rw [hixq, Valued.toNormedField.norm_le_one_iff, hva]
      have h2 : ¬ ‖i xq‖ < 1 := by rw [hixq, Valued.toNormedField.norm_lt_one_iff, hva]; exact lt_irrefl _
      rw [DiscreteGroups.sglob.DzIso.norm_le_iff i hi] at h1
      rw [DiscreteGroups.sglob.DzIso.norm_lt_iff i hi] at h2
      exact le_antisymm h1 (not_lt.mp h2)
    set uq : ℤ_[g]ˣ := PadicInt.mkUnits hnorm1 with huq
    have huqv : ((uq : ℤ_[g]) : ℚ_[g]) = xq := PadicInt.mkUnits_eq hnorm1
    have hχs : χ (a s) = χ₀ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom uq) :=
      hlc.1 uq (a s) (by rw [huqv, hixq])
    set a₀ : ℕ := (PadicInt.toZMod ((uq : ℤ_[g]))).val with ha₀
    have happ : Valued.v (((a (ineIncl h sI)) : w.adicCompletion E) -
        algebraMap E (w.adicCompletion E) (((a₀ : 𝓞 E)) : E)) < 1 := by
      have hmem : (uq : ℤ_[g]) - (a₀ : ℤ_[g]) ∈ IsLocalRing.maximalIdeal ℤ_[g] := by
        rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ha₀, ZMod.natCast_zmod_val, sub_self]
      have h5 : ‖xq - (a₀ : ℚ_[g])‖ < 1 := by
        have h := (PadicInt.mem_nonunits).mp hmem
        rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast, huqv] at h
        exact h
      have h6 := val_lt_one_of_norm_lt_one w g i hi _ h5
      rw [map_sub, hixq, map_natCast] at h6
      rw [← hsi, show algebraMap E (w.adicCompletion E) (((a₀ : 𝓞 E)) : E) = (a₀ : w.adicCompletion E) by simp]
      exact h6
    have htt' : ∀ z : Ω, (sI : G E Ω) z = (t' : G E' Ω) z := fun z => by
      show (s : G E Ω) z = t'0 z
      rw [← hres]; rfl
    have hb := tr_base hTR g n hn A w h w' h' hgw hgw2 hgw' hg hq hN a ha a' ha' π hπ sI t' htt' (a₀ : 𝓞 E) happ x' hx'
    set e := (g ^ n - 1) / (g - 1) with he
    have hmem' : ((a₀ : 𝓞 E') - x' ^ e) ∈ w'.asIdeal := by
      rw [← h']
      have e1 : algebraMap E' Ω ((((a₀ : 𝓞 E') - x' ^ e : 𝓞 E')) : E') =
          algebraMap E Ω (((a₀ : 𝓞 E)) : E) - algebraMap E' Ω (x' : E') ^ e := by
        rw [show ((((a₀ : 𝓞 E') - x' ^ e : 𝓞 E')) : E') = (a₀ : E') - (x' : E') ^ e by push_cast; ring,
          map_sub, map_pow, map_natCast, show (((a₀ : 𝓞 E)) : E) = (a₀ : E) by push_cast; rfl, map_natCast]
      rw [e1]; exact hb
    have hred : ((a₀ : K)) = red x' ^ e := by
      have h7 : red ((a₀ : 𝓞 E') - x' ^ e) = 0 := by rw [← RingHom.mem_ker, hk]; exact hmem'
      rw [map_sub, map_pow, map_natCast, sub_eq_zero] at h7
      exact h7
    have hnm := algebraMap_norm_eq_pow hcardK (red x')
    have hinj : Function.Injective (algebraMap (ZMod g) K) := (algebraMap (ZMod g) K).injective
    have hnorm : Algebra.norm (ZMod g) (red x') = PadicInt.toZMod (uq : ℤ_[g]) := by
      apply hinj
      rw [hnm, ← he, ← hred, ← ZMod.natCast_zmod_val (PadicInt.toZMod (uq : ℤ_[g])), map_natCast, ← ha₀]
    rw [hχs]
    congr 1
    exact Units.ext (by simp [hnorm])
end DiscreteGroups.sglob.DzType
