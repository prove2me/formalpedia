-- Prove2me | solution 1 for UpperTheory.V.Ws.Tw.quadFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:37:16.476495+00:00
-- url     : https://prove2.me/submissions/9fa10bed-6831-40f2-934c-c0e892e21c80

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2b.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusDensity_QuadFacts
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_db.hex_d7.Thm_GlobalTheory_MemLoc_CrisMap_bound
import Theorems.hex_5a.hex_b9.Thm_GlobalTheory_MemLoc_TateTwist_bound
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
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
import Theorems.hex_97.hex_48.Thm_UnitOfRootAlt_Bridge_CrisLoc_unitOfRootSeries_bound
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_39.hex_b6.Thm_UpperTheory_V_Base_places
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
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
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem exists_conj (K : Type) [Field K] [NumberField K] (h : Module.finrank ℚ K = 2) :
    ∃ t : K ≃ₐ[ℚ] K, t ≠ 1 ∧ (∀ s : K ≃ₐ[ℚ] K, s ≠ 1 → s = t) ∧
      ∀ x : 𝓞 K, x * RingOfIntegers.mapRingEquiv t.toRingEquiv x = ((Algebra.norm ℤ x : ℤ) : 𝓞 K) := by
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨h⟩
  have hc : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h]
  obtain ⟨t, ht⟩ : ∃ t : K ≃ₐ[ℚ] K, t ≠ 1 := by
    by_contra hne
    push_neg at hne
    have : Fintype.card (K ≃ₐ[ℚ] K) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
      rw [hne a, hne b]
    omega
  have huniq : ∀ s : K ≃ₐ[ℚ] K, s ≠ 1 → s = t := by
    intro s hs
    by_contra hst
    classical
    have h3 : ({1, s, t} : Finset (K ≃ₐ[ℚ] K)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hst]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hs, Ne.symm ht⟩
    have := Finset.card_le_univ ({1, s, t} : Finset (K ≃ₐ[ℚ] K))
    omega
  refine ⟨t, ht, huniq, fun x => ?_⟩
  classical
  have huniv : (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {1, t} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hs : s = 1
    · exact Or.inl hs
    · exact Or.inr (huniq s hs)
  apply RingOfIntegers.ext
  have key := Algebra.norm_eq_prod_automorphisms ℚ (x : K)
  rw [huniv, Finset.prod_pair (Ne.symm ht)] at key
  simp only [map_mul, RingOfIntegers.mapRingEquiv_apply, map_intCast]
  rw [← Algebra.coe_norm_int] at key
  simp only [AlgEquiv.one_apply] at key
  change (x : K) * t (x : K) = _
  rw [← key]
  simp
private theorem mul_map {K : Type} [Field K] [NumberField K] (τ : 𝓞 K ≃+* 𝓞 K)
    (hτ : ∀ x : 𝓞 K, x * τ x = ((Algebra.norm ℤ x : ℤ) : 𝓞 K)) (I : Ideal (𝓞 K)) :
    I * I.map τ = Ideal.span {(Ideal.absNorm I : 𝓞 K)} := by
  classical
  have hspan : Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 K)} ≤ I * I.map τ := by
    have h1 : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.relNorm ℤ I) =
        Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 K)} := by
      rw [Ideal.relNorm_int, Ideal.map_span, Set.image_singleton]
      simp
    rw [← h1, Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Function.comp_apply, Algebra.intNorm_eq_norm, eq_intCast]
    rw [← hτ x]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem _ hx)
  have hd : Module.finrank ℤ (𝓞 K) = 2 := by
    have h2 := hτ 2
    rw [map_ofNat, show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp, Algebra.norm_algebraMap] at h2
    have h4 : ((4 : ℤ) : 𝓞 K) = ((2 ^ Module.finrank ℤ (𝓞 K) : ℤ) : 𝓞 K) := by
      rw [← h2]
      simp
      norm_num
    have h5 : (2 : ℤ) ^ Module.finrank ℤ (𝓞 K) = 2 ^ 2 := by
      have := Int.cast_injective (α := 𝓞 K) h4
      rw [← this]
      norm_num
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h5)
  have hmap : Ideal.absNorm (I.map τ) = Ideal.absNorm I := by
    rw [← Ideal.absNorm_relNorm ℤ (𝓞 K) (I.map τ), ← Ideal.absNorm_relNorm ℤ (𝓞 K) I]
    congr 1
    exact Ideal.relNorm_map_algEquiv τ.toIntAlgEquiv I
  have habs : Ideal.absNorm (Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 K)}) =
      Ideal.absNorm I ^ 2 := by
    rw [Ideal.absNorm_span_singleton, show ((Ideal.absNorm I : ℕ) : 𝓞 K) =
      algebraMap ℤ (𝓞 K) (Ideal.absNorm I : ℤ) by simp, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hspan
  by_cases hn : Ideal.absNorm I = 0
  · rw [Ideal.absNorm_eq_zero_iff] at hn
    subst hn
    simp
  · have h3 := congrArg Ideal.absNorm hL
    rw [map_mul, map_mul, hmap, habs] at h3
    have hL1 : Ideal.absNorm L = 1 := by
      have hpos : 0 < Ideal.absNorm I * Ideal.absNorm I := Nat.mul_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hn)
      have : Ideal.absNorm I * Ideal.absNorm I * 1 = Ideal.absNorm I * Ideal.absNorm I * Ideal.absNorm L := by
        rw [mul_one, ← h3, sq]
      exact (Nat.eq_of_mul_eq_mul_left hpos this).symm
    rw [Ideal.absNorm_eq_one_iff] at hL1
    rw [hL, hL1, Ideal.mul_top]
private theorem dvd_of_mem {K : Type} [Field K] [NumberField K] (h : Module.finrank ℚ K = 2) {a b : ℕ}
    (hab : (b : 𝓞 K) ∈ Ideal.span {(a : 𝓞 K)}) : a ∣ b := by
  rw [Ideal.mem_span_singleton] at hab
  have hn := map_dvd (Algebra.norm ℤ) hab
  rw [show (a : 𝓞 K) = algebraMap ℤ (𝓞 K) (a : ℤ) by simp,
    show (b : 𝓞 K) = algebraMap ℤ (𝓞 K) (b : ℤ) by simp, Algebra.norm_algebraMap,
    Algebra.norm_algebraMap, RingOfIntegers.rank, h, Int.pow_dvd_pow_iff two_ne_zero] at hn
  exact_mod_cast hn
private theorem split_facts {K : Type} [Field K] [NumberField K] (h : Module.finrank ℚ K = 2) (τ : 𝓞 K ≃+* 𝓞 K)
    (hτ : ∀ I : Ideal (𝓞 K), I * I.map τ = Ideal.span {(Ideal.absNorm I : 𝓞 K)}) {p : ℕ} (hp : p.Prime)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (p : 𝓞 K) ∈ w.asIdeal) (hne : w.asIdeal ≠ w.asIdeal.map τ) :
    Ideal.absNorm w.asIdeal = p ∧ IsCoprime w.asIdeal (w.asIdeal.map τ) ∧
      ∀ n : ℕ, ∃ φ : 𝓞 K →+* ZMod (p ^ n), RingHom.ker φ = w.asIdeal ^ n := by
  classical
  haveI hwm : w.asIdeal.IsMaximal := w.isMaximal
  haveI hτm : (w.asIdeal.map τ).IsMaximal := Ideal.map_isMaximal_of_equiv τ
  have hcop : IsCoprime w.asIdeal (w.asIdeal.map τ) :=
    Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hwm hτm hne)
  have hpτ : (p : 𝓞 K) ∈ w.asIdeal.map τ := by
    have := Ideal.mem_map_of_mem τ hw
    rwa [map_natCast] at this
  have hnorm : Ideal.absNorm w.asIdeal = p := by
    have hmem : (p : 𝓞 K) ∈ Ideal.span {((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 K)} := by
      rw [← hτ, ← Ideal.inf_eq_mul_of_isCoprime hcop]
      exact ⟨hw, hpτ⟩
    have hdvd := dvd_of_mem h hmem
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · exact absurd (Ideal.absNorm_eq_one_iff.mp h1) hwm.ne_top
    · exact h1
  refine ⟨hnorm, hcop, fun n => ?_⟩
  have hchar : ∀ x : ℕ, (x : 𝓞 K) ∈ w.asIdeal ^ n ↔ p ^ n ∣ x := by
    intro x
    constructor
    · intro hx
      have hx' : (x : 𝓞 K) ∈ (w.asIdeal.map τ) ^ n := by
        rw [← Ideal.map_pow]
        have := Ideal.mem_map_of_mem τ hx
        rwa [map_natCast] at this
      have hmem : (x : 𝓞 K) ∈ Ideal.span {((p ^ n : ℕ) : 𝓞 K)} := by
        rw [Nat.cast_pow, ← Ideal.span_singleton_pow, ← hnorm, ← hτ, mul_pow,
          ← Ideal.inf_eq_mul_of_isCoprime hcop.pow]
        exact ⟨hx, hx'⟩
      exact dvd_of_mem h hmem
    · rintro ⟨c, rfl⟩
      rw [Nat.cast_mul, Nat.cast_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hw n)
  haveI : CharP (𝓞 K ⧸ w.asIdeal ^ n) (p ^ n) := ⟨fun x => by
    rw [← map_natCast (Ideal.Quotient.mk (w.asIdeal ^ n)), Ideal.Quotient.eq_zero_iff_mem, hchar]⟩
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcard : Nat.card (𝓞 K ⧸ w.asIdeal ^ n) = p ^ n := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, map_pow, hnorm]
  haveI : Finite (𝓞 K ⧸ w.asIdeal ^ n) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  have hbij := (ZMod.castHom_injective (𝓞 K ⧸ w.asIdeal ^ n)).bijective_of_nat_card_le
    (by rw [hcard, Nat.card_zmod])
  let e := RingEquiv.ofBijective _ hbij
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
private theorem dvd_twelve_of_totient_le_two (k : ℕ) (hk : 0 < k) (h : k.totient ≤ 2) : k ∣ 12 := by
  have hk0 : k ≠ 0 := hk.ne'
  have htpos : 0 < k.totient := Nat.totient_pos.mpr hk
  have bound : ∀ d, d ∣ k → d.totient ≤ 2 := fun d hd =>
    le_trans (Nat.le_of_dvd htpos (Nat.totient_dvd_of_dvd hd)) h
  rw [← Nat.factorization_le_iff_dvd hk0 (by norm_num)]
  intro p
  by_cases hp : p.Prime
  · have ht := bound _ (Nat.ordProj_dvd k p)
    rcases Nat.eq_zero_or_pos (k.factorization p) with hm | hm
    · rw [hm]
      exact Nat.zero_le _
    rw [Nat.totient_prime_pow hp hm] at ht
    have hp2 := hp.two_le
    have hpow : 1 ≤ p ^ (k.factorization p - 1) := Nat.one_le_pow _ _ (by omega)
    by_cases h2 : p = 2
    · subst h2
      have h4 : 2 ≤ (12 : ℕ).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
      by_contra hc
      have h8 : 2 ^ 2 ≤ 2 ^ (k.factorization 2 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · by_cases h3 : p = 3
      · subst h3
        have h4 : 1 ≤ (12 : ℕ).factorization 3 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
        by_contra hc
        have h9 : 3 ^ 1 ≤ 3 ^ (k.factorization 3 - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · exfalso
        have hp4 : 4 ≤ p := by
          rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h' | h' | h' | h'
          · exact absurd h' h2
          · exact absurd h' h3
          · subst h'
            norm_num at hp
          · omega
        have : 1 * (p - 1) ≤ p ^ (k.factorization p - 1) * (p - 1) :=
          Nat.mul_le_mul hpow (le_refl (p - 1))
        omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _
private theorem units_pm {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (h : Module.finrank ℚ K = 2)
    (t : K ≃ₐ[ℚ] K) (hu : ∀ s : K ≃ₐ[ℚ] K, s ≠ 1 → s = t)
    (hτ : ∀ x : 𝓞 K, x * RingOfIntegers.mapRingEquiv t.toRingEquiv x = ((Algebra.norm ℤ x : ℤ) : 𝓞 K))
    (φ : 𝓞 K →+* ZMod 4) (u : (𝓞 K)ˣ) : u = 1 ∨ u = -1 := by
  have hr : NumberField.Units.rank K = 0 := by
    have h1 := IsTotallyComplex.finrank K
    have h0 := IsTotallyComplex.nrRealPlaces_eq_zero K
    unfold NumberField.Units.rank
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, h0]
    omega
  have htors : u ∈ NumberField.Units.torsion K := by
    obtain ⟨⟨ζ, e⟩, hζ, -⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
    haveI : IsEmpty (Fin (NumberField.Units.rank K)) := by
      rw [hr]
      infer_instance
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hζ
    rw [hζ]
    exact ζ.2
  rw [← NumberField.Units.rootsOfUnity_eq_torsion, mem_rootsOfUnity] at htors
  have hx : ((u : 𝓞 K) : K) ^ NumberField.Units.torsionOrder K = 1 := by
    have := congrArg (fun v : (𝓞 K)ˣ => ((v : 𝓞 K) : K)) htors
    simpa using this
  have hfin : 0 < orderOf ((u : 𝓞 K) : K) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_, NumberField.Units.torsionOrder_pos K, hx⟩)
  have htot : (orderOf ((u : 𝓞 K) : K)).totient ≤ 2 := by
    have := IsPrimitiveRoot.lcm_totient_le_finrank (K := ℚ)
      (IsPrimitiveRoot.orderOf ((u : 𝓞 K) : K)) (IsPrimitiveRoot.orderOf ((u : 𝓞 K) : K))
      (by rw [Nat.lcm_self]; exact Polynomial.cyclotomic.irreducible_rat hfin)
    rwa [Nat.lcm_self, h] at this
  have h12 : ((u : 𝓞 K) : K) ^ 12 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (dvd_twelve_of_totient_le_two _ hfin htot)
  have hu12 : (u : 𝓞 K) ^ 12 = 1 := by
    apply RingOfIntegers.ext
    simpa using h12
  have hfac : ((u : 𝓞 K) - 1) * ((u : 𝓞 K) + 1) * ((u : 𝓞 K) ^ 2 + 1) *
      ((u : 𝓞 K) ^ 2 + (u : 𝓞 K) + 1) * ((u : 𝓞 K) ^ 2 - (u : 𝓞 K) + 1) *
      ((u : 𝓞 K) ^ 4 - (u : 𝓞 K) ^ 2 + 1) = 0 := by
    have e : ((u : 𝓞 K) - 1) * ((u : 𝓞 K) + 1) * ((u : 𝓞 K) ^ 2 + 1) *
        ((u : 𝓞 K) ^ 2 + (u : 𝓞 K) + 1) * ((u : 𝓞 K) ^ 2 - (u : 𝓞 K) + 1) *
        ((u : 𝓞 K) ^ 4 - (u : 𝓞 K) ^ 2 + 1) = (u : 𝓞 K) ^ 12 - 1 := by ring
    rw [e, hu12, sub_self]
  have hφ : ∀ y : ZMod 4, y ^ 2 + 1 ≠ 0 ∧ y ^ 2 + y + 1 ≠ 0 ∧ y ^ 2 - y + 1 ≠ 0 ∧
      y ^ 4 - y ^ 2 + 1 ≠ 0 := by decide
  obtain h' | h6 := mul_eq_zero.mp hfac
  · obtain h' | h5 := mul_eq_zero.mp h'
    · obtain h' | h4 := mul_eq_zero.mp h'
      · obtain h' | h3 := mul_eq_zero.mp h'
        · obtain h1 | h2 := mul_eq_zero.mp h'
          · left
            exact Units.ext (sub_eq_zero.mp h1)
          · right
            apply Units.ext
            rw [Units.val_neg, Units.val_one]
            exact eq_neg_of_add_eq_zero_left h2
        · exfalso
          have := congrArg φ h3
          simp only [map_add, map_pow, map_one, map_zero] at this
          exact (hφ _).1 this
      · exfalso
        have := congrArg φ h4
        simp only [map_add, map_pow, map_one, map_zero] at this
        exact (hφ _).2.1 this
    · exfalso
      have := congrArg φ h5
      simp only [map_add, map_sub, map_pow, map_one, map_zero] at this
      exact (hφ _).2.2.1 this
  · exfalso
    have := congrArg φ h6
    simp only [map_add, map_sub, map_pow, map_one, map_zero] at this
    exact (hφ _).2.2.2 this
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
open Pointwise
namespace UpperTheory.V.Ws.Tw
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K : IntermediateField ℚ Ω) [NumberField K] [IsTotallyComplex K], Module.finrank ℚ K = 2 → ∃ τ : 𝓞 K ≃+* 𝓞 K, (∀ c ∉ K.fixingSubgroup, ∀ x : 𝓞 K, c ((x : K) : Ω) = ((τ x : 𝓞 K) : K)) ∧ (∀ I : Ideal (𝓞 K), I * I.map τ = Ideal.span {(Ideal.absNorm I : 𝓞 K)}) ∧ (∀ c ∉ K.fixingSubgroup, ∀ s s' : G K Ω, resQ K s' = c * resQ K s * c⁻¹ → ∀ (w : HeightOneSpectrum (𝓞 K)) (A : ValuationSubring Ω), IsPlaceOver A w → IsFrob A (normV w) s → ∃ (w' : HeightOneSpectrum (𝓞 K)) (A' : ValuationSubring Ω), w'.asIdeal = w.asIdeal.map τ ∧ IsPlaceOver A' w' ∧ IsFrob A' (normV w') s') ∧ (∀ (p : ℕ) (A : ValuationSubring Ω), p.Prime → A.valuation (p : Ω) < 1 → Dec (F := ℚ) A ≤ K.fixingSubgroup → ∃ w : HeightOneSpectrum (𝓞 K), IsPlaceOver A w ∧ Ideal.absNorm w.asIdeal = p ∧ IsCoprime w.asIdeal (w.asIdeal.map τ) ∧ ∀ n : ℕ, ∃ φ : 𝓞 K →+* ZMod (p ^ n), RingHom.ker φ = w.asIdeal ^ n) ∧ ((∀ A : ValuationSubring Ω, A.valuation (2 : Ω) < 1 → Dec (F := ℚ) A ≤ K.fixingSubgroup) → ∀ u : (𝓞 K)ˣ, u = 1 ∨ u = -1) := by
  intro Ω _ _ _ l _ hl K _ _ h
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨h⟩
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  haveI : IsAlgClosure K Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨t, ht, hu, hτ⟩ := exists_conj K h
  let τ : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv t.toRingEquiv
  have hτI : ∀ I : Ideal (𝓞 K), I * I.map τ = Ideal.span {(Ideal.absNorm I : 𝓞 K)} :=
    mul_map τ hτ
  have hres : ∀ c : G ℚ Ω, c ∉ K.fixingSubgroup → ∀ y : K, c (y : Ω) = ((t y : K) : Ω) := by
    intro c hc y
    have hne : c.restrictNormal K ≠ 1 := by
      intro h1
      apply hc
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := AlgEquiv.restrictNormal_commutes c K ⟨x, hx⟩
      rw [h1] at this
      exact this.symm
    rw [← hu _ hne]
    exact (AlgEquiv.restrictNormal_commutes c K y).symm
  have hval : ∀ (c : G ℚ Ω) (B : ValuationSubring Ω) (z : Ω),
      (c • B).valuation (c z) < 1 ↔ B.valuation z < 1 := fun c B z =>
    UpperTheory.V.val_lt_one (σ := c.toRingEquiv)
      (fun x => ValuationSubring.smul_mem_pointwise_smul_iff (g := c) (S := B) (x := x)) z
  have hle : ∀ (c : G ℚ Ω) (B : ValuationSubring Ω) (z : Ω),
      (c • B).valuation (c z) ≤ 1 ↔ B.valuation z ≤ 1 := by
    intro c B z
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
    exact ValuationSubring.smul_mem_pointwise_smul_iff (g := c) (S := B) (x := z)
  have hsmulK : ∀ (σ : G K Ω) (B : ValuationSubring Ω), σ • B = resQ K σ • B := by
    intro σ B
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    rfl
  let tw : HeightOneSpectrum (𝓞 K) → HeightOneSpectrum (𝓞 K) := fun w =>
    ⟨w.asIdeal.map τ, by haveI := w.isPrime; exact Ideal.map_isPrime_of_equiv τ,
      (Ideal.map_eq_bot_iff_of_injective τ.injective).not.mpr w.ne_bot⟩
  have hmemτ : ∀ (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K),
      x ∈ w.asIdeal.map τ ↔ τ.symm x ∈ w.asIdeal := by
    intro w x
    rw [← Ideal.comap_symm, Ideal.mem_comap]
  have hplace : ∀ c : G ℚ Ω, c ∉ K.fixingSubgroup → ∀ (A : ValuationSubring Ω)
      (w : HeightOneSpectrum (𝓞 K)), IsPlaceOver A w → IsPlaceOver (c • A) (tw w) := by
    intro c hc A w hA x
    have e1 : algebraMap K Ω (x : K) = c (algebraMap K Ω ((τ.symm x : 𝓞 K) : K)) := by
      have h2 := hres c hc ((τ.symm x : 𝓞 K) : K)
      have h3 : t ((τ.symm x : 𝓞 K) : K) = (x : K) := by
        show t (t.symm (x : K)) = (x : K)
        exact t.apply_symm_apply _
      rw [h3] at h2
      exact h2.symm
    rw [e1, hval, hA (τ.symm x)]
    exact (hmemτ w x).symm
  have hnormV : ∀ w : HeightOneSpectrum (𝓞 K), normV (tw w) = normV w := by
    intro w
    unfold normV
    exact (Nat.card_congr (Ideal.quotientEquiv w.asIdeal (w.asIdeal.map τ) τ rfl).toEquiv).symm
  have hfixσ : ∀ σ : G K Ω, resQ K σ ∈ K.fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact σ.commutes ⟨x, hx⟩
  have hc0 : ∃ c : G ℚ Ω, c ∉ K.fixingSubgroup := by
    refine ⟨t.liftNormal Ω, fun hmem => ht ?_⟩
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    have h1 := AlgEquiv.liftNormal_commutes t Ω y
    rw [IntermediateField.mem_fixingSubgroup_iff] at hmem
    have h2 := hmem (y : Ω) y.2
    exact h1.symm.trans h2
  have h4 : ∀ (p : ℕ) (A : ValuationSubring Ω), p.Prime → A.valuation (p : Ω) < 1 →
      Dec (F := ℚ) A ≤ K.fixingSubgroup → ∃ w : HeightOneSpectrum (𝓞 K), IsPlaceOver A w ∧
        Ideal.absNorm w.asIdeal = p ∧ IsCoprime w.asIdeal (w.asIdeal.map τ) ∧
        ∀ n : ℕ, ∃ φ : 𝓞 K →+* ZMod (p ^ n), RingHom.ker φ = w.asIdeal ^ n := by
    intro p A hp hA hdec
    have hAtop : A ≠ ⊤ := by
      intro htop
      rw [ValuationSubring.eq_top_iff] at htop
      apply htop
      refine ⟨⟨(p : Ω), ?_, ne_of_lt hA⟩⟩
      rw [Valuation.ne_zero_iff]
      exact_mod_cast hp.ne_zero
    obtain ⟨w, hw⟩ := (places K Ω l A).1 hAtop
    have hpw : (p : 𝓞 K) ∈ w.asIdeal := by
      rw [← hw]
      simpa using hA
    have hne : w.asIdeal ≠ w.asIdeal.map τ := by
      intro heq
      obtain ⟨c, hc⟩ := hc0
      have hcA : IsPlaceOver (c • A) w := by
        have := hplace c hc A w hw
        have hww : tw w = w := HeightOneSpectrum.ext heq.symm
        rwa [hww] at this
      obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isPlaceOver hw hcA
      have hmem : (resQ K σ)⁻¹ * c ∈ Dec (F := ℚ) A := by
        rw [mem_Dec, mul_smul, ← hσ, hsmulK, inv_smul_smul]
      apply hc
      have := K.fixingSubgroup.mul_mem (hfixσ σ) (hdec hmem)
      rwa [mul_inv_cancel_left] at this
    exact ⟨w, hw, split_facts h τ hτI hp w hpw hne⟩
  refine ⟨τ, ?_, hτI, ?_, h4, ?_⟩
  · intro c hc x
    exact hres c hc (x : K)
  · intro c hc s s' hss w A hA hF
    refine ⟨tw w, c • A, rfl, hplace c hc A w hA, ?_⟩
    rw [hnormV]
    have hpt : ∀ z : Ω, s' z = c (s (c⁻¹ z)) := fun z => DFunLike.congr_fun hss z
    refine ⟨?_, ?_⟩
    · show s' • (c • A) = c • A
      rw [hsmulK, hss, mul_smul, mul_smul, inv_smul_smul, ← hsmulK]
      rw [show s • A = A from hF.1]
    · intro x hx
      obtain ⟨y, rfl⟩ : ∃ y, c y = x := ⟨c⁻¹ x, c.apply_symm_apply x⟩
      rw [hle] at hx
      rw [hpt, show c⁻¹ (c y) = y from c.symm_apply_apply y, ← map_pow, ← map_sub, hval]
      exact hF.2 y hx
  · intro hall u
    have h2nu : ¬ IsUnit (2 : 𝓞 K) := by
      intro hunit
      have := hunit.map (Algebra.norm ℤ)
      rw [show (2 : 𝓞 K) = algebraMap ℤ (𝓞 K) 2 by simp, Algebra.norm_algebraMap,
        RingOfIntegers.rank, h] at this
      norm_num [Int.isUnit_iff] at this
    obtain ⟨M, hM, h2M⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 K)})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    let w0 : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, by
      intro hb
      rw [hb] at h2M
      have := h2M (Ideal.mem_span_singleton_self 2)
      simp at this⟩
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w0
    have hA2 : A.valuation (2 : Ω) < 1 := by
      have := (hA 2).mpr (h2M (Ideal.mem_span_singleton_self 2))
      have e1 : ((2 : 𝓞 K) : K) = 2 := map_ofNat (algebraMap (𝓞 K) K) 2
      have e2 : algebraMap K Ω ((2 : 𝓞 K) : K) = 2 := by
        rw [e1]
        exact map_ofNat (algebraMap K Ω) 2
      rw [e2] at this
      exact this
    obtain ⟨w, -, -, -, hφ⟩ := h4 2 A Nat.prime_two (by exact_mod_cast hA2) (hall A hA2)
    obtain ⟨φ, -⟩ := hφ 2
    exact units_pm h t hu hτ φ u
end UpperTheory.V.Ws.Tw
