-- Prove2me | solution 1 for UpperTheory.V.Pa.dualN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:00.481785+00:00
-- url     : https://prove2.me/submissions/1addb26b-9249-4dc5-887d-7152bcd4b9d4

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_71.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_Descend
import Definitions.hex_cb.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_TwistedCocycleApplyOne
import Definitions.hex_83.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_ExistsNcardAnnihilatedCocyclesLeCoboundariesMul
import Definitions.hex_16.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_CCount
import Definitions.hex_d7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_DualN
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_4b.hex_0b.Thm_P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
import Theorems.hex_a3.hex_a4.Thm_UpperTheory_MU_const
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_da.hex_32.Thm_UpperTheory_V_Pa_DD_map_a
import Theorems.hex_79.hex_88.Thm_UpperTheory_V_Pa_DD_map_ep
import Theorems.hex_f5.hex_5d.Thm_UpperTheory_V_Pa_DD_map_eta
import Theorems.hex_52.hex_c9.Thm_UpperTheory_V_Pa_cCount
import Theorems.hex_a0.hex_a5.Thm_UpperTheory_V_Pa_descend
import Theorems.hex_5c.hex_62.Thm_UpperTheory_V_Pa_exists_ncard_annihilated_cocycles_le_coboundaries_mul
import Theorems.hex_d1.hex_65.Thm_UpperTheory_V_Pa_finAm
import Theorems.hex_53.hex_19.Thm_UpperTheory_V_Pa_finTw
import Theorems.hex_a6.hex_9b.Thm_UpperTheory_V_Pa_lc1
import Theorems.hex_44.hex_ac.Thm_UpperTheory_V_Pa_mem_Bl
import Theorems.hex_64.hex_2d.Thm_UpperTheory_V_Pa_phEq
import Theorems.hex_66.hex_a0.Thm_UpperTheory_V_Pa_polZ
import Theorems.hex_e0.hex_bd.Thm_UpperTheory_V_Pa_rho1
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] P2M_UpperTheory_V_Pa_DD_map_ep__1d62cab3a448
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
attribute [local simp] UpperTheory.V.Pa.DD.map_a
attribute [local simp] UpperTheory.V.Pa.DD.map_ep
attribute [local simp] UpperTheory.V.Pa.DD.map_eta
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
set_option maxHeartbeats 1600000
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x), l ≠ 2 → PhiCond G0.Γ l → (∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) → Detects k (Set.range T.sg) → ∃ C : ℕ, ∀ m, ∀ᶠ N in atTop, ∀ rep' : Representation x.A (T.GN N).Γ (k.EpsilonEtaTensorDual (x.Am m)), IsAd (T.GN N).frame (fun g => k.ρ1 (x.Am m) ((T.h N).p₀ g)) (fun g => epsD k (x.Am m) ((T.h N).p g)) (k.EpsilonEtaTensorDual (x.Am m)) rep' → Finite (Zl rep') → {y | y ∈ Zl rep' ∧ ∀ j, ∃ Y, y (T.ph N j) = rep' (T.ph N j) Y - Y ∧ y (T.ta N j) = rep' (T.ta N j) Y - Y}.ncard ≤ Nat.card (Bl rep') * Nat.card x.K ^ C := by
  intro l _ L G0 T n x k hl hphi hρ hdet
  obtain ⟨C, hC⟩ := exists_ncard_annihilated_cocycles_le_coboundaries_mul l L G0 n x k T.q T.sg hphi T.sg_mem hdet
  refine ⟨C, fun m => ?_⟩
  filter_upwards [phEq l L G0 T n x k m hphi hρ] with N hN
  intro rep' hAd hfin
  classical
  have hfinM := finAm l G0.frame n x m k.g
  haveI : Finite (DD (x.Am m) k.g) := hfinM.2.2.1
  haveI : Finite (Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) :=
    inferInstanceAs (Finite (Fin n → Fin n → DD (x.Am m) k.g))
  haveI : Finite ↥(k.EpsilonEtaTensorDual (x.Am m)) :=
    Finite.of_injective (fun Y : ↥(k.EpsilonEtaTensorDual (x.Am m)) => (Y : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)))
      Subtype.val_injective
  haveI := hfin
  have hrho1 := rho1 l G0.frame n x k (x.Am m)
  have hp0ta : ∀ j, (T.h N).p₀ (T.ta N j) = 1 := fun j =>
    Subtype.ext (by rw [Glob.Hom.coe_p₀, T.ta_ker]; rfl)
  have hta : ∀ j (Y : ↥(k.EpsilonEtaTensorDual (x.Am m))), rep' (T.ta N j) Y = Y := by
    intro j Y
    apply Subtype.ext
    rw [hAd.1]
    simp [map_inv, hp0ta, hrho1.1, T.ta_ker, epsD]
  have hZl : ∀ y, y ∈ Zl rep' ↔ IsLocallyConstant y ∧ ∀ g h, y (g * h) = y g + rep' g (y h) :=
    fun y => Iff.rfl
  let Z : AddSubgroup ((T.GN N).Γ → ↥(k.EpsilonEtaTensorDual (x.Am m))) :=
    { carrier := {y | y ∈ Zl rep' ∧ ∀ j, ∃ Y, y (T.ph N j) = rep' (T.ph N j) Y - Y ∧
        y (T.ta N j) = rep' (T.ta N j) Y - Y}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨add_mem ha hb, fun j => ?_⟩
        obtain ⟨Y1, h1, h2⟩ := ha' j
        obtain ⟨Y2, h3, h4⟩ := hb' j
        refine ⟨Y1 + Y2, ?_, ?_⟩ <;> simp only [Pi.add_apply, h1, h2, h3, h4, map_add] <;> abel
      zero_mem' := ⟨zero_mem _, fun j => ⟨0, by simp, by simp⟩⟩
      neg_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨neg_mem ha, fun j => ?_⟩
        obtain ⟨Y, h1, h2⟩ := ha' j
        refine ⟨-Y, ?_, ?_⟩ <;> simp only [Pi.neg_apply, h1, h2, map_neg] <;> abel }
  haveI hZfin : Finite Z := Finite.of_injective (fun z : Z => (⟨z.1, z.2.1⟩ : Zl rep'))
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hZlf : (Zl rep' : Set ((T.GN N).Γ → ↥(k.EpsilonEtaTensorDual (x.Am m)))).Finite := Set.toFinite _
  have hLC := lc1 l L (T.GN N) G0 (T.h N) n x k m
  have hLCr := hLC.2.2 _ _ rep' hLC.2.1 hAd
  have hBlZ : (Bl rep').toAddSubgroup ≤ Z := by
    intro y hy
    obtain ⟨Y, hY⟩ := (mem_Bl rep').1 hy
    refine ⟨(hZl y).2 ⟨?_, ?_⟩, fun j => ⟨Y, hY _, hY _⟩⟩
    · have hy' : y = fun g => rep' g Y - Y := funext hY
      rw [hy']
      exact (hLCr Y).sub (IsLocallyConstant.const _)
    · intro g h
      rw [hY, hY, hY, map_mul, Module.End.mul_apply, map_sub]
      abel
  have hcoc : ∀ z ∈ Z, ∀ g h, z (g * h) = z g + rep' g (z h) := fun z hz => ((hZl z).1 hz.1).2
  obtain ⟨hA, hB, hCc⟩ := cCount x.A (T.GN N).Γ ↥(k.EpsilonEtaTensorDual (x.Am m)) rep' (T.GN N).c (T.GN N).c_sq
    (hfinM.2.2.2.2.2.2.2.1 hl)
  have hA' := hA Z hZfin hBlZ hcoc
  let s := Function.surjInv (T.h N).p₀_surj
  have hs : ∀ g0, (T.h N).p₀ (s g0) = g0 := Function.surjInv_eq _
  let Ψ : ((T.GN N).Γ → ↥(k.EpsilonEtaTensorDual (x.Am m))) → (G0.frame.G₀ → Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) :=
    fun y g0 => ((y (s g0 : (T.GN N).Γ)) : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g))
  have hdesc : ∀ y ∈ Z, y (T.GN N).c = 0 → Ψ y ∈ TwZ k (x.Am m) ∧
      ∀ g : (T.GN N).G₀, ((y g : ↥(k.EpsilonEtaTensorDual (x.Am m))) : Matrix (Fin n) (Fin n) (DD (x.Am m) k.g)) =
        Ψ y ((T.h N).p₀ g) := by
    intro y hy hc
    obtain ⟨z, hz, hyz⟩ := descend l L G0 T n x k m N rep' hρ hAd y hy.1 hc (fun j => by
      obtain ⟨Y, -, h2⟩ := hy.2 j
      rw [h2, hta, sub_self])
    have hΨ : Ψ y = z := funext fun g0 => by
      simp only [Ψ]
      rw [hyz, hs]
    rw [hΨ]
    exact ⟨hz, hyz⟩
  have hmaps : ∀ y ∈ {z | z ∈ Z ∧ z (T.GN N).c = 0},
      Ψ y ∈ {z | z ∈ TwZ k (x.Am m) ∧ ∀ j, ell k (x.Am m) (T.sg j) z = 0} := by
    rintro y ⟨hy, hc⟩
    obtain ⟨hz, hyz⟩ := hdesc y hy hc
    refine ⟨hz, fun j => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN j
    obtain ⟨Y, hY, -⟩ := hy.2 j
    have hval : Ψ y (T.sg j) = k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) * (Y : Matrix (Fin n) (Fin n) _) *
        k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)⁻¹) - (Y : Matrix (Fin n) (Fin n) _) := by
      rw [← h3 _ hz, ← hyz, hY, Submodule.coe_sub, hAd.1]
      simp only [h2, one_smul]
    have hinv : k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)⁻¹) * k.ρ1 (x.Am m) (T.sg j) = 1 := by
      rw [← h1, ← hrho1.2.1, map_inv, inv_mul_cancel, hrho1.1]
    have key : (Ψ y (T.sg j) * k.ρ1 (x.Am m) (T.sg j)).trace = 0 := by
      rw [hval, Matrix.sub_mul, Matrix.mul_assoc (k.ρ1 (x.Am m) ((T.h N).p₀ (T.ph N j)) * _), hinv,
        Matrix.mul_one, ← h1, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    show (Ψ y (T.sg j) * k.ρ1 (x.Am m) (T.sg j)).trace.eta = 0
    rw [key]
    rfl
  have hinj : Set.InjOn Ψ {z | z ∈ Z ∧ z (T.GN N).c = 0} := by
    rintro y1 ⟨hy1, hc1⟩ y2 ⟨hy2, hc2⟩ heq
    obtain ⟨-, e1⟩ := hdesc y1 hy1 hc1
    obtain ⟨-, e2⟩ := hdesc y2 hy2 hc2
    have hpol := (polZ l (T.GN N).frame x.A (DD (x.Am m) k.g) n _ _ _ rep' hAd).2 (y1 - y2)
      (sub_mem hy1.1 hy2.1) (by
        show y1 (T.GN N).c - y2 (T.GN N).c = 0
        rw [hc1, hc2, sub_self])
    exact sub_eq_zero.1 (hpol.2 fun g => by
      rw [Pi.sub_apply, sub_eq_zero]
      exact Subtype.ext (by rw [e1, e2, heq]))
  have hSmf : {z | z ∈ TwZ k (x.Am m) ∧ ∀ j, ell k (x.Am m) (T.sg j) z = 0}.Finite :=
    (finTw l L G0 n x k m hphi).subset fun z hz => hz.1
  have hBcf : {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.Finite :=
    hZlf.subset fun z hz => (hBlZ ((Submodule.mem_toAddSubgroup _).2 hz.1)).1
  have h1 := Set.ncard_le_ncard_of_injOn Ψ hmaps hinj hSmf
  have h2 := hC m
  have h3 : (TwB k (x.Am m)).ncard ≤ {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard := by
    have hsub : TwB k (x.Am m) ⊆ Ψ '' {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0} := by
      rintro z ⟨Y, hYm, hYc, rfl⟩
      let Y' : ↥(k.EpsilonEtaTensorDual (x.Am m)) := ⟨Y, hYm⟩
      have hrepc : rep' (T.GN N).c Y' = Y' := Subtype.ext ((hAd.2 Y').trans (by
        show -(epsD k (x.Am m) ((T.h N).p (T.GN N).c) • Yᵀ) = Y
        rw [Glob.Hom.c]
        exact hYc))
      refine ⟨fun g => rep' g Y' - Y', ⟨(mem_Bl rep').2 ⟨Y', fun g => rfl⟩, by simp only [hrepc, sub_self]⟩, ?_⟩
      funext g0
      simp only [Ψ]
      rw [Submodule.coe_sub, hAd.1]
      simp only [map_inv, ← Glob.Hom.coe_p₀, hs]
      rfl
    calc (TwB k (x.Am m)).ncard ≤ (Ψ '' {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}).ncard :=
          Set.ncard_le_ncard hsub (hBcf.image _)
      _ ≤ _ := Set.ncard_image_le hBcf
  have hzc := h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
  have hi : 0 < Nat.card rep'.invariants := Nat.card_pos
  have hbc : 0 < {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard :=
    (Set.ncard_pos hBcf).2 ⟨0, Submodule.zero_mem _, rfl⟩
  have e : Nat.card Z * {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard =
      {z | z ∈ Z ∧ z (T.GN N).c = 0}.ncard * Nat.card (Bl rep') := by
    apply Nat.eq_of_mul_eq_mul_right hi
    rw [mul_assoc, hCc, hA', ← hB, mul_assoc]
  have hle : Nat.card Z * {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard ≤
      Nat.card (Bl rep') * Nat.card x.K ^ C * {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard := by
    rw [e]
    calc _ ≤ {z | z ∈ Bl rep' ∧ z (T.GN N).c = 0}.ncard * Nat.card x.K ^ C * Nat.card (Bl rep') :=
          Nat.mul_le_mul_right _ hzc
      _ = _ := by ring
  rw [← Nat.card_coe_set_eq]
  exact Nat.le_of_mul_le_mul_right hle hbc
end UpperTheory.V.Pa
