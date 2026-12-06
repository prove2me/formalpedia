-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.dCMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:54.165886+00:00
-- url     : https://prove2.me/submissions/3ae59605-7382-4f2d-9eb7-bdf9ee8df07b

import Definitions.hex_55.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryHyperbolicOrbitCount
import Definitions.hex_48.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FactJ
import Definitions.hex_6c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_MemNOfJ
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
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
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_05.hex_7c.Thm_GlobalTheory_WeilDeligne_WDRep_conj_N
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
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_05.hex_3c.Thm_UpperTheory_V_Hi_GlAx_conj_N
import Theorems.hex_f0.hex_e7.Thm_UpperTheory_V_Hi_GlAx_conj_Nm
import Theorems.hex_5d.hex_22.Thm_UpperTheory_V_Hi_GlAx_conj_up
import Theorems.hex_0a.hex_51.Thm_UpperTheory_V_Hi_GlAx_uniq
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_f8.hex_61.Thm_UpperTheory_V_Z_Sym_Sig_Lev_N_le
import Theorems.hex_0c.hex_3e.Thm_UpperTheory_V_Z_Sym_Sig_Lev_Nm_le
import Theorems.hex_47.hex_62.Thm_UpperTheory_V_Z_Sym_Sig_Lev_TH_le
import Theorems.hex_d6.hex_7a.Thm_UpperTheory_V_Z_Sym_Sig_factJ
import Theorems.hex_a5.hex_bf.Thm_UpperTheory_V_Z_Sym_Sig_val_ord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Z.Sym.Sig
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem ord_le_ord_of_valuation_le {x y : kˣ} (h : valuation k (x : k) ≤ valuation k (y : k)) : ord k y ≤ ord k x := by
  rw [val_ord, val_ord] at h
  exact (zpow_le_zpow_iff_right_of_lt_one₀ GlAx.unif_pos ValuativeRel.uniformizer_lt_one).1 h
private theorem ord_anti {d : Fin n → kˣ} (hd : Dom d) : Antitone fun i => ord k (d i) := fun i j hij => ord_le_ord_of_valuation_le (hd i j hij)
private theorem conjN {d : Fin n → kˣ} (hd : Dom d) {x : GL (Fin n) k} (hx : x ∈ (glIwa k n).N) :
    dg d * x * (dg d)⁻¹ ∈ (glIwa k n).N :=
  GlAx.conj_N (fun i => val_ord (d i)) (ord_anti hd) hx
private theorem conjNm {d : Fin n → kˣ} (hd : Dom d) {c : ℕ} {y : GL (Fin n) k} (hy : y ∈ (glIwa k n).Nm c) :
    (dg d)⁻¹ * y * dg d ∈ (glIwa k n).Nm c := by
  have h := GlAx.conj_Nm (t := d⁻¹) (a := fun i => ord k ((d⁻¹) i)) (fun i => val_ord _) (c := c) (c' := c) ?_ hy
  · rw [map_inv, inv_inv] at h
    exact h
  · intro i j hji
    have h1 : valuation k ((d j : k)) ≤ valuation k (d i : k) := hd j i hji.le
    have h2 : valuation k (((d⁻¹) i : kˣ) : k) ≤ valuation k (((d⁻¹) j : kˣ) : k) := by
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
      exact inv_anti₀ (zero_lt_iff.2 (by simp)) h1
    have h3 := ord_le_ord_of_valuation_le h2
    omega
private theorem DC_left (V : Lev k) {d : Fin n → kˣ} {j x : GL (Fin n) k} (hj : j ∈ V.J n) (hx : x ∈ V.DC d) :
    j * x ∈ V.DC d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨j * a, (V.J n).mul_mem hj ha, b, hb, by simp only [mul_assoc]⟩
private theorem DC_N (V : Lev k) {d : Fin n → kˣ} (hd : Dom d) {g : GL (Fin n) k} (hg : g ∈ V.DC d) :
    ∃ a ∈ (glIwa k n).N, ∃ b ∈ V.J n, g = a * dg d * b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hg
  obtain ⟨a', ha', s, hs, b', hb', rfl⟩ := (factJ k V n).1 a ha
  obtain ⟨t, -, hts⟩ := Subgroup.mem_map.1 hs
  have hcomm : s * dg d = dg d * s := by
    rw [← hts]
    show diagT k (Fin n) t * diagT k (Fin n) d = diagT k (Fin n) d * diagT k (Fin n) t
    rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨a', ha', s * ((dg d)⁻¹ * b' * dg d) * b, ?_, ?_⟩
  · exact (V.J n).mul_mem ((V.J n).mul_mem (V.TH_le hs) (V.Nm_le (conjNm hd hb'))) hb
  · calc a' * s * b' * dg d * b = a' * (s * dg d) * (dg d)⁻¹ * b' * dg d * b := by group
      _ = a' * (dg d * s) * (dg d)⁻¹ * b' * dg d * b := by rw [hcomm]
      _ = a' * dg d * (s * ((dg d)⁻¹ * b' * dg d) * b) := by group
private theorem dom_mul {d d' : Fin n → kˣ} (hd : Dom d) (hd' : Dom d') : Dom (d * d') := fun i j h => by
  simp only [Pi.mul_apply, Units.val_mul, map_mul]
  exact mul_le_mul' (hd i j h) (hd' i j h)
private theorem dg_mul (d d' : Fin n → kˣ) : dg (d * d') = dg d * dg d' := map_mul _ d d'
private theorem key (V : Lev k) {d d' : Fin n → kˣ} (hd : Dom d) (hd' : Dom d') {n₁ n₂ g : GL (Fin n) k}
    (h₁ : n₁ ∈ (glIwa k n).N) (h₂ : n₂ ∈ (glIwa k n).N)
    (g₁ : (n₁ * dg d)⁻¹ * g ∈ V.DC d') (g₂ : (n₂ * dg d)⁻¹ * g ∈ V.DC d') :
    (n₁ * dg d)⁻¹ * (n₂ * dg d) ∈ V.J n := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = (n₁ * dg d)⁻¹ * (n₂ * dg d) := ⟨_, rfl⟩
  rw [← hxdef]
  obtain ⟨a₁, ha₁, b₁, hb₁, e₁⟩ := DC_N V hd' g₁
  obtain ⟨a₂, ha₂, b₂, hb₂, e₂⟩ := DC_N V hd' g₂
  have hx : x = a₁ * dg d' * (b₁ * b₂⁻¹) * (dg d')⁻¹ * a₂⁻¹ := by
    have h0 : x = ((n₁ * dg d)⁻¹ * g) * ((n₂ * dg d)⁻¹ * g)⁻¹ := by rw [hxdef]; group
    rw [h0, e₁, e₂]
    group
  have hxu : x ∈ unipB k (Fin n) := by
    have hu : n₁⁻¹ * n₂ ∈ unipB k (Fin n) :=
      (glIwa k n).N_le ((glIwa k n).N.mul_mem ((glIwa k n).N.inv_mem h₁) h₂)
    have h0 := GlAx.conj_up (d⁻¹) hu
    rw [map_inv, inv_inv] at h0
    have h3 : x = (diagT k (Fin n) d)⁻¹ * (n₁⁻¹ * n₂) * diagT k (Fin n) d := by rw [hxdef]; group
    rw [h3]
    exact h0
  have hw : (dg d')⁻¹ * (a₁⁻¹ * x * a₂) * dg d' = b₁ * b₂⁻¹ := by rw [hx]; group
  have hwu : (dg d')⁻¹ * (a₁⁻¹ * x * a₂) * dg d' ∈ unipB k (Fin n) := by
    have h0 : a₁⁻¹ * x * a₂ ∈ unipB k (Fin n) :=
      (unipB k (Fin n)).mul_mem ((unipB k (Fin n)).mul_mem
        ((unipB k (Fin n)).inv_mem ((glIwa k n).N_le ha₁)) hxu) ((glIwa k n).N_le ha₂)
    have h3 := GlAx.conj_up (d'⁻¹) h0
    rw [map_inv, inv_inv] at h3
    exact h3
  obtain ⟨α, hα, s, hs, γ, hγ, eβ⟩ :=
    (factJ k V n).1 (b₁ * b₂⁻¹) ((V.J n).mul_mem hb₁ ((V.J n).inv_mem hb₂))
  obtain ⟨t, -, rfl⟩ := Subgroup.mem_map.1 hs
  rw [hw, eβ] at hwu
  have hγ0 : γ ∈ Subgroup.comap (GlobalTheory.CuspRep.invT n k) (unipB k (Fin n)) ⊓ Kc k n (V.c + 1) := hγ
  have hu2 := GlAx.uniq t ((unipB k (Fin n)).mul_mem ((unipB k (Fin n)).inv_mem hwu)
    ((glIwa k n).N_le hα)) (Subgroup.mem_inf.1 hγ0).1 (by group)
  have eα : α * diagT k (Fin n) t * γ = α := inv_mul_eq_one.1 hu2.1
  have key2 : a₁⁻¹ * x * a₂ = dg d' * α * (dg d')⁻¹ := by
    have h0 : (dg d')⁻¹ * (a₁⁻¹ * x * a₂) * dg d' = α := by rw [hw, eβ, eα]
    rw [← h0]
    group
  have hxN : x ∈ (glIwa k n).N := by
    have h0 : x = a₁ * (dg d' * α * (dg d')⁻¹) * a₂⁻¹ := by rw [← key2]; group
    rw [h0]
    exact (glIwa k n).N.mul_mem ((glIwa k n).N.mul_mem ha₁ (conjN hd' hα)) ((glIwa k n).N.inv_mem ha₂)
  exact V.N_le hxN
end UpperTheory.V.Z.Sym.Sig
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym.Sig
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Sig.DCMul := by
  intro k _ _ _ _ V n d d' hd hd' g
  have gen : ∀ p q : GL (Fin n) k, p ∈ V.DC d → p⁻¹ * g ∈ V.DC d' → q ∈ V.DC d → q⁻¹ * g ∈ V.DC d' →
      p⁻¹ * q ∈ V.J n := by
    intro p q hp hpg hq hqg
    obtain ⟨n₁, hn₁, b₁, hb₁, rfl⟩ := DC_N V hd hp
    obtain ⟨n₂, hn₂, b₂, hb₂, rfl⟩ := DC_N V hd hq
    have k1 : (n₁ * dg d)⁻¹ * g ∈ V.DC d' := by
      have e : (n₁ * dg d)⁻¹ * g = b₁ * ((n₁ * dg d * b₁)⁻¹ * g) := by group
      rw [e]
      exact DC_left V hb₁ hpg
    have k2 : (n₂ * dg d)⁻¹ * g ∈ V.DC d' := by
      have e : (n₂ * dg d)⁻¹ * g = b₂ * ((n₂ * dg d * b₂)⁻¹ * g) := by group
      rw [e]
      exact DC_left V hb₂ hqg
    have h0 := key V hd hd' hn₁ hn₂ k1 k2
    have e : (n₁ * dg d * b₁)⁻¹ * (n₂ * dg d * b₂) = b₁⁻¹ * ((n₁ * dg d)⁻¹ * (n₂ * dg d)) * b₂ := by group
    rw [e]
    exact (V.J n).mul_mem ((V.J n).mul_mem ((V.J n).inv_mem hb₁) h0) hb₂
  refine ⟨fun hg => ?_, fun y hy hyg => ?_⟩
  · obtain ⟨a, ha, b, hb, hgab⟩ := DC_N V (dom_mul hd hd') hg
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (V.J n) (a * dg d)
    have P0 : (QuotientGroup.mk (a * dg d) : GL (Fin n) k ⧸ V.J n).out ∈ V.DC d ∧
        (QuotientGroup.mk (a * dg d) : GL (Fin n) k ⧸ V.J n).out⁻¹ * g ∈ V.DC d' := by
      rw [hh]
      refine ⟨⟨a, V.N_le ha, h, h.2, rfl⟩, ⟨(h : GL (Fin n) k)⁻¹, (V.J n).inv_mem h.2, b, hb, ?_⟩⟩
      rw [hgab, dg_mul]
      group
    refine ⟨QuotientGroup.mk (a * dg d), P0, fun y hy => ?_⟩
    rw [← Quotient.out_eq y, ← Quotient.out_eq (QuotientGroup.mk (a * dg d) : GL (Fin n) k ⧸ V.J n)]
    exact Quotient.sound (QuotientGroup.leftRel_apply.2 (gen _ _ hy.1 hy.2 P0.1 P0.2))
  · obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨a', ha', b', hb', e⟩ := hyg
    obtain ⟨α, hα, s, hs, γ, hγ, eβ⟩ := (factJ k V n).1 (b * a') ((V.J n).mul_mem hb ha')
    obtain ⟨t, -, rfl⟩ := Subgroup.mem_map.1 hs
    have hcomm : diagT k (Fin n) t * dg d' = dg d' * diagT k (Fin n) t := by
      show diagT k (Fin n) t * diagT k (Fin n) d' = diagT k (Fin n) d' * diagT k (Fin n) t
      rw [← map_mul, ← map_mul, mul_comm]
    have h2 : diagT k (Fin n) t = dg d' * diagT k (Fin n) t * (dg d')⁻¹ := by
      rw [← hcomm]
      group
    have hg : g = a * dg d * (b * a') * dg d' * b' := by
      have h0 : g = (a * dg d * b) * ((a * dg d * b)⁻¹ * g) := by group
      rw [h0, e]
      group
    rw [hg, eβ]
    refine ⟨a * (dg d * α * (dg d)⁻¹), (V.J n).mul_mem ha (V.N_le (conjN hd hα)),
      diagT k (Fin n) t * ((dg d')⁻¹ * γ * dg d') * b',
      (V.J n).mul_mem ((V.J n).mul_mem (V.TH_le hs) (V.Nm_le (conjNm hd' hγ))) hb', ?_⟩
    rw [dg_mul]
    nth_rewrite 1 [h2]
    group
end UpperTheory.V.Z.Sym.Sig
