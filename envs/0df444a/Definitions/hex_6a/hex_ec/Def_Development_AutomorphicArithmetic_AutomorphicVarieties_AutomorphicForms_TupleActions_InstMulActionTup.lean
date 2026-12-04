-- Prove2me | Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T12:33:19.353826+00:00
-- url     : https://prove2.me/theorems/6aec77a6-1df7-5633-81ad-f8a9a87d0625
-- title:
--   Inst Mul Action Tup
-- statement:
--   Definitions and structural lemmas for Inst Mul Action Tup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/TupleActions/InstMulActionTup.lean

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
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
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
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
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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


set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
namespace UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
section Perm
variable (Γ : Type) [Group Γ]
def permC (X : Type) [MulAction Γ X] : Representation ℂ Γ (X →₀ ℂ) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (fun x : X => g • x)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [mul_smul]
abbrev PC (X : Type) [MulAction Γ X] : Rep.{0} ℂ Γ := Rep.of (permC Γ X)
variable {Γ}
@[simp] theorem permC_single {X : Type} [MulAction Γ X] (g : Γ) (x : X) (c : ℂ) :
    permC Γ X g (Finsupp.single x c) = Finsupp.single (g • x) c := by
  simp [permC]
def pmap {X Y : Type} [MulAction Γ X] [MulAction Γ Y] (f : X → Y) (hf : ∀ (g : Γ) x, f (g • x) = g • f x) :
    PC Γ X ⟶ PC Γ Y :=
  Rep.ofHom ⟨Finsupp.lmapDomain ℂ ℂ f, fun g => by ext x; simp [hf]⟩
@[simp] theorem pmap_single {X Y : Type} [MulAction Γ X] [MulAction Γ Y] (f : X → Y)
    (hf : ∀ (g : Γ) x, f (g • x) = g • f x) (x : X) (c : ℂ) :
    (pmap f hf).hom (Finsupp.single x c) = Finsupp.single (f x) c :=
  Finsupp.mapDomain_single
variable (Γ) in

def augC (X : Type) [MulAction Γ X] : PC Γ X ⟶ Rep.trivial ℂ Γ ℂ :=
  Rep.ofHom ⟨Finsupp.linearCombination ℂ (fun _ : X => (1 : ℂ)), fun g => by ext x; simp⟩
@[simp] theorem augC_single {X : Type} [MulAction Γ X] (x : X) (c : ℂ) :
    (augC Γ X).hom (Finsupp.single x c) = c := by
  change Finsupp.linearCombination ℂ (fun _ : X => (1 : ℂ)) (Finsupp.single x c) = c
  simp
variable (Γ) in

def FinOrb (X : Type) [MulAction Γ X] : Prop := ∃ R : Set X, R.Finite ∧ ∀ x : X, ∃ g : Γ, g • x ∈ R
end Perm
structure Cx (Γ I : Type) [Group Γ] [MulAction Γ I] where
  S : ∀ n, Set (Fin n → I)
  comp : ∀ {m n : ℕ} (f : Fin m → Fin n) (t : Fin n → I), t ∈ S n → t ∘ f ∈ S m
  smul : ∀ {n : ℕ} (g : Γ) (t : Fin n → I), t ∈ S n → (fun j => g • t j) ∈ S n
instance (Γ I : Type) [Group Γ] [MulAction Γ I] : Inhabited (Cx Γ I) :=
  ⟨⟨fun _ => Set.univ, fun _ _ _ => trivial, fun _ _ _ => trivial⟩⟩
namespace Cx
variable {Γ I : Type} [Group Γ] [MulAction Γ I] (K : Cx Γ I)
def Tup (p : ℕ) : Type := {t : Fin (p + 1) → I // t ∈ K.S (p + 1)}
instance (p : ℕ) : MulAction Γ (K.Tup p) where
  smul g t := ⟨fun j => g • t.1 j, K.smul g t.1 t.2⟩
  one_smul t := Subtype.ext (funext fun j => one_smul _ (t.1 j))
  mul_smul g k t := Subtype.ext (funext fun j => mul_smul g k (t.1 j))
def re {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) (t : K.Tup q) : K.Tup p := ⟨t.1 ∘ f, K.comp f t.1 t.2⟩
def reC {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) : PC Γ (K.Tup q) ⟶ PC Γ (K.Tup p) :=
  pmap (K.re f) (fun _ _ => rfl)
@[simp] theorem reC_single {p q : ℕ} (f : Fin (p + 1) → Fin (q + 1)) (t : K.Tup q) (c : ℂ) :
    (K.reC f).hom (Finsupp.single t c) = Finsupp.single (K.re f t) c := pmap_single _ _ _ _
def d (p : ℕ) : PC Γ (K.Tup (p + 1)) ⟶ PC Γ (K.Tup p) :=
  ∑ i : Fin (p + 2), ((-1 : ℂ) ^ (i : ℕ)) • K.reC i.succAbove
def alt (p : ℕ) : PC Γ (K.Tup p) ⟶ PC Γ (K.Tup p) :=
  (((p + 1).factorial : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin (p + 1)), (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℂ) • K.reC π
def ExactZ : Prop := ∀ m, KH.FaceExactTo K.Tup (fun _ i => K.re i.succAbove) m
def ExactC : Prop :=
  Function.Surjective (augC Γ (K.Tup 0)).hom ∧ Function.Exact (K.d 0).hom (augC Γ (K.Tup 0)).hom ∧
    ∀ p, Function.Exact (K.d (p + 1)).hom (K.d p).hom
end Cx
def ResOf : Prop :=
  ∀ (Γ : Type) [Group Γ] (X : ℕ → Rep.{0} ℂ Γ) (d : ∀ p, X (p + 1) ⟶ X p) (ε : X 0 ⟶ Rep.trivial ℂ Γ ℂ),
    (∀ p, Projective (X p)) → Function.Surjective ε.hom → Function.Exact (d 0).hom ε.hom →
    (∀ p, Function.Exact (d (p + 1)).hom (d p).hom) →
    ∃ P : ProjectiveResolution (Rep.trivial ℂ Γ ℂ), (∀ p, Nonempty (P.complex.X p ≅ X p)) ∧
      ∀ e : ∀ p, X p ⟶ X p, e 0 ≫ ε = ε → (∀ p, e (p + 1) ≫ d p = d p ≫ e p) →
        ∃ e' : P.complex ⟶ P.complex, e' ≫ P.π = P.π ∧ ∀ p, e p = 0 → e'.f p = 0
def VanishOf : Prop :=
  ∀ (Γ : Type) [Group Γ] (P : ProjectiveResolution (Rep.trivial ℂ Γ ℂ)) (e : P.complex ⟶ P.complex), e ≫ P.π = P.π →
    ∀ q, e.f q = 0 → ∀ A : Rep.{0} ℂ Γ, Module.rank ℂ (groupCohomology A q) = 0
def RankCohHom : Prop :=
  ∀ (Γ : Type) [Group Γ] (P : ProjectiveResolution (Rep.trivial ℂ Γ ℂ)) (q : ℕ) (X : Rep.{0} ℂ Γ),
    Nonempty (P.complex.X q ≅ X) → ∀ A : Rep.{0} ℂ Γ, Module.rank ℂ (groupCohomology A q) ≤ Module.rank ℂ (X ⟶ A)
def RankHomPerm : Prop :=
  ∀ (Γ X : Type) [Group Γ] [MulAction Γ X], FinOrb Γ X → ∃ c : ℕ, ∀ A : Rep.{0} ℂ Γ,
    Module.rank ℂ (PC Γ X ⟶ A) ≤ c * Module.rank ℂ A
def LiftEquiv : Prop :=
  ∀ (Γ X : Type) [Group Γ] [MulAction Γ X], (∀ x : X, Finite (MulAction.stabilizer Γ x)) →
    ∀ (A B : Rep.{0} ℂ Γ) (f : A ⟶ B), Function.Surjective f.hom → ∀ φ : X → B, (∀ (g : Γ) x, φ (g • x) = B.ρ g (φ x)) →
      ∃ ψ : X → A, (∀ (g : Γ) x, ψ (g • x) = A.ρ g (ψ x)) ∧ ∀ x, f.hom (ψ x) = φ x
def ProjPerm : Prop :=
  ∀ (Γ X : Type) [Group Γ] [MulAction Γ X], (∀ x : X, Finite (MulAction.stabilizer Γ x)) → Projective (PC Γ X)
def ExactBase : Prop :=
  ∀ (X Y Z : Type) (f : (X →₀ ℤ) →ₗ[ℤ] (Y →₀ ℤ)) (g : (Y →₀ ℤ) →ₗ[ℤ] (Z →₀ ℤ)) (f' : (X →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ))
    (g' : (Y →₀ ℂ) →ₗ[ℂ] (Z →₀ ℂ)),
    (∀ x y, f' (Finsupp.single x 1) y = (f (Finsupp.single x 1) y : ℤ)) →
    (∀ y z, g' (Finsupp.single y 1) z = (g (Finsupp.single y 1) z : ℤ)) → Function.Exact f g → Function.Exact f' g'
def ExactCOf : Prop := ∀ (Γ I : Type) [Group Γ] [MulAction Γ I] (K : Cx Γ I), K.ExactZ → K.ExactC
def PermSplit : Prop :=
  ∀ (n : ℕ) (j : Fin (n + 1)), ∃ e : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)), ∀ i τ,
    ((Equiv.Perm.sign (e (i, τ)) : ℤˣ) : ℤ) = (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * ((Equiv.Perm.sign τ : ℤˣ) : ℤ) ∧
      ∀ k, e (i, τ) (j.succAbove k) = i.succAbove (τ k)
def AltChain : Prop :=
  ∀ (Γ I : Type) [Group Γ] [MulAction Γ I] (K : Cx Γ I) (p : ℕ), K.alt (p + 1) ≫ K.d p = K.d p ≫ K.alt p
def AltZero : Prop :=
  ∀ (Γ I : Type) [Group Γ] [MulAction Γ I] (K : Cx Γ I), K.alt 0 = 𝟙 _ ∧
    ∀ p, (∀ t : K.Tup p, ¬ Function.Injective t.1) → K.alt p = 0
def DimBdd : Prop :=
  ∀ (Γ I : Type) [Group Γ] [MulAction Γ I] (K : Cx Γ I), FinOrb Γ (K.Tup 1) →
    (∀ t : K.Tup 0, Finite (MulAction.stabilizer Γ t)) →
    (∀ p (t : K.Tup p), Finite (MulAction.stabilizer Γ t)) ∧
      ∃ D : ℕ, ∀ p, D ≤ p → ∀ t : K.Tup p, ¬ Function.Injective t.1
def BddOfDeg : Prop :=
  ∀ (Γ : Type) [Group Γ], (∀ q, ∃ c : ℕ, ∀ A : Rep.{0} ℂ Γ, Module.rank ℂ (groupCohomology A q) ≤ c * Module.rank ℂ A) →
    (∃ D : ℕ, ∀ q, D ≤ q → ∀ A : Rep.{0} ℂ Γ, Module.rank ℂ (groupCohomology A q) = 0) → Bdd Γ
def BddCx : Prop :=
  ∀ (Γ I : Type) [Group Γ] [MulAction Γ I] (K : Cx Γ I), K.ExactZ → (∀ p, FinOrb Γ (K.Tup p)) →
    (∀ t : K.Tup 0, Finite (MulAction.stabilizer Γ t)) → Bdd Γ
def BddSub : Prop := ∀ (G : Type) [Group G] (S : Subgroup G), S.FiniteIndex → Bdd G → Bdd ↥S
def CoindRetract : Prop :=
  ∀ (G : Type) [Group G] (S : Subgroup G), S.FiniteIndex → ∀ A : Rep.{0} ℂ G,
    ∃ (π : A ⟶ Rep.coind S.subtype (Rep.res S.subtype A)) (ι : Rep.coind S.subtype (Rep.res S.subtype A) ⟶ A), π ≫ ι = 𝟙 A
def BddOver : Prop := ∀ (G : Type) [Group G] (S : Subgroup G), S.FiniteIndex → Bdd ↥S → Bdd G
def BddComm : Prop := ∀ (G : Type) [Group G] (Γ Λ : Subgroup G), Subgroup.Commensurable Γ Λ → Bdd ↥Λ → Bdd ↥Γ
def BddComplex : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ), Bdd (KT.Gm L N)
def FixOrb : Prop :=
  ∀ (G Z : Type) [Group G] [MulAction G Z] (σ : G →* G) (s : Z → Z), (∀ (g : G) z, s (g • z) = σ g • s z) →
    ∀ W : Set Z, (∀ z ∈ W, s z = z) → (∀ z ∈ W, Finite (MulAction.stabilizer G z)) →
      (∃ R : Set Z, R.Finite ∧ ∀ z ∈ W, ∃ g : G, g • z ∈ R) →
      ∃ R : Set Z, R.Finite ∧ ∀ z ∈ W, ∃ g : G, σ g = g ∧ g • z ∈ R
section Real
open UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
def IsConj (σ : 𝓞 L →+* 𝓞 L) : Prop := ∀ (w : InfinitePlace L) (x : 𝓞 L), embO w (σ x) = starRingEnd ℂ (embO w x)
def HR : Submodule ℝ (HS L N) where
  carrier := {h | ∀ w i j, (mat h w i j).im = 0}
  add_mem' := fun {a b} ha hb w i j => by
    rw [mat_add, Matrix.add_apply, Complex.add_im, ha w i j, hb w i j, add_zero]
  zero_mem' := fun w i j => by simp
  smul_mem' := fun c h hh w i j => by
    rw [mat_smul, Matrix.smul_apply, Complex.smul_im, hh w i j, smul_zero]
def qr (y : NZ L N) : ↥(HR L N) →L[ℝ] ℝ := (qc L N y).comp (HR L N).subtypeL
def Tr : Set ↥(HR L N) := {h | h.1 ∈ Psd L N}
variable {L N}
@[simp] theorem qr_apply (y : NZ L N) (h : ↥(HR L N)) : qr L N y h = q h.1 y.1 := rfl
def sLat (σ : 𝓞 L →+* 𝓞 L) (y : Lat L N) : Lat L N := fun a => σ (y a)
variable (N) in

def sGm (σ : 𝓞 L →+* 𝓞 L) : Gm L N →* Gm L N := Matrix.GeneralLinearGroup.map σ
variable (N) in

def Fix (σ : 𝓞 L →+* 𝓞 L) : Subgroup (Gm L N) := (sGm N σ).eqLocus (MonoidHom.id _)
end Real
open UpperTheory.V.KT
def RePart : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ → ∀ k : HS L N,
    ∃ k' : ↥(HR L N), (∀ y, q k'.1 y = (q k y + q k (sLat σ y)) / 2) ∧
      (k ∈ Psd L N → k'.1 ∈ Psd L N ∧ (k' = 0 → k = 0))
def ReInv : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ → (∀ x, σ (σ x) = x) ∧
    ∀ h ∈ HR L N, (∀ y, q h (sLat σ y) = q h y) ∧ ∀ g ∈ Fix N σ, g • h ∈ HR L N
def GoodRe : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ →
    ConeExtensionAcyclic.Good (qr L N) (Tr L N)
def ActRe : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ →
    ∃ _ : MulAction ↥(Fix N σ) (ConeExtensionAcyclic.Vert (qr L N)),
      (∀ (g : ↥(Fix N σ)) (v : ConeExtensionAcyclic.Vert (qr L N)), (g • v).1.1 = g.1 • v.1.1) ∧
      ∀ (n : ℕ) (g : ↥(Fix N σ)) (t : Fin n → ConeExtensionAcyclic.Vert (qr L N)), t ∈ ConeExtensionAcyclic.simp (qr L N) (Tr L N) n →
        (fun j => g • t j) ∈ ConeExtensionAcyclic.simp (qr L N) (Tr L N) n
def SpanRe : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ →
    ∀ (p : ℕ), ∀ t ∈ ConeExtensionAcyclic.simp (qr L N) (Tr L N) (p + 1), Spans {y : Lat L N | ∀ j, q (t j).1.1 y = 1}
open Pointwise in

def MinOrb : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N p : ℕ), ∃ R : Set (Fin (p + 1) → Set (Lat L N)), R.Finite ∧
    ∀ h : Fin (p + 1) → HS L N, (∀ j, h j ∈ Ry L N) → Spans {y : Lat L N | ∀ j, q (h j) y = 1} →
      ∃ g : Gm L N, g • (fun j => minVec (h j)) ∈ R
open Pointwise in

def MinStab : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ), ∀ h ∈ Ry L N, Spans (minVec h) →
    Finite (MulAction.stabilizer (Gm L N) (minVec h))
def OrbRe : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ → ∀ p : ℕ,
    ∃ R : Set (Fin (p + 1) → HS L N), R.Finite ∧ ∀ t ∈ ConeExtensionAcyclic.simp (qr L N) (Tr L N) (p + 1),
      ∃ g ∈ Fix N σ, (fun j => g • (t j).1.1) ∈ R
def BddFix : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] (N : ℕ) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ → Bdd ↥(Fix N σ)
def ExCM : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (_ : IsTotallyComplex L) (i : F →+* L) (s : L →+* L), (∀ (φ : L →+* ℂ) x, φ (s x) = starRingEnd ℂ (φ x)) ∧
      ∀ x : L, s x = x ↔ x ∈ i.range
def ExCMInt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ∃ (L : Type) (_ : Field L) (_ : NumberField L)
    (_ : IsTotallyComplex L) (i : 𝓞 F →+* 𝓞 L) (σ : 𝓞 L →+* 𝓞 L), IsConj L σ ∧ Function.Injective i ∧
      ∀ x : 𝓞 L, σ x = x ↔ x ∈ i.range
def FixEquiv : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B] (i : A →+* B) (σ : B →+* B) (N : ℕ), Function.Injective i →
    (∀ x : B, σ x = x ↔ x ∈ i.range) →
    Nonempty (↥((Matrix.GeneralLinearGroup.map (n := Fin N) σ).eqLocus (MonoidHom.id _)) ≃* GL (Fin N) A)
end UpperTheory.V.Af.BA


