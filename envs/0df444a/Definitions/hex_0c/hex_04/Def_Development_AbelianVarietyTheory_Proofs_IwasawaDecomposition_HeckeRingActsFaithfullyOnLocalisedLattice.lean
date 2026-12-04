-- Prove2me | Definitions.hex_0c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLattice
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeRingActsFaithfullyOnLocalisedLattice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:37.156513+00:00
-- url     : https://prove2.me/theorems/0c044e59-891b-546b-be39-42d9fecb4bf0
-- title:
--   Hecke Ring Acts Faithfully On Localised Lattice
-- statement:
--   Definitions and structural lemmas for Hecke Ring Acts Faithfully On Localised Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeRingActsFaithfullyOnLocalisedLattice.lean

import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_7d.hex_f0.Thm_Formalism_L2_NCov_W_le
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
namespace GlobalTheory.HeckeLocAct
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {B : LocBase0 H what₂}
theorem apply_eq_smul (hss : SemisimpleTw B) (i : LocT B) (ψ : hAlg B i →ₐ[OOf B i] OOf B i)
    {x : B.V (jOf B i) (wOf B i)} (hx : x ∈ NCov.W (hAlg B i) (NCov.pt ψ)) (t : hAlg B i) :
    (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) x =
      algebraMap (OOf B i) (FractionRing (OOf B i)) (ψ t) • x := by
  obtain ⟨t, ht⟩ := t
  induction ht using Algebra.adjoin_induction with
  | mem e he =>
    obtain ⟨v, k, hvk, rfl⟩ := he
    have h1 := NCov.W_le _ _ (⟨_, Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩⟩ : hAlg B i) hx
    have hs := hss (jOf B i) (wOf B i) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 v k hvk
    rw [hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace] at h1
    exact Module.End.mem_eigenspace_iff.1 h1
  | algebraMap r =>
    have e : ψ ⟨algebraMap (OOf B i) _ r, Subalgebra.algebraMap_mem _ r⟩ = r := ψ.commutes r
    rw [e]
    show (algebraMap (OOf B i) (Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) r) x = _
    rw [Module.algebraMap_end_apply, algebraMap_smul]
  | add a b ha hb iha ihb =>
    have e : ψ ⟨a + b, add_mem ha hb⟩ = ψ ⟨a, ha⟩ + ψ ⟨b, hb⟩ := map_add ψ ⟨a, ha⟩ ⟨b, hb⟩
    change a x = _ at iha
    change b x = _ at ihb
    show (a + b) x = _
    rw [e, LinearMap.add_apply, iha, ihb, map_add, add_smul]
  | mul a b ha hb iha ihb =>
    have e : ψ ⟨a * b, mul_mem ha hb⟩ = ψ ⟨a, ha⟩ * ψ ⟨b, hb⟩ := map_mul ψ ⟨a, ha⟩ ⟨b, hb⟩
    change a x = _ at iha
    change b x = _ at ihb
    show (a * b) x = _
    rw [e, Module.End.mul_apply, ihb, map_smul, iha, smul_smul, map_mul, mul_comm]
section Gen
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem mem_iSup₂_of_mapsTo {ι : Type*} (p : ι → Submodule K V) (P : ι → Prop) (f : Module.End K V)
    (h : ∀ a, P a → ∀ x ∈ p a, f x ∈ p a) {y : V} (hy : y ∈ ⨆ (a) (_ : P a), p a) : f y ∈ ⨆ (a) (_ : P a), p a := by
  have hle : (⨆ (a) (_ : P a), p a) ≤ (⨆ (a) (_ : P a), p a).comap f :=
    iSup₂_le fun a ha x hx => le_iSup₂ (f := fun a (_ : P a) => p a) a ha (h a ha x hx)
  exact hle hy
theorem eq_zero_of_iSup₂ {ι : Type*} (p : ι → Submodule K V) (P : ι → Prop) (f : Module.End K V)
    (h : ∀ a, P a → ∀ x ∈ p a, f x = 0) {y : V} (hy : y ∈ ⨆ (a) (_ : P a), p a) : f y = 0 := by
  have hle : (⨆ (a) (_ : P a), p a) ≤ LinearMap.ker f := iSup₂_le fun a ha x hx => h a ha x hx
  exact hle hy
end Gen
theorem mem_part (hss : SemisimpleTw B) (i : LocT B) (t : hAlg B i) {y : B.V (jOf B i) (wOf B i)}
    (hy : y ∈ partOf B i) : (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) y ∈ partOf B i :=
  mem_iSup₂_of_mapsTo (fun ψ : hAlg B i →ₐ[OOf B i] OOf B i => NCov.W (hAlg B i) (NCov.pt ψ)) (fun ψ => NCov.cls ψ = i.2.1) _
    (fun ψ _ z hz => by
      rw [apply_eq_smul hss i ψ hz t]
      exact Submodule.smul_mem _ _ hz) hy
theorem mem_off (hss : SemisimpleTw B) (i : LocT B) (t : hAlg B i) {y : B.V (jOf B i) (wOf B i)}
    (hy : y ∈ offOf B i) : (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) y ∈ offOf B i :=
  mem_iSup₂_of_mapsTo (fun ψ : hAlg B i →ₐ[OOf B i] OOf B i => NCov.W (hAlg B i) (NCov.pt ψ)) (fun ψ => NCov.cls ψ ≠ i.2.1) _
    (fun ψ _ z hz => by
      rw [apply_eq_smul hss i ψ hz t]
      exact Submodule.smul_mem _ _ hz) hy
theorem eq_zero_of_pts (hss : SemisimpleTw B) (i : LocT B) (t : hAlg B i) (ht : ∀ x : XOf B i, x.1 t = 0)
    {y : B.V (jOf B i) (wOf B i)} (hy : y ∈ partOf B i) :
    (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) y = 0 :=
  eq_zero_of_iSup₂ (fun ψ : hAlg B i →ₐ[OOf B i] OOf B i => NCov.W (hAlg B i) (NCov.pt ψ)) (fun ψ => NCov.cls ψ = i.2.1) _
    (fun ψ hψ z hz => by
      rw [apply_eq_smul hss i ψ hz t]
      by_cases hW : NCov.W (hAlg B i) (NCov.pt ψ) = ⊥
      · rw [hW] at hz
        rw [(Submodule.mem_bot _).1 hz, smul_zero]
      · rw [ht ⟨ψ, hψ, hW⟩, map_zero, zero_smul]) hy
theorem projOf_apply (hss : SemisimpleTw B) (hC : PartCompl B) (i : LocT B) (t : hAlg B i) (y : B.V (jOf B i) (wOf B i)) :
    ((projOf B hC i ((t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) y) : partOf B i) :
      B.V (jOf B i) (wOf B i)) = (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) (projOf B hC i y) := by
  have hq : y - ((projOf B hC i y : partOf B i) : B.V (jOf B i) (wOf B i)) ∈ offOf B i :=
    Submodule.sub_projection_mem (hC i) y
  have e : (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) y =
      (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) (projOf B hC i y) +
      (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) (y - (projOf B hC i y : B.V (jOf B i) (wOf B i))) := by
    rw [← map_add, add_sub_cancel]
  have h1 : projOf B hC i ((t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) (projOf B hC i y)) =
      ⟨_, mem_part hss i t (projOf B hC i y).2⟩ :=
    Submodule.projectionOnto_apply_of_mem_left (hC i) _
  have h2 : projOf B hC i ((t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i)))
      (y - (projOf B hC i y : B.V (jOf B i) (wOf B i)))) = 0 :=
    Submodule.projectionOnto_apply_of_mem_right (hC i) (mem_off hss i t hq)
  rw [e, map_add, h1, h2, add_zero]
def lat0 (i : LocT B) : Submodule (OOf B i) (B.V (jOf B i) (wOf B i)) :=
  Submodule.span (OOf B i) (B.iV (jOf B i) (wOf B i) '' latL B i)
theorem heckeGenerator_mapsTo_localisationLatticeSpan (hI : HeckeIntTw B) (i : LocT B) {v : HeightOneSpectrum (𝓞 H.E)} {k : ℕ}
    (hvk : GenAt0 H (what₂.places.resChar (wOf B i)) (B.Qw (wOf B i)) v k) {z : B.V (jOf B i) (wOf B i)}
    (hz : z ∈ lat0 i) : B.hK (jOf B i) (wOf B i) v k z ∈ lat0 i := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨F, c, hF, hc, he⟩ := hI (jOf B i) (wOf B i) i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2 v k hvk x hx
    rw [B.hK_def, he, map_sum]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [LinearMap.map_smulₛₗ]
    obtain ⟨o, ho⟩ := (B.ec_w (jOf B i) (wOf B i) (c y)).1 (hc y hy)
    rw [← ho, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, hF hy, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul o a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ ha
theorem heckeAlgebra_mapsTo_localisationLatticeSpan (hI : HeckeIntTw B) (i : LocT B) (t : hAlg B i) {z : B.V (jOf B i) (wOf B i)}
    (hz : z ∈ lat0 i) : (t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) z ∈ lat0 i := by
  obtain ⟨t, ht⟩ := t
  show t z ∈ lat0 i
  induction ht using Algebra.adjoin_induction generalizing z with
  | mem e he =>
    obtain ⟨v, k, hvk, rfl⟩ := he
    exact heckeGenerator_mapsTo_localisationLatticeSpan hI i hvk hz
  | algebraMap r =>
    rw [Module.algebraMap_end_apply]
    exact Submodule.smul_of_tower_mem _ r hz
  | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact Submodule.add_mem _ (ha hz) (hb hz)
  | mul a b _ _ ha hb => rw [Module.End.mul_apply]; exact ha (hb hz)
theorem projOf_mem (hC : PartCompl B) (i : LocT B) {z : B.V (jOf B i) (wOf B i)} (hz : z ∈ lat0 i) :
    projOf B hC i z ∈ MtSub B hC i := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul o a _ ha => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ ha
theorem mem_MtSub (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) (t : hAlg B i)
    {m : partOf B i} (hm : m ∈ MtSub B hC i) :
    (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) m, mem_part hss i t m.2⟩ : partOf B i) ∈
      MtSub B hC i := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x, hx, rfl⟩ := hm
    have e : (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i)))
        (projOf B hC i (B.iV (jOf B i) (wOf B i) x)), mem_part hss i t (projOf B hC i _).2⟩ : partOf B i) =
        projOf B hC i ((t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) (B.iV (jOf B i) (wOf B i) x)) :=
      Subtype.ext (projOf_apply hss hC i t _).symm
    rw [e]
    exact projOf_mem hC i (heckeAlgebra_mapsTo_localisationLatticeSpan hI i t (Submodule.subset_span ⟨x, hx, rfl⟩))
  | zero =>
    have e : (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ((0 : partOf B i) : B.V (jOf B i) (wOf B i)),
        mem_part hss i t (0 : partOf B i).2⟩ : partOf B i) = 0 := Subtype.ext (by simp)
    rw [e]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have e : (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ((a + b : partOf B i) : B.V (jOf B i) (wOf B i)),
        mem_part hss i t (a + b).2⟩ : partOf B i) =
        ⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) a, mem_part hss i t a.2⟩ +
        ⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) b, mem_part hss i t b.2⟩ :=
      Subtype.ext (by simp)
    rw [e]; exact Submodule.add_mem _ ha hb
  | smul o a _ ha =>
    have e : (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ((o • a : partOf B i) : B.V (jOf B i) (wOf B i)),
        mem_part hss i t (o • a).2⟩ : partOf B i) =
        o • (⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) a, mem_part hss i t a.2⟩ : partOf B i) :=
      Subtype.ext (by simp [Submodule.coe_smul_of_tower, LinearMap.map_smul_of_tower])
    rw [e]; exact Submodule.smul_mem _ _ ha
def resL (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) (t : hAlg B i) :
    Module.End (OOf B i) (MtSub B hC i) where
  toFun m := ⟨⟨(t : Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ((m : partOf B i) : B.V (jOf B i) (wOf B i)),
    mem_part hss i t (m : partOf B i).2⟩, mem_MtSub hss hI hC i t m.2⟩
  map_add' a b := by
    apply Subtype.ext; apply Subtype.ext
    simp
  map_smul' o a := by
    apply Subtype.ext; apply Subtype.ext
    simp [Submodule.coe_smul_of_tower, LinearMap.map_smul_of_tower]
def resA (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) :
    hAlg B i →ₐ[OOf B i] Module.End (OOf B i) (MtSub B hC i) where
  toFun := resL hss hI hC i
  map_one' := by ext m; rfl
  map_mul' a b := by ext m; rfl
  map_zero' := by ext m; rfl
  map_add' a b := by ext m; rfl
  commutes' r := by
    ext m
    show (algebraMap (OOf B i) (Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) r)
      ((m : partOf B i) : B.V (jOf B i) (wOf B i)) = _
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    simp [Submodule.coe_smul_of_tower]
def evA (i : LocT B) : hAlg B i →ₐ[OOf B i] (XOf B i → OOf B i) where
  toFun t x := x.1 t
  map_one' := by funext x; exact map_one x.1
  map_mul' a b := by funext x; exact map_mul x.1 a b
  map_zero' := by funext x; exact map_zero x.1
  map_add' a b := by funext x; exact map_add x.1 a b
  commutes' r := by funext x; exact x.1.commutes r
theorem evA_gen (i : LocT B) {v : HeightOneSpectrum (𝓞 H.E)} {k : ℕ}
    (hvk : GenAt0 H (lOf B i) (B.Qw (wOf B i)) v k) :
    evA i ⟨B.hK (jOf B i) (wOf B i) v k, Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩⟩ = hTfun B i v k := by
  funext x
  simp [evA, hTfun, dif_pos hvk]
theorem evA_mem (i : LocT B) (t : hAlg B i) : evA i t ∈ TOf B i := by
  have hle : (Algebra.adjoin (OOf B i) (((↑) : hAlg B i → Module.End (FractionRing (OOf B i)) (B.V (jOf B i) (wOf B i))) ⁻¹'
      {f | ∃ v k, GenAt0 H (what₂.places.resChar (wOf B i)) (B.Qw (wOf B i)) v k ∧ f = B.hK (jOf B i) (wOf B i) v k})).map (evA i) ≤
      TOf B i := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, k, hvk, he⟩ := hz
    have e : z = ⟨B.hK (jOf B i) (wOf B i) v k, Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩⟩ := Subtype.ext he
    rw [e, evA_gen i hvk]
    exact Algebra.subset_adjoin ⟨v, k, hvk, rfl⟩
  apply hle
  refine Subalgebra.mem_map.2 ⟨t, ?_, rfl⟩
  rw [Algebra.adjoin_adjoin_coe_preimage]
  exact Algebra.mem_top
def evT (i : LocT B) : hAlg B i →ₐ[OOf B i] TOf B i := (evA i).codRestrict (TOf B i) (evA_mem i)
theorem evT_surjective (i : LocT B) : Function.Surjective (evT i) := by
  intro f
  have hle : TOf B i ≤ (evA i).range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨v, k, hvk, rfl⟩
    exact ⟨_, evA_gen i hvk⟩
  obtain ⟨t, ht⟩ := hle f.2
  exact ⟨t, Subtype.ext ht⟩
def actR (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) :
    TOf B i →+* Module.End (OOf B i) (MtSub B hC i) :=
  RingHom.liftOfSurjective (evT i).toRingHom (evT_surjective i)
    ⟨(resA hss hI hC i).toRingHom, fun t ht => by
      rw [RingHom.mem_ker] at ht ⊢
      have h0 : ∀ x : XOf B i, x.1 t = 0 := fun x => congrFun (congrArg Subtype.val ht) x
      ext m
      exact eq_zero_of_pts hss i t h0 (m : partOf B i).2⟩
theorem actR_evT (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) (t : hAlg B i) :
    actR hss hI hC i (evT i t) = resA hss hI hC i t :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ t
def actA (hss : SemisimpleTw B) (hI : HeckeIntTw B) (hC : PartCompl B) (i : LocT B) :
    TOf B i →ₐ[OOf B i] Module.End (OOf B i) (MtSub B hC i) where
  toRingHom := actR hss hI hC i
  commutes' r := by
    have e : algebraMap (OOf B i) (TOf B i) r = evT i (algebraMap (OOf B i) (hAlg B i) r) := ((evT i).commutes r).symm
    show actR hss hI hC i (algebraMap (OOf B i) (TOf B i) r) = _
    rw [e, actR_evT, AlgHom.commutes]
end GlobalTheory.HeckeLocAct


