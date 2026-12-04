-- Prove2me | Definitions.hex_2e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:01.359183+00:00
-- url     : https://prove2.me/theorems/2e5ccc89-fb88-50b4-b525-ab7cd0a35aa9
-- title:
--   Exists Level Group With Character At Type Places
-- statement:
--   Definitions and structural lemmas for Exists Level Group With Character At Type Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelGroupWithCharacterAtTypePlaces.lean

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_08.hex_07.Thm_Formalism_L2_NX_inLevG_one
import Theorems.hex_bb.hex_62.Thm_Formalism_L2_NX_inParah_one
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.LevGChar
section Reformulated
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
theorem proj_int (s : SplitPlace L) {z : AL L} (hz : z ∈ ALint L) :
    s.proj z ∈ s.v.adicCompletionIntegers (maximalRealSubfield L) := by
  have key : ALint L ≤ ((s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring).comap s.proj := by
    rw [ALint, Subring.closure_le]
    rintro y (⟨o, rfl⟩ | ⟨a, ha, rfl⟩)
    · show s.proj _ ∈ (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring
      have e : s.proj ((o : L) ⊗ₜ[maximalRealSubfield L] (1 : AFplus L)) = s.i (o : L) := by
        simp [SplitPlace.proj]
      rw [e]
      exact s.split_le_one o
    · show s.proj _ ∈ (s.v.adicCompletionIntegers (maximalRealSubfield L)).toSubring
      have e : s.proj ((1 : L) ⊗ₜ[maximalRealSubfield L] a) = a s.v := by
        simp only [SplitPlace.proj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, map_one,
          one_mul]
        rfl
      rw [e]
      exact ha s.v
  exact key hz
theorem locM_int (s : SplitPlace L) {κ : GAf L n} (h : κ ∈ Umax L n) (a b : Fin n) :
    NX.locM s κ a b ∈ s.v.adicCompletionIntegers (maximalRealSubfield L) := proj_int s (h a b)
theorem locM_mul (s : SplitPlace L) (κ κ' : GAf L n) : NX.locM s (κ * κ') = NX.locM s κ * NX.locM s κ' := by
  simp only [NX.locM, map_mul, Units.val_mul]
theorem locM_one (s : SplitPlace L) : NX.locM s (1 : GAf L n) = 1 := by
  simp only [NX.locM, map_one, Units.val_one]
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
end Reformulated
section Res
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
def intM (x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) : Matrix (Fin n) (Fin n) ↥(v.adicCompletionIntegers (maximalRealSubfield L)) := fun a b => ⟨x a b, hx a b⟩
theorem intM_map (x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) : (intM x hx).map (v.adicCompletionIntegers (maximalRealSubfield L)).subtype = x := rfl
theorem int_mul {x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (hy : ∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) :
    ∀ a b, (x * y) a b ∈ v.adicCompletionIntegers (maximalRealSubfield L) := fun a b => by
  have e : x * y = (intM x hx * intM y hy).map (v.adicCompletionIntegers (maximalRealSubfield L)).subtype := by rw [Matrix.map_mul, intM_map, intM_map]
  rw [e]
  exact ((intM x hx * intM y hy) a b).2
theorem intM_mul {x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (hy : ∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) :
    intM (x * y) (int_mul hx hy) = intM x hx * intM y hy := by
  refine Matrix.map_injective (f := (v.adicCompletionIntegers (maximalRealSubfield L)).subtype) Subtype.val_injective ?_
  beta_reduce
  rw [Matrix.map_mul, intM_map, intM_map, intM_map]
theorem res_zero (z : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : IsLocalRing.residue ↥(v.adicCompletionIntegers (maximalRealSubfield L)) z = 0 ↔ Valued.v (z : v.adicCompletion (maximalRealSubfield L)) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion (maximalRealSubfield L)) (WithZero (Multiplicative ℤ))))
theorem res_one (z : ↥(v.adicCompletionIntegers (maximalRealSubfield L))) : IsLocalRing.residue ↥(v.adicCompletionIntegers (maximalRealSubfield L)) z = 1 ↔ Valued.v ((z : v.adicCompletion (maximalRealSubfield L)) - 1) < 1 := by
  rw [← sub_eq_zero, ← map_one (IsLocalRing.residue ↥(v.adicCompletionIntegers (maximalRealSubfield L))), ← map_sub, res_zero]
  simp
def resM (x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) :
    Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField ↥(v.adicCompletionIntegers (maximalRealSubfield L))) := (intM x hx).map (IsLocalRing.residue ↥(v.adicCompletionIntegers (maximalRealSubfield L)))
theorem resM_mul {x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (hy : ∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) :
    resM (x * y) (int_mul hx hy) = resM x hx * resM y hy := by
  rw [resM, intM_mul, Matrix.map_mul]; rfl
theorem resM_zero {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (a b : Fin n) :
    resM x hx a b = 0 ↔ Valued.v (x a b) < 1 := res_zero _
theorem resM_one {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (a b : Fin n) :
    resM x hx a b = 1 ↔ Valued.v (x a b - 1) < 1 := res_one _
def bP (r : ℕ) (a : Fin n) : ℕ := if r ≤ (a : ℕ) then 1 else 0
def bG (r : ℕ) (a : Fin n) : ℕ := if (a : ℕ) < r then (a : ℕ) else r
theorem bt_parah {r : ℕ} {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : NX.InParah v r x) : (resM x hx.1).BlockTriangular (bP r) := by
  intro a b hab
  by_cases ha : r ≤ (a : ℕ) <;> by_cases hb : r ≤ (b : ℕ) <;> simp [bP, ha, hb] at hab
  exact (resM_zero hx.1 a b).2 (hx.2 a b ha (by omega))
theorem parah_of_bt {r : ℕ} {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (h : (resM x hx).BlockTriangular (bP r)) :
    NX.InParah v r x :=
  ⟨hx, fun a b ha hb => (resM_zero hx a b).1 (h (by simp only [bP]; rw [if_pos ha, if_neg (by omega)]; omega))⟩
theorem bt_levG {r : ℕ} {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : NX.InLevG v r x) : (resM x hx.1.1).BlockTriangular (bG r) := by
  intro a b hab
  refine (resM_zero hx.1.1 a b).2 ?_
  by_cases ha : (a : ℕ) < r <;> by_cases hb : (b : ℕ) < r <;> simp only [bG, ha, hb, if_true, if_false] at hab
  · exact (hx.2 a b ha hb).1 (by rw [Fin.lt_def]; exact hab)
  · omega
  · exact hx.1.2 a b (by omega) hb
  · omega
theorem levG_top_of_bt {r : ℕ} {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) (h : (resM x hx).BlockTriangular (bG r))
    (hd : ∀ a : Fin n, (a : ℕ) < r → resM x hx a a = 1) :
    ∀ a b : Fin n, (a : ℕ) < r → (b : ℕ) < r → (b < a → Valued.v (x a b) < 1) ∧ (a = b → Valued.v (x a b - 1) < 1) :=
  fun a b ha hb => ⟨fun hba => (resM_zero hx a b).1 (h (by simp only [bG]; rw [if_pos ha, if_pos hb]; exact hba)),
    fun hab => by subst hab; exact (resM_one hx a a).1 (hd a ha)⟩
theorem diag_mul {r : ℕ} {K : Type} [CommRing K] {M N : Matrix (Fin n) (Fin n) K} (hM : M.BlockTriangular (bG r))
    (hN : N.BlockTriangular (bG r)) (a : Fin n) (ha : (a : ℕ) < r) : (M * N) a a = M a a * N a a := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single a (fun c _ hc => ?_) (by simp)
  rcases lt_trichotomy (bG r c) (bG r a) with h | h | h
  · rw [hM h, zero_mul]
  · exfalso
    simp only [bG] at h
    split_ifs at h with h1 h2 <;> first | omega | exact hc (Fin.ext h)
  · rw [hN h, mul_zero]
end Res
section ResProofs
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
theorem resM_one_of {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))} {x : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))} (hx : ∀ a b, x a b ∈ v.adicCompletionIntegers (maximalRealSubfield L))
    (h : x = 1) : resM x hx = 1 := by
  subst h
  refine Matrix.ext fun a b => ?_
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq]
    exact (resM_one hx a a).2 (by simp)
  · rw [Matrix.one_apply_ne hab]
    exact (resM_zero hx a b).2 (by simp [Matrix.one_apply_ne hab])
variable {v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))}
theorem i_parah_mul (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InParah v r x → NX.InParah v r y → NX.InParah v r (x * y) := by
  intro hx hy
  refine parah_of_bt (int_mul hx.1 hy.1) ?_
  rw [resM_mul hx.1 hy.1]
  exact (bt_parah hx).mul (bt_parah hy)
theorem i_levG_mul (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    NX.InLevG v r x → NX.InLevG v r y → ∀ a b : Fin n, (a : ℕ) < r → (b : ℕ) < r →
      (b < a → Valued.v ((x * y) a b) < 1) ∧ (a = b → Valued.v ((x * y) a b - 1) < 1) := by
  intro hx hy
  refine levG_top_of_bt (int_mul hx.1.1 hy.1.1) ?_ ?_
  · rw [resM_mul hx.1.1 hy.1.1]; exact (bt_levG hx).mul (bt_levG hy)
  · intro a ha
    rw [resM_mul hx.1.1 hy.1.1, diag_mul (bt_levG hx) (bt_levG hy) a ha, (resM_one _ a a).2 ((hx.2 a a ha ha).2 rfl),
      (resM_one _ a a).2 ((hy.2 a a ha ha).2 rfl), one_mul]
theorem i_parah_inv (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    x * y = 1 → (∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) → NX.InParah v r x → NX.InParah v r y := by
  intro hxy hy hx
  refine parah_of_bt hy ?_
  have h1 : resM x hx.1 * resM y hy = 1 := by rw [← resM_mul]; exact resM_one_of _ hxy
  haveI : Invertible (resM x hx.1) := Matrix.invertibleOfIsUnitDet _ (Units.mkOfMulEqOne (resM x hx.1).det (resM y hy).det (by rw [← Matrix.det_mul, h1, Matrix.det_one])).isUnit
  rw [(Matrix.inv_eq_right_inv h1).symm]
  exact Matrix.blockTriangular_inv_of_blockTriangular (bt_parah hx)
theorem i_levG_inv (v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) (r : ℕ) (x y : Matrix (Fin n) (Fin n) (v.adicCompletion (maximalRealSubfield L))) :
    x * y = 1 → (∀ a b, y a b ∈ v.adicCompletionIntegers (maximalRealSubfield L)) → NX.InLevG v r x → ∀ a b : Fin n, (a : ℕ) < r → (b : ℕ) < r →
      (b < a → Valued.v (y a b) < 1) ∧ (a = b → Valued.v (y a b - 1) < 1) := by
  intro hxy hy hx
  have h1 : resM x hx.1.1 * resM y hy = 1 := by rw [← resM_mul]; exact resM_one_of _ hxy
  haveI : Invertible (resM x hx.1.1) := Matrix.invertibleOfIsUnitDet _ (Units.mkOfMulEqOne (resM x hx.1.1).det (resM y hy).det (by rw [← Matrix.det_mul, h1, Matrix.det_one])).isUnit
  have hbt : (resM y hy).BlockTriangular (bG r) := by
    rw [(Matrix.inv_eq_right_inv h1).symm]
    exact Matrix.blockTriangular_inv_of_blockTriangular (bt_levG hx)
  refine levG_top_of_bt hy hbt fun a ha => ?_
  have e := congrFun (congrFun h1 a) a
  rw [diag_mul (bt_levG hx) hbt a ha, (resM_one _ a a).2 ((hx.2 a a ha ha).2 rfl), one_mul, Matrix.one_apply_eq] at e
  exact e
end ResProofs
section ResProofs2
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
end ResProofs2
section ResRepProof
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end ResRepProof
section Tame
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end Tame
section Glob
variable (D : D7) (T : TwR D.LL0 D.nd)
open Classical in

def psiUnitT (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (i : T.Tw) (b : Bool) (u : G0g D.nd) :
    (FractionRing (T.O i))ˣ :=
  if h : u ∈ Formalism.IndefR.NX.U D.nd then psiUT D T θ i b ⟨u, h⟩ else 1
variable (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ)
open Classical in

def gU (i : T.Tw) (k : ℕ) (b : Bool) (kv : Σ kk : Fin 2, D.nd.PlG kk) (s : SplitPlace D.host.E)
    (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1))
    (τ : (ZMod (D.host.g kv.1))ˣ →* (FractionRing (T.O i))ˣ)
    (x : Matrix (Fin D.R.nV) (Fin D.R.nV) (s.v.adicCompletion (maximalRealSubfield D.host.E))) :
    (FractionRing (T.Ok i k))ˣ :=
  Units.map (toKkT D T i k).toMonoidHom (psiUnitT D T θ i b (Pi.mulSingle kv
    (NX.glOf (NX.redMat s.v red (NX.topR (Nat.le_add_right D.R.r D.R.t : D.R.r ≤ D.R.nV) x))))) *
  (if h : IsUnit (red (NX.intLift s.v (NX.detT D.R.r x))) then Units.map (toKkT D T i k).toMonoidHom (τ h.unit) else 1)
variable (i : T.Tw) (k : ℕ) (b : Bool) (kv : Σ kk : Fin 2, D.nd.PlG kk) (s : SplitPlace D.host.E)
    (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1))
    (τ : (ZMod (D.host.g kv.1))ˣ →* (FractionRing (T.O i))ˣ)
end Glob
section Lev
variable (D : D7)
def levJ (sp : PlE D.host → SplitPlace D.host.E) (QP DP : Finset (PlE D.host)) : Subgroup (GAf D.host.E D.R.nV) where
  carrier := {κ | κ ∈ Umax D.host.E D.R.nV ∧
    (∀ kv, NX.InLevG (sp (NX.pG D kv)).v D.R.r (NX.locM (sp (NX.pG D kv)) κ)) ∧
    (∀ P ∈ QP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ)) ∧
    (∀ P ∈ DP, NX.InParah (sp P).v D.R.r (NX.locM (sp P) κ))}
  mul_mem' := by
    rintro κ κ' ⟨h1, h2, h3, h4⟩ ⟨h1', h2', h3', h4'⟩
    refine ⟨mul_mem h1 h1', fun kv => ?_, fun P hP => ?_, fun P hP => ?_⟩
    · rw [locM_mul]
      exact ⟨i_parah_mul _ _ _ _ (h2 kv).1 (h2' kv).1, i_levG_mul _ _ _ _ (h2 kv) (h2' kv)⟩
    · rw [locM_mul]; exact i_parah_mul _ _ _ _ (h3 P hP) (h3' P hP)
    · rw [locM_mul]; exact i_parah_mul _ _ _ _ (h4 P hP) (h4' P hP)
  one_mem' := ⟨one_mem _, fun kv => by rw [locM_one]; exact NX.inLevG_one _ _,
    fun P _ => by rw [locM_one]; exact NX.inParah_one _ _, fun P _ => by rw [locM_one]; exact NX.inParah_one _ _⟩
  inv_mem' := by
    rintro κ ⟨h1, h2, h3, h4⟩
    have hinv : ∀ s : SplitPlace D.host.E, NX.locM s κ * NX.locM s κ⁻¹ = 1 := fun s => by
      rw [← locM_mul, mul_inv_cancel, locM_one]
    have hint : ∀ s : SplitPlace D.host.E, ∀ a b, NX.locM s κ⁻¹ a b ∈ s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) :=
      fun s => locM_int s (inv_mem h1)
    exact ⟨inv_mem h1, fun kv => ⟨i_parah_inv _ _ _ _ (hinv _) (hint _) (h2 kv).1,
      i_levG_inv _ _ _ _ (hinv _) (hint _) (h2 kv)⟩, fun P hP => i_parah_inv _ _ _ _ (hinv _) (hint _) (h3 P hP),
      fun P hP => i_parah_inv _ _ _ _ (hinv _) (hint _) (h4 P hP)⟩
variable (T : TwR D.LL0 D.nd)
def chiU (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (i : T.Tw) (j : ℕ) (b : Bool) (k : ℕ)
    (ψ : Formalism.ConjugateSelfDual.G D.host.E D.nd.Om →* (T.Ok i k)ˣ) (QP DP : Finset (PlE D.host)) (sp : PlE D.host → SplitPlace D.host.E)
    (redG : ∀ kv : (Σ kk : Fin 2, D.nd.PlG kk),
      (sp (NX.pG D kv)).v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod (D.host.g kv.1))
    (κ : GAf D.host.E D.R.nV) : (FractionRing (T.Ok i k))ˣ :=
  (∏ kv : (Σ kk : Fin 2, D.nd.PlG kk), gU D T θ i k b kv (sp (NX.pG D kv)) (redG kv) (tauT D T i j b kv)
      (NX.locM (sp (NX.pG D kv)) κ)) *
    (∏ P ∈ QP, Units.map (algebraMap (T.Ok i k) (FractionRing (T.Ok i k))).toMonoidHom
      (NX.tameVal ψ P 1 (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ))))) *
    (∏ P ∈ DP, Units.map (baseCoeffToExtFractionRing D T i k).toMonoidHom
      (NX.tameVal (T.delta i) P (if b then 1 else -1) (NX.resRep (sp P) P (NX.detT D.R.r (NX.locM (sp P) κ)))))
end Lev
end GlobalTheory.LevGChar


