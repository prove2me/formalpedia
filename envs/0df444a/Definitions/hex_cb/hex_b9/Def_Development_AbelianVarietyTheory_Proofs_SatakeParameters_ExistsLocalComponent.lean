-- Prove2me | Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:21:25.389096+00:00
-- url     : https://prove2.me/theorems/cbb9db84-43c9-5084-8c64-b64a94bd06da
-- title:
--   Exists Local Component
-- statement:
--   Definitions and structural lemmas for Exists Local Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_NC_HC_At_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_0b.hex_12.Thm_Formalism_L2_Pj_FJ_exists_basis
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_QuadraticZeta_exists_basis
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
noncomputable section
namespace GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
section Completion
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
end Completion
section Adeles
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
theorem exists_imaginary (L : Type) [Field L] [NumberField L] [IsCMField L] :
    ∃ δ : 𝓞 L, (δ : L) ≠ 0 ∧ IsCMField.complexConj L (δ : L) = -(δ : L) := by
  have : ∃ y : 𝓞 L, IsCMField.complexConj L (y : L) ≠ y := by
    by_contra h
    push Not at h
    apply IsCMField.complexConj_ne_one L
    ext x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
    rw [map_div₀]
    exact congrArg₂ (· / ·) (h a) (h b)
  obtain ⟨y, hy⟩ := this
  refine ⟨y - IsCMField.ringOfIntegersComplexConj L y, ?_, ?_⟩
  · have : ((y - IsCMField.ringOfIntegersComplexConj L y : 𝓞 L) : L) = y - IsCMField.complexConj L y := by
      rw [← IsCMField.coe_ringOfIntegersComplexConj]; rfl
    rw [this]
    exact sub_ne_zero.2 hy.symm
  · have : ((y - IsCMField.ringOfIntegersComplexConj L y : 𝓞 L) : L) = y - IsCMField.complexConj L y := by
      rw [← IsCMField.coe_ringOfIntegersComplexConj]; rfl
    rw [this, map_sub, IsCMField.complexConj_apply_apply, neg_sub]
theorem exists_basis {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ) :
    ∃ b : Module.Basis (Fin 2) L⁺ L, b 0 = 1 ∧ b 1 = δ := by
  have hli : LinearIndependent L⁺ ![(1 : L), δ] := by
    rw [LinearIndependent.pair_iff]
    intro a t h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    have h' := congrArg (IsCMField.complexConj L) h
    rw [map_add, map_mul, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, map_one, hδ, map_zero] at h'
    have h1 : algebraMap L⁺ L a = 0 := by linear_combination (h + h') / 2
    have h2 : algebraMap L⁺ L t * δ = 0 := by linear_combination (h - h') / 2
    exact ⟨(map_eq_zero _).1 h1, (map_eq_zero _).1 ((mul_eq_zero.1 h2).resolve_right h0)⟩
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli ?_, ?_, ?_⟩
  · rw [Algebra.IsQuadraticExtension.finrank_eq_two L⁺ L]; simp
  · simp
  · simp
theorem exists_coords {F V A : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
    (b : Module.Basis (Fin 2) F V) (z : V ⊗[F] A) : ∃ x y : A, z = b 0 ⊗ₜ x + b 1 ⊗ₜ y := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul v a =>
    refine ⟨b.repr v 0 • a, b.repr v 1 • a, ?_⟩
    conv_lhs => rw [← b.sum_repr v]
    rw [Fin.sum_univ_two, add_tmul, smul_tmul, smul_tmul]
  | add z z' h h' =>
    obtain ⟨x, y, rfl⟩ := h
    obtain ⟨x', y', rfl⟩ := h'
    exact ⟨x + x', y + y', by rw [tmul_add, tmul_add]; abel⟩
theorem coords_eq_zero {F V A : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
    (b : Module.Basis (Fin 2) F V) {x y : A} (h : b 0 ⊗ₜ[F] x + b 1 ⊗ₜ[F] y = 0) : x = 0 ∧ y = 0 := by
  have h0 := congrArg ((TensorProduct.lid F A).toLinearMap ∘ₗ LinearMap.rTensor A (b.coord 0)) h
  have h1 := congrArg ((TensorProduct.lid F A).toLinearMap ∘ₗ LinearMap.rTensor A (b.coord 1)) h
  exact ⟨by simpa using h0, by simpa using h1⟩
theorem proj_tmul (s : SplitPlace L) (x : L) (a : AFplus L) : s.proj (x ⊗ₜ a) = s.i x * a s.v := rfl
theorem conj_tmul (x : L) (a : AFplus L) : conjAL L (x ⊗ₜ a) = IsCMField.complexConj L x ⊗ₜ a := rfl
theorem comp_tmul (u : HeightOneSpectrum (𝓞 L⁺)) (x : L) (a : AFplus L) : compAt L u (x ⊗ₜ a) = x ⊗ₜ a u := rfl
theorem adele_ext (s : SplitPlace L) {z z' : AL L} (h1 : s.proj z = s.proj z')
    (h2 : s.proj (conjAL L z) = s.proj (conjAL L z')) (h3 : ∀ u, u ≠ s.v → compAt L u z = compAt L u z') : z = z' := by
  obtain ⟨δ, h0, hδ⟩ := exists_imaginary L
  obtain ⟨b, hb0, hb1⟩ := exists_basis h0 hδ
  rw [← sub_eq_zero, ← map_sub] at h1
  rw [← sub_eq_zero, ← map_sub, ← map_sub] at h2
  have h3' : ∀ u, u ≠ s.v → compAt L u (z - z') = 0 := fun u hu => by rw [map_sub, h3 u hu, sub_self]
  rw [← sub_eq_zero]
  obtain ⟨x, y, hz⟩ := exists_coords b (z - z')
  rw [hz] at h1 h2 h3' ⊢
  have hd : s.i δ ≠ 0 := (map_ne_zero s.i).2 h0
  haveI : CharZero (s.v.adicCompletion L⁺) := charZero_of_injective_algebraMap (algebraMap L⁺ _).injective
  rw [map_add, proj_tmul, proj_tmul, hb0, hb1, map_one] at h1
  rw [map_add, map_add, conj_tmul, conj_tmul, proj_tmul, proj_tmul, hb0, hb1, map_one, map_one, hδ, map_neg] at h2
  have key : ∀ u, x u = 0 ∧ y u = 0 := by
    intro u
    by_cases hu : u = s.v
    · subst hu
      have hy : s.i δ * y s.v = 0 := by linear_combination (h1 - h2) / 2
      exact ⟨by linear_combination (h1 + h2) / 2, (mul_eq_zero.1 hy).resolve_left hd⟩
    · have := h3' u hu
      rw [map_add, comp_tmul, comp_tmul] at this
      exact coords_eq_zero b this
  have hx : x = 0 := FiniteAdeleRing.ext _ fun u => (key u).1
  have hy : y = 0 := FiniteAdeleRing.ext _ fun u => (key u).2
  rw [hx, hy]; simp
open Classical in

def single (v : HeightOneSpectrum (𝓞 L⁺)) (a : v.adicCompletion L⁺) : AFplus L :=
  ⟨Pi.single (M := fun u : HeightOneSpectrum (𝓞 L⁺) => u.adicCompletion L⁺) v a, by
    filter_upwards [(Set.finite_singleton v).compl_mem_cofinite] with u hu
    rw [Pi.single_eq_of_ne hu]
    exact zero_mem _⟩
theorem single_self (v : HeightOneSpectrum (𝓞 L⁺)) (a : v.adicCompletion L⁺) : single v a v = a := by
  classical
  exact Pi.single_eq_same (M := fun u : HeightOneSpectrum (𝓞 L⁺) => u.adicCompletion L⁺) v a
theorem single_ne {v u : HeightOneSpectrum (𝓞 L⁺)} (h : u ≠ v) (a : v.adicCompletion L⁺) : single v a u = 0 := by
  classical
  exact Pi.single_eq_of_ne (M := fun u : HeightOneSpectrum (𝓞 L⁺) => u.adicCompletion L⁺) h a
def pair (s : SplitPlace L) (δ : L) (a b : s.v.adicCompletion L⁺) : AL L :=
  1 ⊗ₜ single s.v ((a + b) / 2) + δ ⊗ₜ single s.v ((a - b) / (2 * s.i δ))
theorem proj_pair (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (a b : s.v.adicCompletion L⁺) : s.proj (pair s δ a b) = a := by
  have hd : s.i δ ≠ 0 := (map_ne_zero s.i).2 h0
  haveI : CharZero (s.v.adicCompletion L⁺) := charZero_of_injective_algebraMap (algebraMap L⁺ _).injective
  rw [pair, map_add, proj_tmul, proj_tmul, single_self, single_self, map_one]
  field_simp
  ring
theorem proj_conj_pair (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (a b : s.v.adicCompletion L⁺) : s.proj (conjAL L (pair s δ a b)) = b := by
  have hd : s.i δ ≠ 0 := (map_ne_zero s.i).2 h0
  haveI : CharZero (s.v.adicCompletion L⁺) := charZero_of_injective_algebraMap (algebraMap L⁺ _).injective
  rw [pair, map_add, map_add, conj_tmul, conj_tmul, proj_tmul, proj_tmul, single_self, single_self, map_one, map_one,
    hδ, map_neg]
  field_simp
  ring
theorem comp_pair (s : SplitPlace L) (δ : L) (a b : s.v.adicCompletion L⁺) {u : HeightOneSpectrum (𝓞 L⁺)} (h : u ≠ s.v) :
    compAt L u (pair s δ a b) = 0 := by
  rw [pair, map_add, comp_tmul, comp_tmul, single_ne h, single_ne h, tmul_zero, tmul_zero, add_zero]
theorem comp_conj_pair (s : SplitPlace L) (δ : L) (a b : s.v.adicCompletion L⁺) {u : HeightOneSpectrum (𝓞 L⁺)}
    (h : u ≠ s.v) : compAt L u (conjAL L (pair s δ a b)) = 0 := by
  rw [pair, map_add, map_add, conj_tmul, conj_tmul, comp_tmul, comp_tmul, single_ne h, single_ne h, tmul_zero, tmul_zero,
    add_zero]
end Adeles
section Group
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
open Matrix
theorem matrix_ext (s : SplitPlace L) {X Y : Matrix (Fin n) (Fin n) (AL L)} (h1 : X.map s.proj = Y.map s.proj)
    (h2 : X.map (s.proj.comp (conjAL L)) = Y.map (s.proj.comp (conjAL L)))
    (h3 : ∀ u, u ≠ s.v → X.map (compAt L u) = Y.map (compAt L u)) : X = Y := by
  ext i j
  exact adele_ext s (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
    fun u hu => congrFun (congrFun (h3 u hu) i) j
theorem map_conjT {R T : Type} [CommRing R] [CommRing T] (σ : R →+* R) (φ : R →+* T) (X : Matrix (Fin n) (Fin n) R) :
    (conjT σ X).map φ = (X.map (φ.comp σ))ᵀ := rfl
def liftMat (s : SplitPlace L) (δ : L) (g : GL (Fin n) (s.v.adicCompletion L⁺)) : Matrix (Fin n) (Fin n) (AL L) :=
  1 + Matrix.of fun i j => pair s δ ((g.val - 1) i j) (((g⁻¹).val - 1) j i)
theorem map_one_add {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T) (X : Matrix (Fin n) (Fin n) R) :
    (1 + X).map φ = 1 + X.map φ := by
  rw [← RingHom.mapMatrix_apply, map_add, map_one, RingHom.mapMatrix_apply]
theorem liftMat_proj (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (g : GL (Fin n) (s.v.adicCompletion L⁺)) :
    (liftMat s δ g).map s.proj = g.val := by
  rw [liftMat, map_one_add]
  ext i j
  simp [proj_pair s h0]
theorem liftMat_proj_conj (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (g : GL (Fin n) (s.v.adicCompletion L⁺)) :
    (liftMat s δ g).map (s.proj.comp (conjAL L)) = (g⁻¹).valᵀ := by
  rw [liftMat, map_one_add]
  ext i j
  simp [proj_conj_pair s h0 hδ, Matrix.one_apply, eq_comm]
theorem liftMat_comp (s : SplitPlace L) (δ : L) (g : GL (Fin n) (s.v.adicCompletion L⁺))
    {u : HeightOneSpectrum (𝓞 L⁺)} (h : u ≠ s.v) : (liftMat s δ g).map (compAt L u) = 1 := by
  rw [liftMat, map_one_add]
  ext i j
  simp [comp_pair s δ _ _ h]
theorem liftMat_comp_conj (s : SplitPlace L) (δ : L) (g : GL (Fin n) (s.v.adicCompletion L⁺))
    {u : HeightOneSpectrum (𝓞 L⁺)} (h : u ≠ s.v) : (liftMat s δ g).map ((compAt L u).comp (conjAL L)) = 1 := by
  rw [liftMat, map_one_add]
  ext i j
  simp [comp_conj_pair s δ _ _ h]
theorem comp_conj_conj {T : Type} [CommRing T] (φ : AL L →+* T) : (φ.comp (conjAL L)).comp (conjAL L) = φ :=
  RingHom.ext fun x => congrArg φ (conjAL_conjAL L x)
theorem liftMat_unitary (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (g : GL (Fin n) (s.v.adicCompletion L⁺)) : liftMat s δ g * conjT (conjAL L) (liftMat s δ g) = 1 := by
  refine matrix_ext s ?_ ?_ fun u hu => ?_
  · rw [Matrix.map_mul, map_conjT, liftMat_proj s h0, liftMat_proj_conj s h0 hδ, transpose_transpose, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, map_conjT, comp_conj_conj, liftMat_proj s h0, liftMat_proj_conj s h0 hδ, ← transpose_mul,
      Units.mul_inv, transpose_one, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, map_conjT, liftMat_comp s δ g hu, liftMat_comp_conj s δ g hu, transpose_one, mul_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
def liftG (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (g : GL (Fin n) (s.v.adicCompletion L⁺)) : GA L n :=
  ⟨⟨liftMat s δ g, conjT (conjAL L) (liftMat s δ g), liftMat_unitary s h0 hδ g,
    mul_eq_one_comm.1 (liftMat_unitary s h0 hδ g)⟩, liftMat_unitary s h0 hδ g⟩
theorem loc_liftG (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (g : GL (Fin n) (s.v.adicCompletion L⁺)) : s.loc n (liftG s h0 hδ g) = g :=
  Units.ext (liftMat_proj s h0 g)
theorem triv_liftG (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ)
    (g : GL (Fin n) (s.v.adicCompletion L⁺)) : TrivOutside {s.v} (liftG s h0 hδ g) :=
  fun _ hu => liftMat_comp s δ g hu
theorem triv_mul {T : Set (HeightOneSpectrum (𝓞 L⁺))} {x y : GA L n} (hx : TrivOutside T x) (hy : TrivOutside T y) :
    TrivOutside T (x * y) := fun u hu => by
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.map_mul, hx u hu, hy u hu, mul_one]
theorem eq_of_loc_eq (s : SplitPlace L) {x y : GA L n} (hx : TrivOutside {s.v} x) (hy : TrivOutside {s.v} y)
    (h : s.loc n x = s.loc n y) : x = y := by
  have h1 : x.1.val.map s.proj = y.1.val.map s.proj := congrArg Units.val h
  have inv : ∀ z : GA L n, z.1.val.map s.proj * (z.1.val.map (s.proj.comp (conjAL L)))ᵀ = 1 := fun z => by
    have hz : z.1.val * conjT (conjAL L) z.1.val = 1 := z.2
    rw [← map_conjT, ← Matrix.map_mul, hz, Matrix.map_one _ (map_zero _) (map_one _)]
  refine Subtype.ext (Units.ext (matrix_ext s h1 ?_ fun u hu => (hx u hu).trans (hy u hu).symm))
  have a := inv x
  rw [h1] at a
  exact transpose_injective (Matrix.right_inv_eq_right_inv a (inv y))
def liftHom (s : SplitPlace L) {δ : L} (h0 : δ ≠ 0) (hδ : IsCMField.complexConj L δ = -δ) :
    GL (Fin n) (s.v.adicCompletion L⁺) →* GA L n :=
  MonoidHom.mk' (liftG s h0 hδ) fun a b =>
    eq_of_loc_eq s (triv_liftG s h0 hδ _) (triv_mul (triv_liftG s h0 hδ _) (triv_liftG s h0 hδ _))
      (by rw [map_mul, loc_liftG, loc_liftG, loc_liftG])
end Group
end GlobalTheory.blockFieldPairProjections


