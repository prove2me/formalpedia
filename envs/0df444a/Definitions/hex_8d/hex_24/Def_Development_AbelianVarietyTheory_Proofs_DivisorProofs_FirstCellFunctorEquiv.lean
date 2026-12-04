-- Prove2me | Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:23:54.524563+00:00
-- url     : https://prove2.me/theorems/8d24743a-6381-50b1-9ef2-21abbc23940a
-- title:
--   First Cell Functor Equiv
-- statement:
--   Definitions and structural lemmas for First Cell Functor Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstCellFunctorEquiv.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_32.hex_25.Thm_Formalism_L2_Col_detChar_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ec.hex_83.Thm_Formalism_L2_NC_HC_At_mul
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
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
import Theorems.hex_06.hex_f7.Thm_GlobalTheory_DiagCell_mem_parab_of_single
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_EmptyFirstBlock_trueEquiv_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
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
import Theorems.hex_a9.hex_e6.Thm_GlobalTheory_OneBlockCell_deltaHalf_eq_one_of_single
import Theorems.hex_5d.hex_d0.Thm_GlobalTheory_OneBlockCell_mem_parab_of_single
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_OneBlockCell_val_valEquiv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_5c.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_cols
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_SmGL_continuous_leviTwo
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_6d.hex_79.Thm_GlobalTheory_SmGL_relEmb_apply
import Theorems.hex_59.hex_19.Thm_GlobalTheory_SmGL_relJac_mk
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] GlobalTheory.EmptyFirstBlock.trueEquiv_apply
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
attribute [local simp] GlobalTheory.OneBlockCell.val_valEquiv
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
namespace GlobalTheory.CellFirstDet
open DetProdCells
open scoped TensorProduct
def colTrueSigma (u v : ℕ) : (Σ i, Fin ((cellFirst u v).1 i true)) ≃ (Σ x, Two (Fin u) (Fin v) x) :=
  Equiv.sigmaCongrRight fun i => match i with
    | false => Equiv.refl _
    | true => Equiv.refl _
def cols (u v : ℕ) : ∀ j, (Σ i, Fin ((cellFirst u v).1 i j)) ≃ Two (Fin 1) (Fin (u + v)) j
  | false => (cellFirst u v).nonempty_cols.some false
  | true => (colTrueSigma u v).trans (two (stdSum rfl))
def what₂ (u v : ℕ) : ∀ i, (Σ j, Fin ((cellFirst u v).1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i :=
  (cellFirst u v).nonempty_rows.some
theorem modExp_bool (m : Bool → Type) [∀ a, Fintype (m a)] :
    modExp m false = Fintype.card (m true) ∧ modExp m true = -Fintype.card (m false) := by
  constructor <;> simp [modExp, Finset.sum_filter, Fintype.sum_bool]
theorem card_b (u v : ℕ) (i j : Bool) : Fintype.card (Fin ((cellFirst u v).1 i j)) = (cellFirst u v).1 i j :=
  Fintype.card_fin _
theorem modExp_rowF (u v : ℕ) : modExp (fun j => Fin ((cellFirst u v).1 false j)) false = u ∧
    modExp (fun j => Fin ((cellFirst u v).1 false j)) true = -1 := by
  obtain ⟨h1, h2⟩ := modExp_bool (fun j => Fin ((cellFirst u v).1 false j))
  exact ⟨h1.trans (by rw [card_b]; rfl), h2.trans (by rw [card_b]; rfl)⟩
theorem modExp_colT (u v : ℕ) : modExp (fun i => Fin ((cellFirst u v).1 i true)) false = v ∧
    modExp (fun i => Fin ((cellFirst u v).1 i true)) true = -u := by
  obtain ⟨h1, h2⟩ := modExp_bool (fun i => Fin ((cellFirst u v).1 i true))
  exact ⟨h1.trans (by rw [card_b]; rfl), h2.trans (by rw [card_b]; rfl)⟩
theorem modExp_two (u v : ℕ) : modExp (Two (Fin u) (Fin v)) false = v ∧
    modExp (Two (Fin u) (Fin v)) true = -u := by
  constructor <;> simp [modExp, Finset.sum_filter, Fintype.sum_bool]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
theorem det_eq_one_of_card {n : ℕ} (h : n = 0) (g : GL (Fin n) k) : GeneralLinearGroup.det g = 1 := by
  subst h
  ext
  simp [Matrix.det_isEmpty]
theorem extTensor_detRep_apply {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (χ ψ : kˣ →* ℂˣ) (g : GL a k × GL b k) (w : ℂ ⊗[ℂ] ℂ) :
    extTensor (detRep a χ) (detRep b ψ) g w =
      ((χ (GeneralLinearGroup.det g.1) * ψ (GeneralLinearGroup.det g.2) : ℂˣ) : ℂ) • w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [extTensor_tmul]
    simp only [detRep, ofChar_apply, detChar_apply, Units.val_mul]
    rw [← smul_eq_mul, ← smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, mul_comm]
    exact TensorProduct.smul_tmul' _ _ _
  | add x y hx hy => rw [map_add, hx, hy, smul_add]
variable (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
abbrev detPair : Representation ℂ (Levi k (Two (Fin (u + 1)) (Fin v))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
    (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom
theorem detPair_apply (g : Levi k (Two (Fin (u + 1)) (Fin v))) (w : ℂ ⊗[ℂ] ℂ) :
    detPair χ₁ χ₂ u v g w =
      ((χ₁ (GeneralLinearGroup.det (g false)) * χ₂ (GeneralLinearGroup.det (g true)) : ℂˣ) : ℂ) • w :=
  extTensor_detRep_apply χ₁ χ₂ _ w
theorem twKer_detPair : twKer (detPair χ₁ χ₂ u v) (relUnip k (what₂ u v)) 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨n, w, rfl⟩
  have h : ∀ i, GeneralLinearGroup.det ((n : Levi k (Two (Fin (u + 1)) (Fin v))) i) = 1 := fun i =>
    det_eq_one_of_mem_unipRad k (n.2 i trivial)
  rw [detPair_apply, h, h]
  simp
abbrev cellRep := (twist ((relJac (what₂ u v) (detPair χ₁ χ₂ u v)).comp
    (swapBlocks k (fun i j => Fin ((cellFirst u v).1 i j))))
      (relDeltaHalf k (fun j i => Fin ((cellFirst u v).1 i j)))).comp (relProj k (cols u v))
abbrev ltwo (p : relParab k (cols u v)) : Levi k (Two (Fin u) (Fin v)) :=
  leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 true, p.2 true trivial⟩
def kappa (p : relParab k (cols u v)) : ℂˣ :=
  (χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det (p.1 false)) *
    deltaHalf k (Two (Fin u) (Fin v)) (ltwo u v p) *
      ((χ₁ * absPow k (1 / 2)) (GeneralLinearGroup.det (ltwo u v p false)) *
        χ₂ (GeneralLinearGroup.det (ltwo u v p true)))
theorem cellRep_apply (p : relParab k (cols u v)) (w : Jacquet (detPair χ₁ χ₂ u v) (relUnip k (what₂ u v))) :
    cellRep χ₁ χ₂ u v p w = (kappa χ₁ χ₂ u v p : ℂ) • w := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  simp only [cellRep, MonoidHom.comp_apply, twist_apply]
  rw [relJac_mk, detPair_apply, Submodule.Quotient.mk_smul, smul_smul, smul_smul]
  congr 1
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  have hdet : ∀ i, GeneralLinearGroup.det (relEmb k (what₂ u v)
      (swapBlocks k (fun i j => Fin ((cellFirst u v).1 i j)) (relProj k (cols u v) p)) i) =
        GeneralLinearGroup.det (relProj k (cols u v) p true i) *
          GeneralLinearGroup.det (relProj k (cols u v) p false i) := fun i => by
    rw [relEmb_apply, det_leviEmb, Fintype.prod_bool]
    rfl
  have h0 : GeneralLinearGroup.det (relProj k (cols u v) p false true) = 1 := det_eq_one_of_card rfl _
  have hpf : GeneralLinearGroup.det (p.1 false) = GeneralLinearGroup.det (relProj k (cols u v) p false false) := by
    have := det_parab k (cols u v false) ⟨p.1 false, p.2 false trivial⟩
    rw [Fintype.prod_bool] at this
    refine this.trans ?_
    show GeneralLinearGroup.det (relProj k (cols u v) p false true) * _ = _
    rw [h0, one_mul]
    rfl
  have hrowT : deltaHalf k (fun j => Fin ((cellFirst u v).1 true j))
      (swapBlocks k (fun i j => Fin ((cellFirst u v).1 i j)) (relProj k (cols u v) p) true) = 1 :=
    OneBlockCell.deltaHalf_eq_one_of_single (n := fun j => (cellFirst u v).1 true j) true
      (fun j hj => by cases j; rfl; exact absurd rfl hj) _
  have hcolF : deltaHalf k (fun i => Fin ((cellFirst u v).1 i false)) (relProj k (cols u v) p false) = 1 :=
    OneBlockCell.deltaHalf_eq_one_of_single (n := fun i => (cellFirst u v).1 i false) false
      (fun i hi => by cases i; exact absurd rfl hi; rfl) _
  rw [relDeltaHalf_apply, relDeltaHalf_apply, Fintype.prod_bool, Fintype.prod_bool, hrowT, hcolF, hdet, hdet, h0,
    deltaHalf_apply, deltaHalf_apply, Fintype.prod_bool, Fintype.prod_bool, (modExp_rowF u v).1, (modExp_rowF u v).2,
    (modExp_colT u v).1, (modExp_colT u v).2]
  simp only [kappa, hpf, deltaHalf_apply, Fintype.prod_bool, (modExp_two u v).1, (modExp_two u v).2]
  have hB : GeneralLinearGroup.det (ltwo u v p false) = GeneralLinearGroup.det (relProj k (cols u v) p true false) := rfl
  have hC : GeneralLinearGroup.det (ltwo u v p true) = GeneralLinearGroup.det (relProj k (cols u v) p true true) := rfl
  have hs1 : GeneralLinearGroup.det ((swapBlocks k fun i j ↦ Fin ((cellFirst u v).1 i j)) (relProj k (cols u v) p) false true) =
    GeneralLinearGroup.det (relProj k (cols u v) p true false) := rfl
  have hs2 : GeneralLinearGroup.det ((swapBlocks k fun i j ↦ Fin ((cellFirst u v).1 i j)) (relProj k (cols u v) p) false false) =
    GeneralLinearGroup.det (relProj k (cols u v) p false false) := rfl
  rw [hB, hC, hs1, hs2]
  generalize GeneralLinearGroup.det (relProj k (cols u v) p false false) = A
  generalize GeneralLinearGroup.det (relProj k (cols u v) p true false) = B
  generalize GeneralLinearGroup.det (relProj k (cols u v) p true true) = C
  simp only [MonoidHom.mul_apply, map_mul, mul_one, one_mul, Int.cast_neg, Int.cast_natCast, Int.cast_one, neg_div,
    absPow_neg, MonoidHom.inv_apply]
  apply Units.ext
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv_rev, inv_inv]
  ring
abbrev rho2 : Representation ℂ (Levi k (Two (Fin u) (Fin v))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂)).comp
    (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom
abbrev theta : Jacquet (detPair χ₁ χ₂ u v) (relUnip k (what₂ u v)) ≃ₗ[ℂ] ℂ ⊗[ℂ] ℂ :=
  Submodule.quotEquivOfEqBot _ (twKer_detPair χ₁ χ₂ u v)
theorem mem_relParab_left (a : GL (Fin 1) k) :
    leviTwo k (Fin 1) (Fin (u + v)) (a, 1) ∈ relParab k (cols u v) := by
  intro j _
  cases j
  · exact DiagCell.mem_parab_of_single (n := fun i => (cellFirst u v).1 i false) (cols u v false) false
      (fun i hi => by cases i; exact absurd rfl hi; rfl) a
  · exact (parab k _).one_mem
theorem mem_relParab_right (q : GL (Fin (u + v)) k) (hq : q ∈ parab k (two (stdSum (rfl : u + v = u + v)))) :
    leviTwo k (Fin 1) (Fin (u + v)) (1, q) ∈ relParab k (cols u v) := by
  intro j _
  cases j
  · exact (parab k _).one_mem
  · exact hq
theorem kappa_left (a : GL (Fin 1) k) :
    kappa χ₁ χ₂ u v ⟨_, mem_relParab_left u v a⟩ =
      (χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det a) := by
  have h : ltwo u v ⟨_, mem_relParab_left u v a⟩ = 1 := map_one (leviProj k (two (stdSum (rfl : u + v = u + v))))
  simp only [kappa, h, map_one, Pi.one_apply, mul_one]
  rfl
theorem kappa_right (q : GL (Fin (u + v)) k) (hq : q ∈ parab k (two (stdSum (rfl : u + v = u + v)))) :
    kappa χ₁ χ₂ u v ⟨_, mem_relParab_right u v q hq⟩ =
      deltaHalf k (Two (Fin u) (Fin v)) (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨q, hq⟩) *
        ((χ₁ * absPow k (1 / 2)) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨q, hq⟩ false)) *
          χ₂ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨q, hq⟩ true))) := by
  have h : GeneralLinearGroup.det ((leviTwo k (Fin 1) (Fin (u + v)) (1, q)) false) = 1 := map_one _
  simp only [kappa, h, map_one, one_mul]
  rfl
abbrev CellSp := smoothPart (ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v))
abbrev ProdSp := IndSp (two (stdSum (rfl : u + v = u + v))) (rho2 χ₁ χ₂ u v)
theorem cell_left (F : CellSp χ₁ χ₂ u v) (a : GL (Fin 1) k) (y : GL (Fin (u + v)) k) :
    F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (a, y)) =
      ((χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det a) : ℂ) •
        F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y)) := by
  have h : leviTwo k (Fin 1) (Fin (u + v)) (a, y) =
      leviTwo k (Fin 1) (Fin (u + v)) (a, 1) * leviTwo k (Fin 1) (Fin (u + v)) (1, y) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  rw [h]
  refine (F.1.2 ⟨_, mem_relParab_left u v a⟩ _).trans ((cellRep_apply χ₁ χ₂ u v _ _).trans ?_)
  rw [kappa_left]
abbrev sigma2 := (twist (rho2 χ₁ χ₂ u v) (deltaHalf k (Two (Fin u) (Fin v)))).comp
  (leviProj k (two (stdSum (rfl : u + v = u + v))))
theorem sigma2_apply (q : parab k (two (stdSum (rfl : u + v = u + v)))) (w : ℂ ⊗[ℂ] ℂ) :
    sigma2 χ₁ χ₂ u v q w =
      ((deltaHalf k (Two (Fin u) (Fin v)) (leviProj k (two (stdSum (rfl : u + v = u + v))) q) *
        ((χ₁ * absPow k (1 / 2)) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) q false)) *
          χ₂ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) q true))) : ℂˣ) : ℂ) • w := by
  simp only [sigma2, MonoidHom.comp_apply, twist_apply]
  rw [extTensor_detRep_apply, smul_smul, ← Units.val_mul]
  rfl
def toIndFun (F : CellSp χ₁ χ₂ u v) : indSpace (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v) :=
  ⟨fun y => theta χ₁ χ₂ u v (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))), fun q y => by
      dsimp only
      have h : leviTwo k (Fin 1) (Fin (u + v)) (1, (q : GL (Fin (u + v)) k) * y) =
          leviTwo k (Fin 1) (Fin (u + v)) (1, q) * leviTwo k (Fin 1) (Fin (u + v)) (1, y) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one]
      have hF := (F.1.2 ⟨_, mem_relParab_right u v q q.2⟩ (leviTwo k (Fin 1) (Fin (u + v)) (1, y))).trans
        (cellRep_apply χ₁ χ₂ u v ⟨_, mem_relParab_right u v q q.2⟩ (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))))
      rw [h]
      refine (congrArg (theta χ₁ χ₂ u v) hF).trans ?_
      rw [sigma2_apply, map_smul]
      exact congrArg (fun c : ℂˣ => (c : ℂ) • theta χ₁ χ₂ u v (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))))
        (kappa_right χ₁ χ₂ u v q q.2)⟩
theorem toIndFun_apply (F : CellSp χ₁ χ₂ u v) (y : GL (Fin (u + v)) k) :
    (toIndFun χ₁ χ₂ u v F).1 y = theta χ₁ χ₂ u v (F.1.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, y))) := rfl
theorem ind_val_apply {G H W : Type} [Group G] [AddCommGroup W] [Module ℂ W] {P : Subgroup G}
    (σ : Representation ℂ P W) (g x : G) (f : indSpace P σ) : (ind P σ g f).1 x = f.1 (x * g) := rfl
theorem toIndFun_smooth (F : CellSp χ₁ χ₂ u v) :
    toIndFun χ₁ χ₂ u v F ∈ smoothPart (ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v)) := by
  refine mem_smoothPart_of_nhds ?_
  have hc : Continuous fun y : GL (Fin (u + v)) k => leviTwo k (Fin 1) (Fin (u + v)) (1, y) :=
    (continuous_leviTwo k).comp (Continuous.prodMk continuous_const continuous_id)
  have hF : IsOpen {g | ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v) g F.1 = F.1} := F.2
  have h0 : ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v) 1 F.1 = F.1 :=
    LinearMap.congr_fun (map_one (ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v))) F.1
  have h1 : {g | ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v) g F.1 = F.1} ∈
      nhds (leviTwo k (Fin 1) (Fin (u + v)) (1, 1)) := by
    have : leviTwo k (Fin 1) (Fin (u + v)) (1, 1) = 1 := map_one _
    rw [this]
    exact hF.mem_nhds h0
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds h1) fun y hy => ?_
  have hy' : ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v) (leviTwo k (Fin 1) (Fin (u + v)) (1, y)) F.1 =
    F.1 := hy
  show ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v) y (toIndFun χ₁ χ₂ u v F) =
    toIndFun χ₁ χ₂ u v F
  refine Subtype.ext (funext fun z => ?_)
  simp only [ind_val_apply, toIndFun_apply]
  have h2 := congrArg (fun f => f.1 (leviTwo k (Fin 1) (Fin (u + v)) (1, z))) hy'
  simp only [ind_val_apply] at h2
  refine congrArg (theta χ₁ χ₂ u v) ((congrArg F.1.1 ?_).trans h2)
  rw [← map_mul, Prod.mk_mul_mk, mul_one]
def ofIndFun (φ : ProdSp χ₁ χ₂ u v) : indSpace (relParab k (cols u v)) (cellRep χ₁ χ₂ u v) :=
  ⟨fun x => ((χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det (x false)) : ℂ) •
      (theta χ₁ χ₂ u v).symm (φ.1.1 (x true)), fun p x => by
    dsimp only
    have h1 : φ.1.1 ((p : Levi k (Two (Fin 1) (Fin (u + v)))) true * x true) =
        sigma2 χ₁ χ₂ u v ⟨(p : Levi k (Two (Fin 1) (Fin (u + v)))) true, p.2 true trivial⟩ (φ.1.1 (x true)) :=
      φ.1.2 ⟨(p : Levi k (Two (Fin 1) (Fin (u + v)))) true, p.2 true trivial⟩ (x true)
    have h2 : ((p : Levi k (Two (Fin 1) (Fin (u + v)))) * x) true = (p : Levi k (Two (Fin 1) (Fin (u + v)))) true * x true := rfl
    have h3 : ((p : Levi k (Two (Fin 1) (Fin (u + v)))) * x) false = (p : Levi k (Two (Fin 1) (Fin (u + v)))) false * x false := rfl
    rw [h2, h3, h1, sigma2_apply, cellRep_apply, map_smul, smul_smul, smul_smul, map_mul, map_mul]
    congr 1
    simp only [kappa, Units.val_mul]
    ring⟩
theorem ofIndFun_apply (φ : ProdSp χ₁ χ₂ u v) (x : Levi k (Two (Fin 1) (Fin (u + v)))) :
    (ofIndFun χ₁ χ₂ u v φ).1 x = ((χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det (x false)) : ℂ) •
      (theta χ₁ χ₂ u v).symm (φ.1.1 (x true)) := rfl
theorem ofIndFun_smooth (hχ₁ : IsSmoothChar χ₁) (φ : ProdSp χ₁ χ₂ u v) :
    ofIndFun χ₁ χ₂ u v φ ∈ smoothPart (ind (relParab k (cols u v)) (cellRep χ₁ χ₂ u v)) := by
  refine mem_smoothPart_of_nhds ?_
  have hχ : IsSmoothChar (detChar (Fin 1) (χ₁ * absPow k (-(u : ℂ) / 2))) :=
    (hχ₁.mul (isSmoothChar_of_isUnram (isUnram_absPow k _))).detChar
  have hφ : IsOpen {g | ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v) g φ.1 = φ.1} := φ.2
  have ho := (hχ.preimage (continuous_apply (A := fun j => GL (Two (Fin 1) (Fin (u + v)) j) k) false)).inter
    (hφ.preimage (continuous_apply (A := fun j => GL (Two (Fin 1) (Fin (u + v)) j) k) true))
  have h0 : ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v) 1 φ.1 = φ.1 :=
    LinearMap.congr_fun (map_one (ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v))) φ.1
  refine Filter.mem_of_superset (ho.mem_nhds ⟨MonoidHom.mem_ker.2 (map_one _), h0⟩) fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := hx
  have hx1' : (χ₁ * absPow k (-(u : ℂ) / 2)) (GeneralLinearGroup.det (x false)) = 1 := MonoidHom.mem_ker.1 hx1
  have hx2' : ind (parab k (two (stdSum (rfl : u + v = u + v)))) (sigma2 χ₁ χ₂ u v) (x true) φ.1 = φ.1 := hx2
  refine Subtype.ext (funext fun z => ?_)
  simp only [ind_val_apply, ofIndFun_apply]
  have h2 := congrArg (fun f => f.1 (z true)) hx2'
  simp only [ind_val_apply] at h2
  have h3 : (z * x) false = z false * x false := rfl
  have h4 : (z * x) true = z true * x true := rfl
  rw [h3, h4, h2, map_mul, map_mul, hx1', mul_one]
def cellEquiv (hχ₁ : IsSmoothChar χ₁) : CellSp χ₁ χ₂ u v ≃ₗ[ℂ] ProdSp χ₁ χ₂ u v where
  toFun F := ⟨toIndFun χ₁ χ₂ u v F, toIndFun_smooth χ₁ χ₂ u v F⟩
  invFun φ := ⟨ofIndFun χ₁ χ₂ u v φ, ofIndFun_smooth χ₁ χ₂ u v hχ₁ φ⟩
  map_add' F G := Subtype.ext (Subtype.ext (funext fun y => by
    simp only [Submodule.coe_add, Pi.add_apply, toIndFun_apply, map_add]))
  map_smul' c F := Subtype.ext (Subtype.ext (funext fun y => by
    simp only [Submodule.coe_smul, Pi.smul_apply, toIndFun_apply, map_smul, RingHom.id_apply]))
  left_inv F := Subtype.ext (Subtype.ext (funext fun x => by
    simp only [ofIndFun_apply, toIndFun_apply, LinearEquiv.symm_apply_apply]
    have hx : x = leviTwo k (Fin 1) (Fin (u + v)) (x false, x true) :=
      (MulEquiv.apply_symm_apply (leviTwo k (Fin 1) (Fin (u + v))) x).symm
    exact ((congrArg F.1.1 hx).trans (cell_left χ₁ χ₂ u v F (x false) (x true))).symm))
  right_inv φ := Subtype.ext (Subtype.ext (funext fun y => by
    simp only [ofIndFun_apply, toIndFun_apply]
    have e1 : (leviTwo k (Fin 1) (Fin (u + v)) (1, y)) false = 1 := rfl
    have e2 : (leviTwo k (Fin 1) (Fin (u + v)) (1, y)) true = y := rfl
    rw [e1, e2, map_one, map_one, Units.val_one, one_smul, LinearEquiv.apply_symm_apply]))
end GlobalTheory.CellFirstDet


