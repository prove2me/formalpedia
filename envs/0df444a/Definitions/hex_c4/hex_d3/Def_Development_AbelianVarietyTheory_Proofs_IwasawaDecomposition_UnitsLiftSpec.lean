-- Prove2me | Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:09:46.13487+00:00
-- url     : https://prove2.me/theorems/c4d3b603-5b3e-5efb-b849-a88df91d065c
-- title:
--   Units Lift Spec
-- statement:
--   Definitions and structural lemmas for Units Lift Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitsLiftSpec.lean

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_dc.hex_e2.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdTie
import Definitions.hex_c9.hex_c5.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdStd
import Definitions.hex_ad.hex_34.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNdProj
import Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_9f.hex_d1.Thm_Formalism_L2_Fam_NPC_BaseC_ecC_w
import Theorems.hex_4a.hex_cc.Thm_Formalism_L2_Fam_NPC_BaseC_hLC_spec
import Theorems.hex_27.hex_fd.Thm_Formalism_L2_Fam_NPC_BaseC_iVC_basis
import Theorems.hex_71.hex_b1.Thm_Formalism_L2_Fam_NPC_exceptional_places_finite
import Theorems.hex_5f.hex_d9.Thm_Formalism_L2_Fam_NPC_locsC_mem
import Theorems.hex_bf.hex_1a.Thm_Formalism_L2_Fam_NPC_locsFin_of
import Theorems.hex_38.hex_b6.Thm_Formalism_L2_Fam_NPC_partCompl_of
import Theorems.hex_09.hex_cb.Thm_Formalism_L2_Fam_NPC_prMtC_latSpan
import Theorems.hex_f8.hex_03.Thm_Formalism_L2_Fam_NPC_prMtC_span
import Theorems.hex_f0.hex_1d.Thm_Formalism_L2_Fam_NPC_tSep
import Theorems.hex_ac.hex_5e.Thm_Formalism_L2_Fam_NPC_xFin_of
import Theorems.hex_43.hex_ff.Thm_Formalism_L2_Fam_NPC_xNe_of
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_e2.hex_b0.Thm_Formalism_L2_Host_ValLL0_toLL
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_78.hex_97.Thm_GlobalTheory_MemTame_exists_tameGenAt
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
noncomputable section
namespace GlobalTheory.HeckeLocN
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
def mt0 (M : MtFam D) : MtFam0 D.host D.what₂ := fun μ j h1 h2 =>
  { wt := (M μ j h1 h2).wt, J := (M μ j h1 h2).J, χ := (M μ j h1 h2).χ, J_open := (M μ j h1 h2).J_open,
    real := (M μ j h1 h2).real, real_inj := (M μ j h1 h2).real_inj, real_range := (M μ j h1 h2).real_range }
def plEmb (pl : PlSide D) : PlEmb D.what₂ where
  emb w := (pl.ι w).symm.toRingHom.comp D.what₂.embLL
  emb_w w x := pl.ι_w w x
def coefIn (pl : PlSide D) (Kx : ∀ (_ : ℕ) (w : D.what₂.places.Pl), Loc.FinExt (D.what₂.places.resChar w))
    (hKx : ∀ j w (x : D.what₂.LL), (plEmb pl).emb w x ∈ (Kx j w).1) : CoefIn D.what₂ :=
  ⟨plEmb pl, Kx, hKx⟩
def QOver (C : NChoice D) : Prop := ∀ w (v v' : PlE D.host), v ∈ C.Q w →
  (∃ v₀ : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)), NG.OverPl v v₀ ∧ NG.OverPl v' v₀) → v' ∈ C.Q w
def QConj (C : NChoice D) : Prop := ∀ w (v v' : PlE D.host), v' ∈ C.Q w → IsConjPl D.host v v' → v ∈ C.Q w
def nbase (M : MtFam D) (C : NChoice D) (hR : HeckeLift0 (mt0 M) C.Q) (X : CoefIn D.what₂)
    (hS : SplitK (mt0 M) C.Q hR X) (hO : QOver C) (hc : QConj C) : NLocBase D M where
  Oc := OcC X
  ec := ecC X
  ec_w := ecC_w X
  V := VC X
  iV := iVC X
  iV_basis := iVC_basis X
  Qc _ w := C.Q w
  hL := hLC (mt0 M) C.Q hR
  hL_def j w h1 h2 v k s ϖ hg hcj hu x := hLC_spec (mt0 M) C.Q hR j w v k h1 h2 hg s ϖ hcj hu x
  hK := hKC (mt0 M) C.Q hR X
  hK_def := hKC_def (mt0 M) C.Q hR X
  split j w v k hg := hS j w v k hg
  Qc_over _ w := hO w
  Qc_conj _ w := hc w
abbrev base (M : MtFam D) (C : NChoice D) (hR : HeckeLift0 (mt0 M) C.Q) (X : CoefIn D.what₂)
    (hS : SplitK (mt0 M) C.Q hR X) : LocBase0 D.host D.what₂ :=
  baseC (mt0 M) C.Q hR X hS
section Gen
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
def HeckeIntTw (B : LocBase0 H what₂) : Prop :=
  ∀ j w, 1 ≤ j → j ≤ R.m → what₂.muAt w ≠ what₂.mu0 → ∀ v k, GenAt0 H (what₂.places.resChar w) (B.Qw w) v k →
    ∀ x ∈ {x : what₂.MtL (what₂.muTw w) j | what₂.jMt (what₂.muTw w) j x ∈ (what₂.MtLat (what₂.muTw w) j).gen}, ∃ (F : Finset (what₂.MtL (what₂.muTw w) j)) (c : what₂.MtL (what₂.muTw w) j → what₂.LL),
      (↑F ⊆ {x : what₂.MtL (what₂.muTw w) j | what₂.jMt (what₂.muTw w) j x ∈ (what₂.MtLat (what₂.muTw w) j).gen}) ∧ (∀ y ∈ F, 0 ≤ what₂.places.val w (c y)) ∧ B.hL j w v k x = ∑ y ∈ F, c y • y
def SemisimpleTw (B : LocBase0 H what₂) : Prop :=
  ∀ j w, 1 ≤ j → j ≤ R.m → what₂.muAt w ≠ what₂.mu0 → ∀ v k, GenAt0 H (what₂.places.resChar w) (B.Qw w) v k →
    (B.hK j w v k).IsSemisimple
def ActHK (B : LocBase0 H what₂) (hs : HeckeStd0 B) (hd : FinDimV B) (hL : MtLoc B (partCompl_of hs hd))
    (hAct : ActEx B (partCompl_of hs hd)) : Prop :=
  ∀ (i : LocT B) v k, GenAt0 H (lOf B i) (B.Qw (wOf B i)) v k → ∀ z,
    PsiC B (partCompl_of hs hd) hL i
      (((actC B (partCompl_of hs hd) hAct i) (hTOf B i v k)).baseChange (FractionRing (OOf B i)) z) =
    B.hK (jOf B i) (wOf B i) v k (PsiC B (partCompl_of hs hd) hL i z)
end Gen
section Loc
variable (B0 : LocBase0 D.host D.what₂)
def chi1N (C : NChoice D) (tw : ∀ i : LocT B0, D.ntw.O0 (C.twI (wOf B0 i)) →+* OOf B0 i)
    (ps : ∀ i : LocT B0, G D.host.E D.nd.Om →* (OOf B0 i)ˣ) (i : LocT B0) : G D.host.E D.nd.Om →* (OOf B0 i)ˣ :=
  (Units.map (tw i).toMonoidHom).comp (D.ntw.chi1 (C.twI (wOf B0 i)) (jOf B0 i) (C.sd (wOf B0 i))) * ps i
def chiN (C : NChoice D) (tw : ∀ i : LocT B0, D.ntw.O0 (C.twI (wOf B0 i)) →+* OOf B0 i)
    (ps : ∀ i : LocT B0, G D.host.E D.nd.Om →* (OOf B0 i)ˣ) (i : LocT B0) (c : ℕ) :
    G D.host.E D.nd.Om →* (OOf B0 i)ˣ :=
  haveI : Fact (lOf B0 i).Prime := ⟨D.what₂.places.resChar_prime _⟩
  letI : Algebra ℤ_[lOf B0 i] (OOf B0 i) := B0.algOc _ _
  chi1N B0 C tw ps i * ((Units.map (algebraMap ℤ_[lOf B0 i] (OOf B0 i)).toMonoidHom).comp
    (cycZ (F := D.host.E) (Ω := D.nd.Om) (lOf B0 i))) ^ (-((c : ℤ) - 1))
theorem chiN_one (C : NChoice D) (tw : ∀ i : LocT B0, D.ntw.O0 (C.twI (wOf B0 i)) →+* OOf B0 i)
    (ps : ∀ i : LocT B0, G D.host.E D.nd.Om →* (OOf B0 i)ˣ) (i : LocT B0) : chiN B0 C tw ps i 1 = chi1N B0 C tw ps i := by
  simp [chiN]
end Loc
def gamN (D : D7) (v : PlE D.host) : G D.host.E D.nd.Om := by
  classical
  exact if h : ∃ kv : (Σ k, D.nd.PlG k), D.naut.plGw kv.1 kv.2 = v then D.ntypes.tg h.choose.1 h.choose.2
    else if h' : ∃ γ : G D.host.E D.nd.Om, TameGenAt (D.nd.plOm.1 v) γ then h'.choose else 1
def PlGwDisj (D : D7) : Prop := ∀ k k' v v', D.naut.plGw k v = D.naut.plGw k' v' → k = k'
theorem exists_tame (D : D7) (v : PlE D.host) : ∃ γ : G D.host.E D.nd.Om, TameGenAt (D.nd.plOm.1 v) γ :=
  GlobalTheory.MemTame.exists_tameGenAt D.host.E D.nd.Om v (D.nd.plOm.1 v) (D.nd.plOm.2 v)
theorem gamN_gen (D : D7) (v : PlE D.host) : TameGenAt (D.nd.plOm.1 v) (gamN D v) := by
  classical
  unfold gamN
  split_ifs with h h'
  · have := D.ntypes.tg_gen h.choose.1 h.choose.2
    rwa [h.choose_spec] at this
  · exact h'.choose_spec
  · exact absurd (exists_tame D v) h'
section Build
variable (B0 : LocBase0 D.host D.what₂) (C : NChoice D)
set_option synthInstance.maxHeartbeats 400000 in

def mkX (hs : HeckeStd0 B0) (hd : FinDimV B0) (hL : MtLoc B0 (partCompl_of hs hd))
    (hMF : ∀ i, Module.Free (OOf B0 i) (MtSub B0 (partCompl_of hs hd) i))
    (hMFin : ∀ i, Module.Finite (OOf B0 i) (MtSub B0 (partCompl_of hs hd) i)) (hTL : ∀ i, IsLocalRing (TOf B0 i))
    (hAct : ActEx B0 (partCompl_of hs hd))
    (hEig : ∀ i x, heckeEig (TOf B0 i) (actC B0 (partCompl_of hs hd) hAct i) x ≠ ⊥)
    (tw : ∀ i : LocT B0, D.ntw.O0 (C.twI (wOf B0 i)) →+* OOf B0 i)
    (ps : ∀ i : LocT B0, G D.host.E D.nd.Om →* (OOf B0 i)ˣ)
    (hChi : ∀ i c, Continuous (fun g => ((chiN B0 C tw ps i c g : (OOf B0 i)ˣ) : OOf B0 i)))
    (hSQs : ∀ i v, v ∈ (exceptional_places_finite D.host (lOf B0 i)).toFinset ∨ v ∈ B0.Qw (wOf B0 i) → IsSplitPl D.host v)
    (hSQd : ∀ i, Disjoint (exceptional_places_finite D.host (lOf B0 i)).toFinset (B0.Qw (wOf B0 i)))
    (hQl : ∀ w v, v ∈ B0.Qw w → v ∉ placesOver D.host.E (D.what₂.places.resChar w))
    (hRam : ∀ i, ∀ v ∈ B0.Qw (wOf B0 i), ∃ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), chi1N B0 C tw ps i g ≠ 1)
    (hI : OsInt B0) (hBF : ∀ i, Module.Free (OOf B0 i) (BjC B0 hI i)) : LocNd (lay0 D) where
  Loc := LocT B0
  l := lOf B0
  lPrime i := ⟨D.what₂.places.resChar_prime _⟩
  j := jOf B0
  j_range i := ⟨i.2.2.2.1, i.2.2.2.2.1⟩
  mu i := D.what₂.muTw (wOf B0 i)
  w := wOf B0
  w_l _ := rfl
  mu_w _ := rfl
  w_tw i := i.2.2.2.2.2
  locs := locsC B0 (locsFin_of hs hd)
  locs_mem := locsC_mem B0 (locsFin_of hs hd)
  O := OOf B0
  algO i := B0.algOc _ _
  finO i := B0.finOc _ _
  O_adic i := B0.Oc_adic _ _
  O_complete i := B0.Oc_complete _ _
  embK i := B0.ec _ _
  embK_w i := B0.ec_w _ _
  X := XOf B0
  finX i := @Fintype.ofFinite _ (xFin_of hs hd i)
  neX := xNe_of hs hd
  T := TOf B0
  T_local := hTL
  T_sep := tSep (B := B0)
  Mt i := MtSub B0 (partCompl_of hs hd) i
  freeMt := hMF
  finMt := hMFin
  act := actC B0 (partCompl_of hs hd) hAct
  act_inj i := (hAct i).choose_spec.1
  prMt := prMtC B0 (partCompl_of hs hd) hL
  prMt_span := prMtC_span B0 (partCompl_of hs hd) hL
  prMt_lat := prMtC_latSpan B0 (partCompl_of hs hd) hL
  eig_ne := hEig
  chi := chiN B0 C tw ps
  chi_cont := hChi
  chi_def i c _ _ := by rw [chiN_one]; rfl
  s0 i := if lOf B0 i = 2 then D.host.QS.factorization 2 else max 1 (D.host.QS.factorization (lOf B0 i))
  restNLevelExponent_of_odd i hl := if_neg hl
  restNLevelExponent_of_two i hl := if_pos hl
  S i := (exceptional_places_finite D.host (lOf B0 i)).toFinset
  Q i := B0.Qw (wOf B0 i)
  SQ_split := hSQs
  SQ_disj := hSQd
  SQ_l i v hv := by
    rcases hv with hv | hv
    · rw [Set.Finite.mem_toFinset] at hv; exact hv.2
    · exact hQl _ v hv
  S_def i v := by rw [Set.Finite.mem_toFinset]; rfl
  hT := hTOf B0
  T_gen i := tGen B0 (exceptional_places_finite D.host) i
  gam0 _ v := gamN D v
  locNd_chebotarevPlace_mem _ v := (gamN_gen D v).1
  restN_tameGenerator_generates _ v _ := gamN_gen D v
  chi_ram_Q i v hv := by rw [chiN_one]; exact hRam i v hv
  Bj := BjC B0 hI
  freeBj := hBF
end Build
section Tw
variable (B0 : LocBase0 D.host D.what₂) (C : NChoice D) (hs : HeckeStd0 B0) (hd : FinDimV B0)
  (hL : MtLoc B0 (partCompl_of hs hd))
  (hMF : ∀ i, Module.Free (OOf B0 i) (MtSub B0 (partCompl_of hs hd) i))
  (hMFin : ∀ i, Module.Finite (OOf B0 i) (MtSub B0 (partCompl_of hs hd) i))
  (hTL : ∀ i, IsLocalRing (TOf B0 i)) (hAct : ActEx B0 (partCompl_of hs hd))
  (hEig : ∀ i x, heckeEig (TOf B0 i) (actC B0 (partCompl_of hs hd) hAct i) x ≠ ⊥)
  (tw : ∀ i : LocT B0, D.ntw.O0 (C.twI (wOf B0 i)) →+* OOf B0 i)
  (ps : ∀ i : LocT B0, G D.host.E D.nd.Om →* (OOf B0 i)ˣ)
  (hChi : ∀ i c, Continuous (fun g => ((chiN B0 C tw ps i c g : (OOf B0 i)ˣ) : OOf B0 i)))
  (hSQs : ∀ i v, v ∈ (exceptional_places_finite D.host (lOf B0 i)).toFinset ∨ v ∈ B0.Qw (wOf B0 i) → IsSplitPl D.host v)
  (hSQd : ∀ i, Disjoint (exceptional_places_finite D.host (lOf B0 i)).toFinset (B0.Qw (wOf B0 i)))
  (hQl : ∀ w v, v ∈ B0.Qw w → v ∉ placesOver D.host.E (D.what₂.places.resChar w))
  (hRam : ∀ i, ∀ v ∈ B0.Qw (wOf B0 i), ∃ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), chi1N B0 C tw ps i g ≠ 1)
  (hI : OsInt B0) (hBF : ∀ i, Module.Free (OOf B0 i) (BjC B0 hI i))
set_option synthInstance.maxHeartbeats 400000 in

def mkT
    (hTwE : ∀ (a : LocT B0) (x : D.LL0) (y : D.ntw.O0 (C.twI (wOf B0 a))),
      algebraMap (D.ntw.O0 (C.twI (wOf B0 a))) (FractionRing (D.ntw.O0 (C.twI (wOf B0 a)))) y =
        (if C.sd (wOf B0 a) then D.ntw.emb0 (C.twI (wOf B0 a)) else D.ntw.emb0b (C.twI (wOf B0 a))) x →
      B0.ec (jOf B0 a) (wOf B0 a) (x : D.what₂.LL) = algebraMap (OOf B0 a) (FractionRing (OOf B0 a)) (tw a y))
    (hOrd : ∀ a g, ∃ n : ℕ, ps a g ^ (lOf B0 a ^ n) = 1)
    (hOpen : ∀ a, IsOpen ((ps a).ker : Set (G D.host.E D.nd.Om)))
    (hAnti : ∀ a, AntiHom D.ntw.cc (ps a))
    (hRamP : ∀ a, RamExactly (ps a) (↑(B0.Qw (wOf B0 a)) : Set (HeightOneSpectrum (𝓞 D.host.E))))
    (hPl : ∀ a v, v ∈ placesOver D.host.E (lOf B0 a) → ∀ A : ValuationSubring D.nd.Om, IsPlaceOver A v →
      ∀ σ ∈ Dec (F := D.host.E) A, ps a σ = 1) :
    LocTw (mkX B0 C hs hd hL hMF hMFin hTL hAct hEig tw ps hChi hSQs hSQd hQl hRam hI hBF) where
  twOf a := C.twI (wOf B0 a)
  twSide a := C.sd (wOf B0 a)
  twOf_l a := C.twI_l _
  twist₂ := tw
  twO_emb := hTwE
  psiL := ps
  psiL_ord := hOrd
  psiL_open := hOpen
  psiL_anti := hAnti
  psiL_ram := hRamP
  psiL_l := hPl
  chi_tw a := chiN_one B0 C tw ps a
end Tw
def unitsLift {Γ O : Type} [Group Γ] [CommRing O] [IsDomain O] (f : Γ →* (FractionRing O)ˣ)
    (h : ∀ g, ∃ u : Oˣ, algebraMap O (FractionRing O) u = f g) : Γ →* Oˣ where
  toFun g := (h g).choose
  map_one' := by
    ext
    apply IsFractionRing.injective O (FractionRing O)
    rw [(h 1).choose_spec]
    simp
  map_mul' a b := by
    ext
    apply IsFractionRing.injective O (FractionRing O)
    rw [(h (a * b)).choose_spec, Units.val_mul, map_mul (algebraMap O (FractionRing O)), (h a).choose_spec, (h b).choose_spec]
    simp
def iqC (X : CoefIn D.what₂) (j : ℕ) (w : D.what₂.places.Pl) : FractionRing (OcC X j w) →+* Qbar (D.what₂.places.resChar w) :=
  (X.Kx j w).1.val.toRingHom.comp (FractionRing.algEquiv ↥(Loc.OL (X.Kx j w)) ↥(X.Kx j w).1).toRingEquiv.toRingHom
def BigOk (pl : PlSide D) (X : CoefIn D.what₂) (big : D.what₂.places.Pl → Finset ℂ) : Prop :=
  ∀ j w, ∀ z ∈ big w, ∃ x, pl.ι w (iqC X j w x) = z
def TwEmb (C : NChoice D) (X : CoefIn D.what₂) (twC : ∀ j w, D.ntw.O0 (C.twI w) →+* OcC X j w) : Prop :=
  ∀ j w, TwistedAt D w → ∀ (x : D.LL0) (y : D.ntw.O0 (C.twI w)),
    algebraMap (D.ntw.O0 (C.twI w)) (FractionRing (D.ntw.O0 (C.twI w))) y =
      (if C.sd w then D.ntw.emb0 (C.twI w) else D.ntw.emb0b (C.twI w)) x →
    ecC X j w (x : D.what₂.LL) = algebraMap (OcC X j w) (FractionRing (OcC X j w)) (twC j w y)
def TwAlgAt (C : NChoice D) (X : CoefIn D.what₂) (j : ℕ) (w : D.what₂.places.Pl) (f : D.ntw.O0 (C.twI w) →+* OcC X j w) : Prop :=
  haveI : Fact (D.ntw.l (C.twI w)).Prime := D.ntw.lPrime (C.twI w)
  ∀ (z : ℤ_[D.ntw.l (C.twI w)]) (z' : ℤ_[D.what₂.places.resChar w]), HEq z z' →
    f (@algebraMap _ (D.ntw.O0 (C.twI w)) _ _ (D.ntw.algO0 (C.twI w)) z) = algebraMap _ (OcC X j w) z'
def TwRdAt (C : NChoice D) (X : CoefIn D.what₂) (j : ℕ) (w : D.what₂.places.Pl) (f : D.ntw.O0 (C.twI w) →+* OcC X j w) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (τ : FractionRing (OcC X j w) →+* Ω) (ι : FractionRing (C.Oe w) →+* Ω),
    (∀ y, τ (algebraMap (OcC X j w) (FractionRing (OcC X j w)) (f y)) =
      ι (algebraMap (C.Oe w) (FractionRing (C.Oe w)) (algebraMap (D.ntw.Ok (C.twI w) (C.k' w)) (C.Oe w)
        (BlochKatoReduction.Gen.phiK D.ntw (C.twI w) (C.k' w) y)))) ∧
    ∀ x : D.what₂.LL, τ (ecC X j w x) = ι (C.embW w x)
def BrAt (X : CoefIn D.what₂) (j : ℕ) (w : D.what₂.places.Pl) : Prop :=
  ∀ u : PlE D.host, u ∈ placesOver D.host.E (D.what₂.places.resChar w) →
    ∃ Bw : LocBridge (D.what₂.places.resChar w) D.host.E D.nd.Om (Dec (F := D.host.E) (D.nd.plOm.1 u)) (OcC X j w),
      (∀ x, x ∈ D.nd.plOm.1 u ↔ ‖Bw.j x‖ ≤ 1) ∧ Loc.GoodCoef D.host.condN Bw.LL ∧
      ∀ z : OcC X j w, iqC X j w (algebraMap (OcC X j w) (FractionRing (OcC X j w)) z) =
        ((Bw.toLL z : ↥Bw.LL.1) : Loc.Om (D.what₂.places.resChar w))
def GenHyp (M : MtFam D) (Q : D.what₂.places.Pl → Finset (PlE D.host)) : Prop :=
  ∀ w j (h1 : 1 ≤ j) (h2 : j ≤ D.R.m), ∃ B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))),
    NG.HypOutside (M (D.what₂.muTw w) j h1 h2).J (M (D.what₂.muTw w) j h1 h2).χ B ∧
    ∀ (v : PlE D.host) (k : ℕ) (s : SplitPlace D.host.E), GenAt D (D.what₂.places.resChar w) (Q w) v k →
      IsConjPl D.host v s.w → s.v ∉ B
def PsiInt (X : CoefIn D.what₂) (ψ0 : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)) : Prop :=
  ∀ j w g, ∃ u : (OcC X j w)ˣ, algebraMap (OcC X j w) (FractionRing (OcC X j w)) u = ecC X j w ((ψ0 w g : (D.what₂.LL)ˣ) : D.what₂.LL)
def psN (X : CoefIn D.what₂) (ψ0 : D.what₂.places.Pl → (G D.host.E D.nd.Om →* (D.what₂.LL)ˣ)) (hP : PsiInt X ψ0)
    (j : ℕ) (w : D.what₂.places.Pl) : G D.host.E D.nd.Om →* (OcC X j w)ˣ :=
  unitsLift ((Units.map (ecC X j w).toMonoidHom).comp (ψ0 w)) (hP j w)
end GlobalTheory.HeckeLocN


