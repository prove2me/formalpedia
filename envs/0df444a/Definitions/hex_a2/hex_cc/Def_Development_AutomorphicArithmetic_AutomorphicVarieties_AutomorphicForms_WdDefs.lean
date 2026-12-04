-- Prove2me | Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T19:14:53.978424+00:00
-- url     : https://prove2.me/theorems/a2cc35e0-46c2-5bf7-bf38-be8d55a2c337
-- title:
--   Wd Defs
-- statement:
--   Definitions and structural lemmas for Wd Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/WdDefs.lean

import Mathlib
import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_b3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CommuteIsNilpotentOfUnipotent
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_83.hex_60.Thm_GlobalTheory_GalOfCusp_IsAttached_frob
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ca.hex_f3.Thm_GlobalTheory_Pst_DpstMap_wdLin_mk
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
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] GlobalTheory.Pst.DpstMap.wdLin_mk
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


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
open GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.Pst.DpstMap GlobalTheory.GalOfCusp
namespace UpperTheory.V.Af.Wd
def IsTri {k W ι : Type} [Field k] [AddCommGroup W] [Module k W] {n : ℕ} (T : ι → End k W) (d : ι → Fin n → k) : Prop :=
  ∃ b : Basis (Fin n) k W, ∀ a, (∀ i j, j < i → LinearMap.toMatrix b b (T a) i j = 0) ∧
    ∀ i, LinearMap.toMatrix b b (T a) i i = d a i
def ops {Γ R : Type} (N : R) (ρ : Γ → R) : Option Γ → R := fun a => a.elim N ρ
def cycL {l : ℕ} [Fact l.Prime] (L : FinExt l) : GQ l →* (↥L.1)ˣ :=
  (Units.map (algebraMap ℚ_[l] ↥L.1 : ℚ_[l] →* ↥L.1)).comp (Loc.PP l).χQ
def FrobPow {l : ℕ} [Fact l.Prime] (g : GQ l) (k : ℕ) : Prop :=
  ∀ c : ↥(MaximalUnramifiedExtension l), g (c : Om l) = (((frobUr l ^ k) c : ↥(MaximalUnramifiedExtension l)) : Om l)
example : IsTri (fun _ : Unit => (1 : End ℚ (Fin 2 → ℚ))) (fun _ (_ : Fin 2) => 1) :=
  ⟨Pi.basisFun ℚ _, fun _ => ⟨fun i j h => by simp [Matrix.one_apply, h.ne'], fun i => by simp⟩⟩
example {l : ℕ} [Fact l.Prime] : FrobPow (1 : GQ l) 0 := fun _ => rfl
def TriSnoc : Prop :=
  ∀ (k W' W W'' ι : Type) [Field k] [AddCommGroup W'] [Module k W'] [AddCommGroup W] [Module k W] [AddCommGroup W'']
    [Module k W''] (n : ℕ) (T' : ι → End k W') (T : ι → End k W) (T'' : ι → End k W'') (f : W' →ₗ[k] W) (p : W →ₗ[k] W''),
    Function.Injective f → Function.Surjective p → Function.Exact f p → finrank k W'' = 1 →
    (∀ a x, f (T' a x) = T a (f x)) → (∀ a x, p (T a x) = T'' a (p x)) → ∀ d : ι → Fin (n + 1) → k,
    IsTri T' (fun a i => d a (Fin.castSucc i)) → (∀ a y, T'' a y = d a (Fin.last n) • y) → IsTri T d
def TriInit : Prop :=
  ∀ (k W ι : Type) [Field k] [AddCommGroup W] [Module k W] (n : ℕ) (T : ι → End k W) (d : ι → Fin (n + 1) → k), IsTri T d →
    ∃ (S : Submodule k W) (hS : ∀ a, ∀ x ∈ S, T a x ∈ S) (p : W →ₗ[k] k), Function.Surjective p ∧ LinearMap.ker p = S ∧
      (∀ a x, p (T a x) = d a (Fin.last n) * p x) ∧ IsTri (fun a => (T a).restrict (hS a)) (fun a i => d a (Fin.castSucc i))
def TriMono : Prop :=
  ∀ (k W Γ : Type) [Field k] [AddCommGroup W] [Module k W] (n : ℕ) (N : End k W) (ρ : Γ → End k W) (c : Γ → k)
    (μ : Γ → Fin n → k), (∀ σ, ρ σ * N = c σ • (N * ρ σ)) → IsTri (ops N ρ) (ops 0 μ) → N ≠ 0 →
    ∃ i j, ∀ σ, μ σ i = c σ * μ σ j
def TriDiag : Prop :=
  ∀ (W I : Type) [AddCommGroup W] [Module ℂ W] [Group I] (n : ℕ) (ρ : I →* End ℂ W) (d : I → Fin n → ℂ),
    (Set.range ρ).Finite → IsTri (fun s => ρ s) d →
    ∃ b : Basis (Fin n) ℂ W, ∀ s, LinearMap.toMatrix b b (ρ s) = Matrix.diagonal (d s)
def LetterExact : Prop :=
  ∀ (LL U D' D D'' F : Type) [Field LL] [Field U] [AddCommGroup D'] [Module LL D'] [AddCommGroup D] [Module LL D]
    [AddCommGroup D''] [Module LL D''] [Field F] [Algebra LL F] (m' : U →+* End LL D') (m : U →+* End LL D)
    (m'' : U →+* End LL D'') (τ : U →+* F) (T : D' →ₗ[LL] D) (S : D →ₗ[LL] D'') (hT : ∀ c, T ∘ₗ m' c = m c ∘ₗ T)
    (hS : ∀ c, S ∘ₗ m c = m'' c ∘ₗ S), Function.Exact T S → Function.Surjective S →
    Function.Exact (letterLin m' m F τ T hT) (letterLin m m'' F τ S hS) ∧ Function.Surjective (letterLin m m'' F τ S hS)
def DLeft : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K L : FinExt l) (V' V V'' : Type)
    [AddCommGroup V'] [Module ↥L.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥L.1 V']
    [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V]
    [AddCommGroup V''] [Module ↥L.1 V''] [Module ℚ_[l] V''] [IsScalarTower ℚ_[l] ↥L.1 V'']
    (ρ' : Representation ↥L.1 ↥(GK K) V') (ρ : Representation ↥L.1 ↥(GK K) V) (ρ'' : Representation ↥L.1 ↥(GK K) V'')
    (f : V' →ₗ[↥L.1] V) (p : V →ₗ[↥L.1] V'') (hf : ∀ g v, f (ρ' g v) = ρ g (f v)) (hp : ∀ g v, p (ρ g v) = ρ'' g (p v)),
    Function.Injective f → Function.Exact f p →
    Function.Injective (dmap P hf) ∧ Function.Exact (dmap P hf) (dmap P hp)
def DRight : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K L : FinExt l) (V' V V'' : Type)
    [AddCommGroup V'] [Module ↥L.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥L.1 V']
    [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V] [FiniteDimensional ↥L.1 V]
    [AddCommGroup V''] [Module ↥L.1 V''] [Module ℚ_[l] V''] [IsScalarTower ℚ_[l] ↥L.1 V'']
    (ρ' : Representation ↥L.1 ↥(GK K) V') (ρ : Representation ↥L.1 ↥(GK K) V) (ρ'' : Representation ↥L.1 ↥(GK K) V'')
    (f : V' →ₗ[↥L.1] V) (p : V →ₗ[↥L.1] V'') (_ : ∀ g v, f (ρ' g v) = ρ g (f v)) (hp : ∀ g v, p (ρ g v) = ρ'' g (p v)),
    Function.Injective f → Function.Surjective p → Function.Exact f p → IsPst (Loc.PP l) ρ →
    IsPst (Loc.PP l) ρ' ∧ IsPst (Loc.PP l) ρ'' ∧ Function.Surjective (dmap (Loc.PP l) hp)
def WdExact : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ι : Om l ≃+* ℂ) (K L : FinExt l) (V' V V'' : Type)
    [AddCommGroup V'] [Module ↥L.1 V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] ↥L.1 V']
    [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V] [FiniteDimensional ↥L.1 V]
    [AddCommGroup V''] [Module ↥L.1 V''] [Module ℚ_[l] V''] [IsScalarTower ℚ_[l] ↥L.1 V'']
    (ρ' : Representation ↥L.1 ↥(GK K) V') (ρ : Representation ↥L.1 ↥(GK K) V) (ρ'' : Representation ↥L.1 ↥(GK K) V'')
    (f : V' →ₗ[↥L.1] V) (p : V →ₗ[↥L.1] V'') (hf : ∀ g v, f (ρ' g v) = ρ g (f v)) (hp : ∀ g v, p (ρ g v) = ρ'' g (p v)),
    Function.Injective f → Function.Surjective p → Function.Exact f p → IsPst (Loc.PP l) ρ →
    IsPst (Loc.PP l) ρ' ∧ IsPst (Loc.PP l) ρ'' ∧ Function.Injective (wdLin (Loc.PP l) ι hf) ∧
      Function.Surjective (wdLin (Loc.PP l) ι hp) ∧ Function.Exact (wdLin (Loc.PP l) ι hf) (wdLin (Loc.PP l) ι hp)
def WdTri : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (ι : Om l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : Induces Bw)
    (L : FinExt l) (n : ℕ) (V : Type) [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V]
    [FiniteDimensional ↥L.1 V] (ρ : Representation ↥L.1 ↥(GK Bw.Kw) V) (κ : Fin n → ↥(GK Bw.Kw) →* (↥L.1)ˣ)
    (μ : ↥(Weil h) → Fin n → ℂ), IsTri (fun g => ρ g) (fun g i => (κ i g : ↥L.1)) →
    (∀ i (hi : IsPst (Loc.PP l) (Loc.chRep (κ i))) σ y,
      haveI := hi.finite; wdRho (Loc.PP l) ι Bw h hj (Loc.chRep (κ i)) σ y = μ σ i • y) →
    ∀ hV : IsPst (Loc.PP l) ρ,
      haveI := hV.finite; IsTri (ops (wdN (Loc.PP l) ι ρ) fun σ => wdRho (Loc.PP l) ι Bw h hj ρ σ) (ops 0 μ)
def Line : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime] (P : LocPrime l)
    (ι : Om l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : Induces Bw)
    (L : FinExt l) (V : Type) [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V]
    [FiniteDimensional ↥L.1 V] (ρ : Representation ↥L.1 ↥(GK Bw.Kw) V), finrank ↥L.1 V = 1 → ∀ (hV : IsPst P ρ)
    (x : ↥(Dpst P ρ)), x ≠ 0 → ∀ c : ↥L.1, c ≠ 0 → (phiD P ρ ^ resDeg l w) x = c • x →
    ∀ (σ : ↥(Weil h)) (s : ↥L.1), actD P ρ (weilToGK Bw h σ) x = s • x → ∀ y,
      haveI := hV.finite; wdRho P ι Bw h hj ρ σ y = ι ((c ^ (-deg σ) * s : ↥L.1) : Om l) • y
def TiltFrob : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (y : OCb l) (m : ℕ), 0 < m → y ^ l ^ m = y → ∀ (g : GQ l) (k : ℕ), FrobPow g k →
    (Loc.AIP l).actT g y = y ^ l ^ k
def WittPer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (r : ℕ) (M : ↥(GK K) →* Matrix (Fin r) (Fin r) ℤ_[l]), Continuous M →
    (∀ g : ↥(GK K), (g : GQ l) ∈ Loc.Iq l → M g = 1) → ∃ W : Matrix (Fin r) (Fin r) (Loc.Bcr l), IsUnit W.det ∧
      (∀ g, (M g).map (fun z => algebraMap ℚ_[l] (Loc.Bcr l) (z : ℚ_[l])) * W.map ((Loc.PP l).actQ (g : GQ l)) = W) ∧
      ∀ (g : ↥(GK K)) (k : ℕ), FrobPow (g : GQ l) k →
        (M g).map (fun z => algebraMap ℚ_[l] (Loc.Bcr l) (z : ℚ_[l])) * W.map ((Loc.PP l).φB ^ k) = W
def IntBasis : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] (V : Type) [AddCommGroup V]
    [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] [TopologicalSpace V] [IsModuleTopology ℚ_[l] V]
    (ρ : Representation ℚ_[l] Γ V), (∀ x, Continuous fun g => ρ g x) →
    ∃ (n : ℕ) (e : Basis (Fin n) ℚ_[l] V) (M : Γ →* Matrix (Fin n) (Fin n) ℤ_[l]), Continuous M ∧
      ∀ g i j, ((M g i j : ℤ_[l]) : ℚ_[l]) = e.repr (ρ g (e j)) i
def UnrPer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K L : FinExt l) (η : ↥(GK K) →* (↥L.1)ˣ), Continuous (fun g => ((η g : ↥L.1) : Om l)) →
    (∀ g : ↥(GK K), (g : GQ l) ∈ Loc.Iq l → η g = 1) → ∃ u : ↥L.1 ⊗[ℚ_[l]] Bst (Loc.PP l), u ≠ 0 ∧
      (∀ g, stRep (Loc.PP l) (Loc.chRep η) g u = u) ∧
      ∀ (g : ↥(GK K)) (k : ℕ), FrobPow (g : GQ l) k → (η g : ↥L.1) • (phiV (Loc.PP l) ↥L.1 ↥L.1 ^ k) u = u
def TwistPer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K L : FinExt l) (κ χ η : ↥(GK K) →* (↥L.1)ˣ) (m : ℤ),
    (∀ g, κ g = cycL L (g : GQ l) ^ m * χ g * η g) → Continuous (fun g => ((η g : ↥L.1) : Om l)) →
    (∀ g : ↥(GK K), (g : GQ l) ∈ Loc.Iq l → η g = 1) → ∃ y : ↥L.1 ⊗[ℚ_[l]] Bst (Loc.PP l), y ≠ 0 ∧
      (∀ g, stRep (Loc.PP l) (Loc.chRep κ) g y = (χ g : ↥L.1) • y) ∧
      ∀ (g : ↥(GK K)) (k : ℕ), FrobPow (g : GQ l) k →
        ((η g : ↥L.1) * (l : ↥L.1) ^ (m * k)) • (phiV (Loc.PP l) ↥L.1 ↥L.1 ^ k) y = y
def BrFacts : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O), Induces Bw →
    FrobPow (weilToGK Bw h (frob h) : GQ l) (resDeg l w) ∧
    (∀ (L : FinExt l) (s : ↥(Dec (F := F) A)), ((cycL L (Bw.e s : GQ l) : ↥L.1) : Om l) = (cycBar F Ω l s : Qbar l)) ∧
    ∀ M : ℕ, 1 ≤ M → ∃ K' : FinExt l, ∀ s : ↥(Dec (F := F) A), (Bw.e s : GQ l) ∈ GK K' →
      ∀ ζ : Ω, ζ ^ M = 1 → (s : G F Ω) ζ = ζ
def CharWD : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (ι : Om l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : Induces Bw)
    (L : FinExt l) (κ χ : ↥(GK Bw.Kw) →* (↥L.1)ˣ) (m : ℤ), Continuous (fun g => ((κ g : ↥L.1) : Om l)) →
    (∃ K' : FinExt l, ∀ g : ↥(GK Bw.Kw), (g : GQ l) ∈ GK K' → χ g = 1) →
    (∀ g : ↥(GK Bw.Kw), (g : GQ l) ∈ Loc.Iq l → κ g = cycL L (g : GQ l) ^ m * χ g) →
    ∀ (hκ : IsPst (Loc.PP l) (Loc.chRep κ)) (σ : ↥(Weil h)) y,
      haveI := hκ.finite
      wdRho (Loc.PP l) ι Bw h hj (Loc.chRep κ) σ y = (((normV w : ℕ) : ℂ) ^ (m * deg σ) *
        ι (((κ (weilToGK Bw h σ) * cycL L (weilToGK Bw h σ : GQ l) ^ (-m) : (↥L.1)ˣ) : ↥L.1) : Om l)) • y
def WeilDense : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w),
    DenseRange (Subgroup.inclusion (Weil_le_Dec h))
def CharEnd : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w), w ∈ placesOver F l →
    ∀ (ψ : ↥(Dec (F := F) A) →* (Qbar l)ˣ) (a : ℤ), Continuous (fun s => (ψ s : Qbar l)) →
    (∀ σ : ↥(Weil h), ι (ψ (Subgroup.inclusion (Weil_le_Dec h) σ) : Qbar l) = ((normV w : ℕ) : ℂ) ^ (a * deg σ)) →
    a = 0 ∧ ψ = 1
def FinVal : Prop :=
  ∀ (F Ω C : Type) [Field F] [Field Ω] [Algebra F Ω] [Group C] (M : ℕ), 1 ≤ M → ∀ χ : G F Ω →* C, KillsMu M χ →
    (Set.range χ).Finite
def Model : Prop :=
  ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime]
    (ι : Qbar l ≃+* ℂ) (n : ℕ) (r : G F Ω →* GL (Fin n) (Qbar l))
    (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l F Ω (Dec (F := F) A) O) (hj : Induces Bw)
    (κ : Fin n → ↥(Dec (F := F) A) →* (Qbar l)ˣ) (χ : Fin n → G F Ω →* (Qbar l)ˣ), (∀ i, (Set.range (χ i)).Finite) →
    IsFlagOn r (Dec (F := F) A) κ → IsPstAt (Loc.PP l) Bw (r.comp (Dec (F := F) A).subtype) →
    ∃ (L : FinExt l) (ρ : Representation ↥L.1 ↥(GK Bw.Kw) (Fin n → ↥L.1)) (κL χL : Fin n → ↥(GK Bw.Kw) →* (↥L.1)ˣ),
      IsPst (Loc.PP l) ρ ∧ wdAt (Loc.PP l) ι Bw h hj (r.comp (Dec (F := F) A).subtype) = wdPst (Loc.PP l) ι Bw h hj ρ ∧
      IsTri (fun g => ρ g) (fun g i => (κL i g : ↥L.1)) ∧
      (∀ i s, ((κL i (Bw.e s) : ↥L.1) : Om l) = (κ i s : Qbar l)) ∧
      ∀ i (s : ↥(Dec (F := F) A)), ((χL i (Bw.e s) : ↥L.1) : Om l) = (χ i s : Qbar l)
end UpperTheory.V.Af.Wd


