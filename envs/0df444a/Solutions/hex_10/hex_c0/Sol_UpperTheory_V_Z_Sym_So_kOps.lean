-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.So.kOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:46.158997+00:00
-- url     : https://prove2.me/submissions/d2c70f3c-f00e-4c8d-84df-264badc4441f

import Definitions.hex_08.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_UnitaryThreeTestFunctionHeckeRelations
import Definitions.hex_ab.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_LocalLevelOutsideSigma
import Definitions.hex_76.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_DcBasic
import Definitions.hex_f3.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_UfDg
import Definitions.hex_c8.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_RestrictedProductBoxFibre
import Definitions.hex_80.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_ScMemIff
import Definitions.hex_0d.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_IsIntegralLf
import Definitions.hex_9b.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_DiagDC
import Definitions.hex_3a.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_RepIndep
import Definitions.hex_3a.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKTest
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_ba.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_KirillovFunctionValueEq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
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
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_a9.hex_be.Thm_UpperTheory_V_Hi_GlAx_Bd_mono
import Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_a7.hex_4b.Thm_UpperTheory_V_Z_Sym_Glob_finK_test
import Theorems.hex_26.hex_44.Thm_UpperTheory_V_Z_Sym_Loc_fzdLaw
import Theorems.hex_8d.hex_2f.Thm_UpperTheory_V_Z_Sym_Sig_diagDC
import Theorems.hex_f3.hex_ca.Thm_UpperTheory_V_Z_Sym_Sig_eD_facts
import Theorems.hex_1f.hex_54.Thm_UpperTheory_V_Z_Sym_Sig_eqZ
import Theorems.hex_86.hex_a5.Thm_UpperTheory_V_Z_Sym_So_dMul
import Theorems.hex_7f.hex_09.Thm_UpperTheory_V_Z_Sym_So_datOk
import Theorems.hex_ec.hex_e5.Thm_UpperTheory_V_Z_Sym_So_dcBasic
import Theorems.hex_8b.hex_cb.Thm_UpperTheory_V_Z_Sym_So_uFBox
import Theorems.hex_45.hex_ae.Thm_UpperTheory_V_Z_Sym_Tf_rSpec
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
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So.KO
private theorem coset_sum {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (U W : Subgroup G) (hUW : U ≤ W) (ω : W →* ℂˣ) (f : G → ℂ) (a : G) (c : ℂ) (hc : c ≠ 0)
    (hf : ∀ (u : W) y, f (y * u) = ((ω u)⁻¹ : ℂˣ) * f y)
    (φ : G → V) (hφ : ∀ g (u : W), φ (g * u) = (ω u : ℂ) • φ g)
    (hval : ∀ y ∈ DC U a, f y = c)
    (hsupp : ∀ y, f y ≠ 0 → ∃ u ∈ W, y * u ∈ DC U a)
    (huniq : ∀ y ∈ DC U a, ∀ u ∈ W, y * u ∈ DC U a → u ∈ U) (h : G) :
    ∑ᶠ x : G ⧸ W, f x.out • φ (h * x.out) = c • ∑ᶠ (y : G ⧸ U) (_ : y.out ∈ DC U a), φ (h * y.out) := by
  have hinv : ∀ (y : G) (u : W), f (y * u) • φ (h * (y * u)) = f y • φ (h * y) := by
    intro y u
    rw [hf, ← mul_assoc, hφ, smul_smul, Units.val_inv_eq_inv_val]
    congr 1
    have := Units.ne_zero (ω u)
    field_simp
  have hne : ∀ (y : G) (u : W), f y ≠ 0 → f (y * u) ≠ 0 := fun y u hy => by
    rw [hf]
    exact mul_ne_zero (Units.ne_zero _) hy
  have hDC : ∀ y ∈ DC U a, ∀ w ∈ U, y * w ∈ DC U a := by
    rintro _ ⟨p, hp, q, hq, rfl⟩ w hw
    exact ⟨p, hp, q * w, mul_mem hq hw, by simp [mul_assoc]⟩
  have hout : ∀ y : G ⧸ U, y.out ∈ DC U a → f ((y.out : G ⧸ W)).out ≠ 0 := fun y hy => by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul W y.out
    rw [hu]
    exact hne _ _ (by rw [hval _ hy]; exact hc)
  have hb : Set.BijOn (fun y : G ⧸ U => (y.out : G ⧸ W)) {y | y.out ∈ DC U a} {x | f x.out ≠ 0} := by
    refine ⟨fun y hy => hout y hy, fun y hy y' hy' e => ?_, fun x hx => ?_⟩
    · have e' : y.out⁻¹ * y'.out ∈ W := QuotientGroup.eq.1 e
      have := huniq _ hy _ e' (by simpa using hy')
      rw [← QuotientGroup.out_eq' y, ← QuotientGroup.out_eq' y']
      exact QuotientGroup.eq.2 this
    · obtain ⟨u, hu, hxu⟩ := hsupp _ hx
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U (x.out * u)
      refine ⟨((x.out * u : G) : G ⧸ U), ?_, ?_⟩
      · change Quotient.out _ ∈ DC U a
        rw [hw]
        exact hDC _ hxu _ w.2
      · change ((Quotient.out ((x.out * u : G) : G ⧸ U) : G) : G ⧸ W) = x
        rw [hw, ← QuotientGroup.out_eq' x, QuotientGroup.eq]
        simpa [mul_assoc] using inv_mem (mul_mem hu (hUW w.2))
  have h1 : ∑ᶠ x : G ⧸ W, f x.out • φ (h * x.out) = ∑ᶠ x ∈ {x : G ⧸ W | f x.out ≠ 0}, f x.out • φ (h * x.out) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    split_ifs with hx
    · rfl
    · have : f x.out = 0 := by simpa using hx
      rw [this, zero_smul]
  have h2 : c • ∑ᶠ (y : G ⧸ U) (_ : y.out ∈ DC U a), φ (h * y.out) =
      ∑ᶠ y ∈ {y : G ⧸ U | y.out ∈ DC U a}, c • φ (h * y.out) := by
    rw [smul_finsum]
    refine finsum_congr fun y => ?_
    rw [smul_finsum]
    rfl
  rw [h1, h2]
  symm
  refine finsum_mem_eq_of_bijOn _ hb fun y hy => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul W y.out
  change c • φ (h * y.out) = f (Quotient.out ((y.out : G) : G ⧸ W)) • φ (h * Quotient.out ((y.out : G) : G ⧸ W))
  rw [hu, hinv, hval _ hy]
section Loc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem scalar_eq (n : ℕ) (z : kˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) z : GL (Fin n) k) = dg (fun _ => z) := by
  apply Units.ext
  rw [val_diagT]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply, Matrix.scalar_apply]
private theorem gl_uniq (V : Lev k) (d : Fin 2 → kˣ) (hd : Dom d) {Y u : GL (Fin 2) k} (hY : Y ∈ V.DC d) (hYu : Y * u ∈ V.DC d)
    (z : kˣ) (j : GL (Fin 2) k) (hj : j ∈ V.J 2) (hu : u = Matrix.GeneralLinearGroup.scalar (Fin 2) z * j) : u ∈ V.J 2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hY
  obtain ⟨p, hp, q, hq, e⟩ := hYu
  have hcomm : ∀ g : GL (Fin 2) k, g * dg (fun _ => z) = dg (fun _ => z) * g := fun g => by
    rw [← scalar_eq]
    apply Units.ext
    exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq.symm
  have h1 : dg (d * fun _ => z) ∈ V.DC d := by
    refine ⟨a⁻¹ * p, mul_mem (inv_mem ha) hp, q * j⁻¹ * b⁻¹, mul_mem (mul_mem hq (inv_mem hj)) (inv_mem hb), ?_⟩
    have : dg (d * fun _ => z) = a⁻¹ * (a * dg d * b * u) * j⁻¹ * b⁻¹ := by
      rw [hu, scalar_eq]
      simp only [dg, map_mul]
      have := hcomm b
      simp only [dg] at this
      rw [show a⁻¹ * (a * diagT k (Fin 2) d * b * ((diagT k (Fin 2) fun _ => z) * j)) * j⁻¹ * b⁻¹ = diagT k (Fin 2) d * (b * (diagT k (Fin 2) fun _ => z)) * b⁻¹ by group, this]
      group
    rw [this, e]
    group
  have h2 := (diagDC k V 2 d _ hd).1 h1 0
  have h3 : z ∈ V.H := by simpa using h2
  rw [hu, scalar_eq]
  refine mul_mem ?_ hj
  exact le_sup_left (b := (glIwa k 2).Nm V.c) (le_sup_right (a := (glIwa k 2).N) ⟨fun _ => z, fun i _ => h3, rfl⟩)
end Loc
section Loc2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem val_lt (t : kˣ) (ht : valuation k (t : k) < valuation k (unif k : k) ^ 2) : valuation k (t : k) < 1 := by
  have hex : ∃ x : kˣ, valuation k (x : k) = uniformizer k := by
    obtain ⟨x, hx⟩ := valuation_surjective (uniformizer k)
    have h0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact uniformizer_ne_zero hx.symm
    exact ⟨Units.mk0 x h0, hx⟩
  have hu : valuation k (unif k : k) = uniformizer k := Classical.epsilon_spec hex
  have h1 : valuation k (unif k : k) ≤ 1 := by
    rw [hu]; exact uniformizer_lt_one.le
  exact lt_of_lt_of_le ht (pow_le_one' h1 2)
private theorem sdom {t : kˣ} (ht : valuation k (t : k) < 1) : SDom (![t, 1] : Fin 2 → kˣ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
private theorem dom_of {t : kˣ} (ht : valuation k (t : k) < 1) : Dom (![t, 1] : Fin 2 → kˣ) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (sdom ht i j h).le
private theorem kirillov_function_value_eq (V : Lev k) (χ : kˣ →* ℂˣ) (hχ : ∀ u ∈ V.H, χ u = 1) {t : kˣ} (ht : valuation k (t : k) < 1)
    {Y : GL (Fin 2) k} (hY : Y ∈ V.DC ![t, 1]) : V.twistedCentralTestFunction χ t Y = (((χ t)⁻¹ : ℂˣ) : ℂ) := by
  obtain ⟨-, -, hz⟩ := eqZ k V χ hχ 2 (by norm_num)
  have h := (hz _ (sdom ht)).1 1 Y hY
  rw [map_one, one_mul, map_one, inv_one, Units.val_one] at h
  rw [Lev.twistedCentralTestFunction, h, mul_one]
private theorem kirillov_function_support (V : Lev k) (χ : kˣ →* ℂˣ) {t : kˣ} {Y : GL (Fin 2) k} (hY : V.twistedCentralTestFunction χ t Y ≠ 0) :
    ∃ z : kˣ, (Matrix.GeneralLinearGroup.scalar (Fin 2) z)⁻¹ * Y ∈ V.DC ![t, 1] := by
  by_contra h
  apply hY
  rw [Lev.twistedCentralTestFunction, Lev.fZ, dif_neg h, mul_zero]
end Loc2
section Glb
variable {F : Type} [Field F] [NumberField F] {Δ : F} (A : SD Δ)
private theorem scal_one' {K : Type} [Field K] {Δ : K} : IsScal (1 : Kˣ) (1 : DX Δ) := by
  simp [IsScal, mt]
private theorem scal_comm' {K : Type} [Field K] {Δ : K} {z : Kˣ} {s : DX Δ} (h : IsScal z s) (y : DX Δ) : s * y = y * s := by
  apply Subtype.ext
  apply Units.ext
  change mt s * mt y = mt y * mt s
  rw [h]
  exact (Matrix.scalar_commute _ (fun r => Commute.all _ r) _).eq
private theorem dat_S (v : Pl F) (h : v ∈ A.Sg) : A.dat.S v = (A.V v).data (A.hs v h) (A.Ry v) (A.χ v) := dif_pos h
private theorem level_two_at_sigma (v : Pl F) (h : v ∈ A.Sg) : A.dat.J2v v = ((A.V v).J 2).comap (eD (A.hs v h)) := by
  have h' : v ∈ A.dat.Sg := h
  rw [Dat.J2v, if_pos h', dat_S A v h]
  rfl
private theorem level_two_outside_sigma (v : Pl F) (h : v ∉ A.Sg) : A.dat.J2v v = KD _ (Ov v) := if_neg h
private theorem fK_sig (t : Dat.Par F) (v : Pl F) (h : v ∈ A.Sg) (x : DX (cv v Δ)) :
    A.dat.fKv t v x = (A.V v).twistedCentralTestFunction (A.χ v) (t v) (eD (A.hs v h) x) := by
  have h' : v ∈ A.dat.Sg := h
  rw [Dat.fKv, if_pos h', dat_S A v h]
  rfl
private theorem fK_off (t : Dat.Par F) (v : Pl F) (h : v ∉ A.Sg) (x : DX (cv v Δ)) :
    A.dat.fKv t v x = fZD (Ov v) (A.χ v) x := if_neg h
variable {A}
private theorem bij_sig (hA : A.Ok) (v : Pl F) (h : v ∈ A.Sg) : Function.Bijective (eD (A.hs v h)) := by
  obtain ⟨-, -, hl, -⟩ := datOk F Δ A hA
  obtain ⟨h1, h2, h3, -⟩ := hl v h
  exact (eD_facts (Kv v) (Ov v) h1 h2 _ _ (A.hs v h) h3).1
private theorem dc_sig (hA : A.Ok) {g : DA Δ} {d : ParN F 2} (hg : A.IsElD g d) (v : Pl F) (h : v ∈ A.Sg) (y : DX (cv v Δ)) :
    y ∈ DC (A.dat.J2v v) (g.1 v) ↔ eD (A.hs v h) y ∈ (A.V v).DC (d v) := by
  rw [level_two_at_sigma A v h]
  constructor
  · rintro ⟨u, hu, u', hu', rfl⟩
    exact ⟨_, hu, _, hu', by rw [map_mul, map_mul, hg.1 v h]⟩
  · rintro ⟨a, ha, b, hb, e⟩
    obtain ⟨u, rfl⟩ := (bij_sig hA v h).2 a
    obtain ⟨u', rfl⟩ := (bij_sig hA v h).2 b
    exact ⟨u, ha, u', hb, (bij_sig hA v h).1 (by rw [e, map_mul, map_mul, hg.1 v h])⟩
private theorem dc_box (hA : A.Ok) {g : DA Δ} {d : ParN F 2} (hg : A.IsElD g d) (y : DA Δ) :
    y ∈ DC A.dat.U2 g ↔ (∀ v (h : v ∈ A.Sg), eD (A.hs v h) (y.1 v) ∈ (A.V v).DC (d v)) ∧ ∀ v ∉ A.Sg, y.1 v ∈ KD _ (Ov v) := by
  have h := (uFBox (Pl F) (DA Δ) (fun v => DX (cv v Δ)) (fun v => KD (cv v Δ) (Ov v)) A.dat.J2v (rpg _ _) A.Sg
    (fun v hv => level_two_outside_sigma A v hv) g (fun v hv => by
      change g.1 v ∈ _
      rw [hg.2 v hv]
      exact one_mem _)).1 y
  refine h.trans ⟨fun ⟨a, b⟩ => ⟨fun v hv => (dc_sig hA hg v hv _).1 (a v hv), fun v hv => ?_⟩,
    fun ⟨a, b⟩ => ⟨fun v hv => (dc_sig hA hg v hv _).2 (a v hv), fun v hv => ?_⟩⟩
  · have := b v hv
    rwa [level_two_outside_sigma A v hv] at this
  · rw [level_two_outside_sigma A v hv]
    exact b v hv
private theorem fk_one (hA : A.Ok) (t : Dat.Par F) (v : Pl F) (hv : v ∉ A.Sg) (x : DX (cv v Δ)) (hx : x ∈ KD _ (Ov v)) :
    A.dat.fKv t v x = 1 := by
  have := (Loc.fzdLaw (Ov v) (Kv v) (cv v Δ) (hA.off v hv) (A.χ v) (hA.chi v).1).2 1 1 x scal_one' hx
  rw [one_mul, map_one, inv_one, Units.val_one] at this
  rw [fK_off A t v hv, this]
private theorem fk_val (hA : A.Ok) {t : Dat.Par F} (ht : A.Cone t) {g : DA Δ} (hg : A.IsElD g fun v => ![t v, 1]) (y : DA Δ)
    (hy : y ∈ DC A.dat.U2 g) : A.dat.FK t y = ∏ v ∈ A.Sg, (((A.χ v (t v))⁻¹ : ℂˣ) : ℂ) := by
  obtain ⟨-, -, hl, -⟩ := datOk F Δ A hA
  obtain ⟨a, b⟩ := (dc_box hA hg y).1 hy
  rw [Dat.FK, finprod_eq_prod_of_mulSupport_subset (s := A.Sg)]
  · refine Finset.prod_congr rfl fun v hv => ?_
    obtain ⟨-, -, -, h4, -⟩ := hl v hv
    rw [fK_sig A t v hv]
    exact kirillov_function_value_eq _ _ (fun u hu => h4 u ((A.V v).H_le hu)) (val_lt _ (ht v hv)) (a v hv)
  · intro v hv
    by_contra h
    exact hv (fk_one hA t v h _ (b v h))
private theorem fk_supp (hA : A.Ok) {t : Dat.Par F} {g : DA Δ} (hg : A.IsElD g fun v => ![t v, 1]) (y : DA Δ)
    (hy : A.dat.FK t y ≠ 0) : ∃ u ∈ A.dat.UZ, y * u ∈ DC A.dat.U2 g := by
  obtain ⟨-, -, hl, -⟩ := datOk F Δ A hA
  have hco : ∀ᶠ v in Filter.cofinite, v ∉ A.Sg := Filter.eventually_cofinite.2 (by simpa using A.Sg.finite_toSet)
  have hyK : ∀ᶠ v in Filter.cofinite, y.1 v ∈ KD (cv v Δ) (Ov v) := (rpg _ _).ae y
  have hfin : (Function.mulSupport fun v => A.dat.fKv t v (y.1 v)).Finite := by
    refine (Filter.eventually_cofinite.1 (hco.and hyK)).subset fun v hv h => hv ?_
    exact fk_one hA t v h.1 _ h.2
  have hne : ∀ v, A.dat.fKv t v (y.1 v) ≠ 0 := fun v h => hy (finprod_eq_zero _ v h hfin)
  have hloc : ∀ v, ∃ (z : (Kv v)ˣ) (s : DX (cv v Δ)), IsScal z s ∧
      (∀ h : v ∈ A.Sg, eD (A.hs v h) (s⁻¹ * y.1 v) ∈ (A.V v).DC ![t v, 1]) ∧ (v ∉ A.Sg → s⁻¹ * y.1 v ∈ KD _ (Ov v)) := by
    intro v
    by_cases hv : v ∈ A.Sg
    · have h0 := hne v
      rw [fK_sig A t v hv] at h0
      obtain ⟨z, hz⟩ := kirillov_function_support _ _ h0
      obtain ⟨h1, h2, h3, -⟩ := hl v hv
      obtain ⟨hb, -, -, hscal, -⟩ := eD_facts (Kv v) (Ov v) h1 h2 _ _ (A.hs v hv) h3
      obtain ⟨s, hs⟩ := hb.2 (Matrix.GeneralLinearGroup.scalar (Fin 2) z)
      exact ⟨z, s, (hscal z s).2 hs, fun _ => by rwa [map_mul, map_inv, hs], fun h => (h hv).elim⟩
    · have h0 := hne v
      rw [fK_off A t v hv] at h0
      have : ∃ (z : (Kv v)ˣ) (s : DX (cv v Δ)), IsScal z s ∧ s⁻¹ * y.1 v ∈ KD _ (Ov v) := by
        by_contra hh
        exact h0 (dif_neg hh)
      obtain ⟨z, s, hs, hk⟩ := this
      exact ⟨z, s, hs, fun h => (hv h).elim, fun _ => hk⟩
  choose z s hs hS hO using hloc
  have hmem : ∀ᶠ v in Filter.cofinite, (s v)⁻¹ ∈ KD (cv v Δ) (Ov v) :=
    (hco.and hyK).mono fun v h => by simpa using mul_mem (hO v h.1) (inv_mem h.2)
  refine ⟨⟨fun v => (s v)⁻¹, hmem⟩, Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 (Subgroup.mem_sup_left (inv_mem ⟨z v, Units.ext (hs v).symm⟩)), ?_⟩
  have hc : ∀ v, (y * ⟨fun v => (s v)⁻¹, hmem⟩ : DA Δ).1 v = (s v)⁻¹ * y.1 v := fun v => by
    change y.1 v * (s v)⁻¹ = _
    have := scal_comm' (hs v) (y.1 v)
    rw [eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, this, mul_inv_cancel_right]
  refine (dc_box hA hg _).2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rw [hc]
    exact hS v hv
  · rw [hc]
    exact hO v hv
private theorem fk_uniq (hA : A.Ok) {t : Dat.Par F} (ht : A.Cone t) {g : DA Δ} (hg : A.IsElD g fun v => ![t v, 1]) (y : DA Δ)
    (hy : y ∈ DC A.dat.U2 g) (u : DA Δ) (hu : u ∈ A.dat.UZ) (hyu : y * u ∈ DC A.dat.U2 g) : u ∈ A.dat.U2 := by
  obtain ⟨-, -, hl, -⟩ := datOk F Δ A hA
  obtain ⟨a, a'⟩ := (dc_box hA hg y).1 hy
  obtain ⟨b, b'⟩ := (dc_box hA hg _).1 hyu
  refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 ?_
  have huv : u.1 v ∈ ZD _ ⊔ A.dat.J2v v := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hu v)
  change u.1 v ∈ A.dat.J2v v
  by_cases hv : v ∈ A.Sg
  · rw [level_two_at_sigma A v hv] at huv ⊢
    obtain ⟨h1, h2, h3, h4, -⟩ := hl v hv
    obtain ⟨-, -, -, -, -, hZJ⟩ := eD_facts (Kv v) (Ov v) h1 h2 _ _ (A.hs v hv) h3
    rw [← hZJ] at huv
    obtain ⟨-, hm, -⟩ := eqZ _ (A.V v) (A.χ v) (fun u hu => h4 u ((A.V v).H_le hu)) 2 (by norm_num)
    obtain ⟨z, j, hj, e⟩ := (hm _).1 huv
    have hb := b v hv
    have hbb : eD (A.hs v hv) (y.1 v) * eD (A.hs v hv) (u.1 v) ∈ (A.V v).DC ![t v, 1] := by
      rw [← map_mul]
      exact hb
    exact gl_uniq _ _ (dom_of (val_lt _ (ht v hv))) (a v hv) hbb z j hj e
  · rw [level_two_outside_sigma A v hv]
    exact (mul_mem_cancel_left (a' v hv)).1 (b' v hv)
end Glb
end UpperTheory.V.Z.Sym.So.KO
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.PRep GlobalTheory.SmGL UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.So.KO
namespace UpperTheory.V.Z.Sym.So
theorem _root_.solution :
    UpperTheory.V.Z.Sym.So.KOps := by
  intro F _ _ Δ A hA V _ _ ch B hB
  obtain ⟨hOk, hCone, hl, -, -⟩ := datOk F Δ A hA
  have hle : A.dat.U2 ≤ B.U := fun u hu => by
    rw [hB.U]
    exact Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 (Subgroup.mem_sup_right (Subgroup.mem_iInf.1 hu v))
  have hinv : ∀ φ ∈ B.Forms, ∀ u ∈ A.dat.U2, ∀ g, φ (g * u) = φ g := by
    intro φ hφ u hu g
    have h1 := hφ.2 g ⟨u, hle hu⟩
    have h2 := hB.ω ⟨u, hle hu⟩ (fun _ => 1) (fun _ => 1) fun v =>
      ⟨scal_one', by
        have h0 : u.1 v ∈ A.dat.J2v v := Subgroup.mem_comap.1 (Subgroup.mem_iInf.1 hu v)
        simpa using h0⟩
    simp only [map_one, Units.val_one, finprod_one] at h2
    rw [h2, one_smul] at h1
    exact h1
  refine ⟨fun t g ht hg φ => ?_, hinv, fun φ hφ z s hs g => ?_⟩
  · have ht' : A.dat.Cone t := (hCone t).2 ht
    have htest := finK_test F Δ A.dat hOk V ch B hB t ht'
    rw [Tf.rSpec _ _ _ B (Base.Tw.one B) _ htest φ]
    funext h
    have hdc := (dcBasic (DA Δ) V A.dat.U2 g (dMul F Δ A hA g _ hg).1 φ.1 (hinv φ.1 φ.2)).2.1 h
    rw [Pi.smul_apply, hdc]
    refine coset_sum A.dat.U2 B.U hle B.ω (A.dat.FK t) g _ (Finset.prod_ne_zero_iff.2 fun v _ => Units.ne_zero _)
      (fun u y => htest.right u y) φ.1 (fun g u => φ.2.2 g u) (fk_val hA ht hg) (fun y hy => ?_) (fun y hy u hu hyu => ?_) h
    · obtain ⟨u, hu, e⟩ := fk_supp hA hg y hy
      exact ⟨u, hB.U ▸ hu, e⟩
    · exact fk_uniq hA ht hg y hy u (hB.U ▸ hu) hyu
  · classical
    let z' : Dat.Par F := fun v => if v ∈ A.Sg then z v else 1
    have hsc : ∀ v, IsScal (z' v) (s.1 v) := fun v => by
      by_cases hv : v ∈ A.Sg
      · obtain ⟨h1, h2, h3, -⟩ := hl v hv
        obtain ⟨-, -, -, hscal, -⟩ := eD_facts (Kv v) (Ov v) h1 h2 _ _ (A.hs v hv) h3
        have hz : z' v = z v := if_pos hv
        rw [hz, hscal, hs.1 v hv, scalar_eq]
        congr 1
        funext i
        fin_cases i <;> rfl
      · have hz : z' v = 1 := if_neg hv
        rw [hz, hs.2 v hv]
        exact scal_one'
    have hsU : s ∈ B.U := by
      rw [hB.U]
      exact Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 (Subgroup.mem_sup_left ⟨z' v, Units.ext (hsc v).symm⟩)
    have h1 := hφ.2 g ⟨s, hsU⟩
    have h2 := hB.ω ⟨s, hsU⟩ z' (fun v => s.1 v) fun v => ⟨hsc v, by simp⟩
    have h3 : (∏ᶠ v, (A.dat.χ v (z' v) : ℂ)) = ∏ v ∈ A.Sg, (A.χ v (z v) : ℂ) := by
      rw [finprod_eq_prod_of_mulSupport_subset (s := A.Sg)]
      · refine Finset.prod_congr rfl fun v hv => ?_
        have hz : z' v = z v := if_pos hv
        rw [hz]
        rfl
      · intro v hv
        by_contra h
        have hz : z' v = 1 := if_neg h
        exact hv (by
          change ((A.dat.χ v (z' v) : ℂˣ) : ℂ) = 1
          rw [hz]
          simp)
    rw [h2, h3] at h1
    exact h1
end UpperTheory.V.Z.Sym.So
