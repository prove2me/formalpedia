-- Prove2me | solution 2 for GlobalTheory.HeckeScal.fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:35:58.343436+00:00
-- url     : https://prove2.me/submissions/b690a0a2-daa7-4182-bce3-cef021beea5b

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_48.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeKernelSumEqCardTorsionMulTraceStatement
import Definitions.hex_24.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKernelOfGeometricFibresReducedBaseStatement
import Definitions.hex_d7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBaseStatement
import Definitions.hex_b4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionGeneratesOfNowhereZero
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FibreSectionNowhereZeroOfGenerates
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_80.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRigidifiedThetaIsoBaseChangeStatement
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedMulPullbackCommutesBaseChangeStatement
import Definitions.hex_22.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SectionValuePulledBackAlongGroupMapStatement
import Definitions.hex_eb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslationCommutesCanonicalBaseChangeMapStatement
import Definitions.hex_bf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalPointThetaGeneratorNeZeroStatement
import Definitions.hex_49.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PulledBackLocalFunctionEqMulOfValuesStatement
import Definitions.hex_c3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsChartPulledBackFunctionNeZeroOfValueStatement
import Definitions.hex_35.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PullConstantToPointEqRingImageStatement
import Definitions.hex_a9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarHeckeTraceThetaGeneratorFamily
import Theorems.hex_f1.hex_54.Thm_GlobalTheory_HeckeScal_card_tors_mul
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_HeckeScal_card_tors_pos
import Theorems.hex_6b.hex_56.Thm_GlobalTheory_HeckeScal_rigIso_baseChange
import Theorems.hex_23.hex_24.Thm_GlobalTheory_HeckeScal_mulPull_baseChange
import Theorems.hex_e7.hex_88.Thm_GlobalTheory_HeckeScal_sv_of_pull
import Theorems.hex_c2.hex_ba.Thm_GlobalTheory_HeckeScal_translT_comp_can
import Theorems.hex_11.hex_ae.Thm_GlobalTheory_HeckeScal_exists_ratPt_sv_ne_zero
import Theorems.hex_6e.hex_5c.Thm_GlobalTheory_HeckeScal_appLE_eq_of_sv
import Theorems.hex_f3.hex_0a.Thm_GlobalTheory_HeckeScal_appLE_ne_zero_of_sv
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_HeckeScal_absNorm_pow_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_7c.hex_73.Thm_GlobalTheory_FrameGenerator_secGen_of_secNZ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_81.hex_ca.Thm_GlobalTheory_Frames_ChgBC_gx_ext
import Theorems.hex_8e.hex_cc.Thm_GlobalTheory_Frames_NonzeroGenerates_scal_one
import Theorems.hex_5c.hex_d2.Thm_GlobalTheory_Frames_NonzeroGenerates_secNZ_pull
import Theorems.hex_97.hex_b6.Thm_GlobalTheory_Frames_secGen_of_secNZ
import Theorems.hex_fa.hex_07.Thm_GlobalTheory_Frames_secNZ_of_secGen
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_20.hex_be.Thm_GlobalTheory_HeckeFrCompare_gx_ext
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_a9.hex_cf.Thm_GlobalTheory_T_existsUnique_scaledBaseChange_fibreSection
import Theorems.hex_8f.hex_31.Thm_GlobalTheory_T_heckeKernel_sum_eq_card_torsion_mul_trace
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_d1.hex_8c.Thm_GlobalTheory_ThetaNZ_exists_ratPt_sv_ne_zero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_7e.hex_c9.Thm_GlobalTheory_ThetaTrace_sv_smul
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_ae.hex_1d.Thm_GlobalTheory_UnifBaseChange_scal_one
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_40.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_gx_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeckeScal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
namespace GlobalTheory.HeckeScal
theorem _root_.solution {c : Coeff l} {P : Ideal (𝓞 E)} {p i n : ℕ} {T : Type} [CommRing T] [Algebra c.F T]
    {y : FrPt Xo c T} {x' : Sp T ⟶ Xo.X} {Ψ : Gx y.x ⟶ Gx x'} {σ : Fin n → (Over.mk y.x ⟶ Xo.univ.t.G)}
    {s₀ : LB.Sec (PPx x')} (hadm : admitted l P p) (hfam : IsHeckeFam P p i Ψ) (hlist : IsListed Ψ σ)
    (hgen : SecGen x' s₀) {β : LB.Gen (isoLB Xo.univ.t.G Xo.univ.t.PP Ψ ((p : ℤ) ^ 2))}
    (hβ : IsRigIso Xo.univ.t.G Xo.univ.t.PP Ψ _ β)
    {s₁ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x))}
    (hs₁ : IsMulPull Xo.univ.t.G Xo.univ.t.PP p y.s s₁)
    {t t₀ : LB.Sec (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x))}
    (ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx y.x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
        sv Xo.univ.t.G Xo.univ.t.PP t r z J = (val β r z J).val *
          ∑ j, ((val β (r ≫ (translT Xo.univ.t.G (σ j)).left) z J)⁻¹).val *
            sv Xo.univ.t.G Xo.univ.t.PP s₁ (r ≫ (translT Xo.univ.t.G (σ j)).left) z J ∧
        sv Xo.univ.t.G Xo.univ.t.PP t₀ r z J =
          sv Xo.univ.t.G Xo.univ.t.PP s₀ (r ≫ Ψ) z J * (val β r z J).val)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (χ : T →ₐ[c.F] Ω) (y₁ : FrPt Xo c Ω)
    (x₁' : Sp Ω ⟶ Xo.X) (Ψ₁ : Gx y₁.x ⟶ Gx x₁') (s' : LB.Sec (PPx x₁')) (hFr : FrMap χ y y₁)
    (hΨ₁ : IsFib χ.toRingHom Ψ Ψ₁) (hth : IsThGen x₁' s')
    (htr : IsThetaTrace Xo.univ.t.G Xo.univ.t.PP Ψ₁ p y₁.s s') :
    n / Ideal.absNorm P ^ i ≠ 0 ∧ ∃ (α' : Ω) (s₀₁ : LB.Sec (PPx x₁')), SecBC χ.toRingHom 1 x' x₁' s₀ s₀₁ ∧
      (∀ j, s'.f j = scal x₁' α' j * s₀₁.f j) ∧
      (∀ w : Sp Ω ⟶ Gx y.x, w ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = spMap χ.toRingHom →
        ∀ j (hj : ⊤ ≤ w ⁻¹ᵁ (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).U j),
          (w.appLE _ ⊤ hj).hom (t.f j) =
            toΓ Ω (((n / Ideal.absNorm P ^ i : ℕ) : Ω) * α') * (w.appLE _ ⊤ hj).hom (t₀.f j)) ∧
      ∃ (j : (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).ι) (w : Sp Ω ⟶ Gx y.x) (hj : ⊤ ≤ w ⁻¹ᵁ (LPow Xo.univ.t.G Xo.univ.t.PP.L ((p : ℤ) ^ 2) (Over.mk y.x)).U j),
        w ≫ (fst (Over.mk y.x) Xo.univ.t.G).left = spMap χ.toRingHom ∧ (w.appLE _ ⊤ hj).hom (t₀.f j) ≠ 0 := by
  have hB : Out.SecBaseChangeSt := GlobalTheory.abelianSchemeLaws_all.1.secBaseChange
  have hp : 0 < p := hadm.2.2.1.pos
  obtain ⟨-, -, pm, pms, pmf, pmv⟩ := hFr
  obtain ⟨pm₁, pm', hpm, hpm', hc, hf⟩ := id hΨ₁
  obtain rfl : pm = pm₁ := GlobalTheory.HeckeFrCompare.gx_ext (by rw [pmf, hpm.2.2]) (by rw [pms, hpm.2.1])
  have hsy := sv_of_pull pm pms pmv
  obtain ⟨hker, hisog⟩ := hfam.2.2.2.2 Ω χ.toRingHom y₁.x x₁' Ψ₁ hΨ₁
  obtain ⟨e, he⟩ := hlist Ω χ.toRingHom y₁.x x₁' Ψ₁ hΨ₁
  obtain ⟨β₁, hβ₁, hvβ⟩ := rigIso_baseChange χ.toRingHom hpm hpm' hc hf hβ
  obtain ⟨s₁₁, hs₁₁, hvs⟩ := mulPull_baseChange χ.toRingHom hpm hsy hs₁
  have heps := GlobalTheory.T.heckeKernel_sum_eq_card_torsion_mul_trace E H Dw l Xo Ω y₁.x x₁' Ψ₁ p n y₁.s s' β₁ s₁₁ e hisog hth htr hβ₁ hs₁₁
  haveI : Finite (transKer Xo.univ.t.G Ψ₁) := Finite.of_equiv _ e
  have hm := card_tors_mul hp hker e
  have hmpos := card_tors_pos (C := transKer Xo.univ.t.G Ψ₁) (p := p)
  have hmeq : Nat.card {a // a ∈ transKer Xo.univ.t.G Ψ₁ ∧ a ^ p = 1} = n / Ideal.absNorm P ^ i := by
    rw [← hm, Nat.mul_div_cancel _ (absNorm_pow_pos hadm)]

  obtain ⟨s₀₁, hs₀₁, -⟩ := GlobalTheory.T.existsUnique_scaledBaseChange_fibreSection E H Dw l Xo T Ω χ.toRingHom 1 x' x₁' hpm'.1 s₀
  have hg₀₁ : SecGen x₁' s₀₁ := GlobalTheory.Frames.secGen_of_secNZ hB E H Dw l Xo Ω x₁' s₀₁
    (NonzeroGenerates.secNZ_pull hpm'.1 hs₀₁ (GlobalTheory.Frames.secNZ_of_secGen hB E H Dw l Xo T x' s₀ hgen))
  have hv₀ : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx x₁') (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sv Xo.univ.t.G Xo.univ.t.PP s₀₁ r z J = sv Xo.univ.t.G Xo.univ.t.PP s₀ (r ≫ pm') z J := by
    obtain ⟨pmB, sB, fB, vB⟩ := hs₀₁
    obtain rfl : pmB = pm' := GlobalTheory.HeckeFrCompare.gx_ext (by rw [fB, hpm'.2.2]) (by rw [sB, hpm'.2.1])
    exact sv_of_pull pmB sB fun j hj => by
      have := vB j hj
      erw [NonzeroGenerates.scal_one, _root_.one_mul] at this
      exact this
  obtain ⟨α', hα', -⟩ := hg₀₁ s'

  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Gx y₁.x) (z : Z) (J), Good Xo.univ.t.PP.L z J →
      sv Xo.univ.t.G Xo.univ.t.PP t (r ≫ pm) z J = ((n / Ideal.absNorm P ^ i : ℕ) : Z.presheaf.stalk z) *
        gs (r ≫ (fst (Over.mk y₁.x) Xo.univ.t.G).left) z ⊤ (toΓ Ω α') *
          sv Xo.univ.t.G Xo.univ.t.PP t₀ (r ≫ pm) z J := by
    intro Z r z J hJ
    obtain ⟨h1, h2⟩ := ht Z (r ≫ pm) z J hJ
    have hsum : ∑ j, ((val β ((r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left) z J)⁻¹).val *
        sv Xo.univ.t.G Xo.univ.t.PP s₁ ((r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left) z J =
        (Nat.card {a // a ∈ transKer Xo.univ.t.G Ψ₁ ∧ a ^ p = 1} : Z.presheaf.stalk z) *
          sv Xo.univ.t.G Xo.univ.t.PP s' (r ≫ Ψ₁) z J := by
      rw [heps Z r z J hJ]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e₁ : (r ≫ pm) ≫ (translT Xo.univ.t.G (σ j)).left = (r ≫ (translT Xo.univ.t.G (e j).1).left) ≫ pm := by
        rw [Category.assoc, Category.assoc, translT_comp_can χ.toRingHom (σ j) (e j).1 hpm (he j)]
      rw [e₁, ← hvβ _ _ z J hJ, ← hvs _ _ z J hJ]
    have hs' := sv_smul (A := Xo.univ.t.G) (L := Xo.univ.t.PP) (T := Over.mk x₁') (a := toΓ Ω α') hα' (r ≫ Ψ₁) z hJ
    have h0 : sv Xo.univ.t.G Xo.univ.t.PP s₀ ((r ≫ pm) ≫ Ψ) z J = sv Xo.univ.t.G Xo.univ.t.PP s₀₁ (r ≫ Ψ₁) z J := by
      rw [hv₀ _ _ z J hJ, Category.assoc, Category.assoc, hc]
    rw [h1, h2, hsum, hs', h0, hmeq, Category.assoc, hf]
    ring
  refine ⟨(Nat.pos_of_ne_zero (by rw [← hmeq]; exact hmpos.ne')).ne', α', s₀₁, hs₀₁, hα', ?_, ?_⟩
  · intro w hw j hj
    let b : Over.mk y₁.x ⟶ Xo.univ.t.G := Over.homMk (w ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) (by
      show (w ≫ (snd (Over.mk y.x) Xo.univ.t.G).left) ≫ Xo.univ.t.G.hom = y₁.x
      rw [Category.assoc, GlobalTheory.HeckeFrCompare.snd_hom, reassoc_of% hw, hpm.1])
    have hw₁f : (lift (𝟙 (Over.mk y₁.x)) b).left ≫ (fst (Over.mk y₁.x) Xo.univ.t.G).left = 𝟙 _ :=
      GlobalTheory.HeckeFrCompare.lift_l_fst _ _
    have hw₁ : (lift (𝟙 (Over.mk y₁.x)) b).left ≫ pm = w := GlobalTheory.HeckeFrCompare.gx_ext
      (by rw [Category.assoc, hpm.2.2, reassoc_of% hw₁f]; exact hw.symm)
      (by rw [Category.assoc, hpm.2.1, GlobalTheory.HeckeFrCompare.lift_l_snd]; rfl)
    refine appLE_eq_of_sv w t t₀ _ (fun z J hJ => ?_) j hj
    rw [← hw₁, hv _ _ z J hJ, hw₁f, map_mul, gs_mul (𝟙 (Sp Ω)) z ⊤ trivial, map_natCast]
    congr 2
    rw [gs_eq (𝟙 (Sp Ω)) z ⊤ trivial, map_natCast, map_natCast]
  · obtain ⟨w', hw'f, hw'nz⟩ := exists_ratPt_sv_ne_zero (hg₀₁ : IsThGen x₁' s₀₁)
    let b' : Over.mk x₁' ⟶ Xo.univ.t.G := Over.homMk (w' ≫ (snd (Over.mk x₁') Xo.univ.t.G).left) (by
      show (w' ≫ (snd (Over.mk x₁') Xo.univ.t.G).left) ≫ Xo.univ.t.G.hom = x₁'
      rw [Category.assoc, GlobalTheory.HeckeFrCompare.snd_hom, reassoc_of% hw'f])
    obtain ⟨a, ha⟩ := hisog.2.2.1 b'
    have hb' : (lift (𝟙 (Over.mk x₁')) b').left = w' := GlobalTheory.HeckeFrCompare.gx_ext
      (by rw [GlobalTheory.HeckeFrCompare.lift_l_fst, hw'f]; rfl) (by rw [GlobalTheory.HeckeFrCompare.lift_l_snd]; rfl)
    have hr₁ : (lift (𝟙 (Over.mk y₁.x)) a).left ≫ Ψ₁ = w' := ha.trans hb'
    obtain ⟨z⟩ : Nonempty (Sp Ω) := ⟨show PrimeSpectrum Ω from ⟨⊥, Ideal.isPrime_bot⟩⟩
    choose I hI using fun ψ : Sp Ω ⟶ Xo.univ.t.G.left => exists_chart Xo.univ.t.PP.isLB (ψ z)
    have hJ : Good Xo.univ.t.PP.L z I := hI
    have hwq : ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) ≫ (fst (Over.mk y.x) Xo.univ.t.G).left =
        spMap χ.toRingHom := by
      rw [Category.assoc, hpm.2.2, GlobalTheory.HeckeFrCompare.lift_l_fst_assoc]; exact Category.id_comp _
    have hne : sv Xo.univ.t.G Xo.univ.t.PP t₀ ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) z I ≠ 0 := by
      rw [(ht _ _ z I hJ).2, Category.assoc, ← hc, ← Category.assoc, ← hv₀ _ _ z I hJ, hr₁]
      intro h0
      exact hw'nz z I hJ (by simpa using congrArg (· * ((val β ((lift (𝟙 (Over.mk y₁.x)) a).left ≫ pm) z I)⁻¹).val) h0)
    obtain ⟨j, hj, hne'⟩ := appLE_ne_zero_of_sv _ t₀ z I hJ hne
    exact ⟨j, _, hj, hwq, hne'⟩
end GlobalTheory.HeckeScal
