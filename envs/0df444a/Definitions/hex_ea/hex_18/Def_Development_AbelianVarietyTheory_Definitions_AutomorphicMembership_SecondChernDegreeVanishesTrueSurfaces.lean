-- Prove2me | Definitions.hex_ea.hex_18.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SecondChernDegreeVanishesTrueSurfaces
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:43:22.634903+00:00
-- url     : https://prove2.me/theorems/ea180523-0983-5e74-9026-7a9a62054e6b
-- title:
--   Second Chern Degree Vanishes True Surfaces
-- statement:
--   Definitions and structural lemmas for Second Chern Degree Vanishes True Surfaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/SecondChernDegreeVanishesTrueSurfaces.lean

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_e1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegOfRankPullbackIso
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjOverCompFinite
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimRingOfIntegers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_1d.hex_53.Thm_GlobalTheory_CoordToExt_exists_iso
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_94.hex_f7.Thm_GlobalTheory_CxLine_degOfRank_pullback_iso
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_DualPull_isIso_theta
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_7a.hex_b1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_degCh2_congr
import Theorems.hex_ed.hex_87.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_degCh2_congr
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_c7.hex_5e.Thm_GlobalTheory_LieVB_isVB_omega
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_5f.hex_a4.Thm_GlobalTheory_PPAS_isPrincipalPol_pull
import Theorems.hex_86.hex_6a.Thm_GlobalTheory_PPAS_isVB_omega
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_98.hex_2f.Thm_GlobalTheory_ProjSpace_isProjOver_polAV
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_f8.hex_50.Thm_GlobalTheory_ProjVar_CxExt_lift_of
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_ProjVar_CxExt_map_of
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_21.hex_3a.Thm_GlobalTheory_ProjVar_Var_exists_iso
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_VB_isFrame_one
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_1c.hex_c7.Thm_GlobalTheory_cxDeg_congr
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_47.hex_1d.Thm_GlobalTheory_isProjOver_comp_of_finite
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.ProjVar.CxExt.lift_of
attribute [local simp] GlobalTheory.ProjVar.CxExt.map_of
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_add
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_const
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_neg
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_ofEff
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero
attribute [local simp] GlobalTheory.Vert.VertDiv.vCls_cls
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Limits (pullback)
open GlobalTheory.VB Formalism.BasicNotions
open GlobalTheory.LieVB (omega omegaBase)
open GlobalTheory.Vert (SmallPic smallPicEquiv)
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol IsProjSurface degCh2)
open scoped CategoryTheory.Obj
namespace GlobalTheory.ShFam.Pad
structure ProjCode (R : Type) [CommRing R] : Type where

  n : ℕ

  I : (PSpace R n).IdealSheafData
namespace ProjCode
variable {R : Type} [CommRing R] (C : ProjCode R)
def X : Scheme.{0} := C.I.subscheme
def str : C.X ⟶ Sp R := C.I.subschemeι ≫ PSpace.str R C.n
theorem isProjOver : IsProjOver C.str :=
  ⟨C.n, C.I.subschemeι, inferInstanceAs (IsClosedImmersion C.I.subschemeι), rfl⟩
instance algebra : Algebra R Γ(C.X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ C.str.appTop).hom.toAlgebra
theorem strHom_eq {k : Type} [Field k] (C : ProjCode k) : strHom k C.X = C.str :=
  GlobalTheory.strHom_eq fun _ => rfl
theorem exists_iso {Y : Scheme.{0}} {f : Y ⟶ Sp R} (h : IsProjOver f) :
    ∃ (C : ProjCode R) (e : C.X ≅ Y), e.hom ≫ f = C.str := by
  obtain ⟨n, i, _, hi⟩ := h
  have hk : i.ker.subschemeι.ker = i.ker := Scheme.IdealSheafData.ker_subschemeι _
  have := IsClosedImmersion.isIso_lift _ _ hk
  let e := asIso (IsClosedImmersion.lift _ i hk.le)
  have he : e.hom ≫ i.ker.subschemeι = i := IsClosedImmersion.lift_fac _ _ _
  refine ⟨⟨n, i.ker⟩, e.symm, ?_⟩
  change e.inv ≫ f = i.ker.subschemeι ≫ PSpace.str R n
  rw [Iso.inv_comp_eq, reassoc_of% he, hi]
end ProjCode
abbrev toSpZ (Y : Scheme.{0}) : Y ⟶ Sp ℤ := specZIsTerminal.from Y
theorem isProjOver_toSpZ {R : Type} [CommRing R] [Module.Finite ℤ R] {Y : Scheme.{0}}
    {f : Y ⟶ Sp R} (h : IsProjOver f) : IsProjOver (toSpZ Y) := by
  obtain ⟨N, i, hi, -⟩ := h
  have hb : IsFinite (spMap (Int.castRingHom R)) := by
    rw [spMap, IsFinite.SpecMap_iff]
    exact (RingHom.finite_algebraMap (A := ℤ) (B := R)).2 inferInstance
  have P := GlobalTheory.ProjSpace.isPullback_baseChange N (Int.castRingHom R)
  have hf : IsFinite (GlobalTheory.ProjSpace.baseChange N (Int.castRingHom R)) :=
    MorphismProperty.of_isPullback P.flip hb
  have := isProjOver_comp_of_finite ℤ (PSpace ℤ N) Y
    (i ≫ GlobalTheory.ProjSpace.baseChange N (Int.castRingHom R)) (PSpace.str ℤ N) inferInstance
    ⟨N, 𝟙 _, inferInstance, Category.id_comp _⟩
  exact specZIsTerminal.hom_ext _ (toSpZ Y) ▸ this
theorem isArithVar_toSpZ {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}
    (h : IsArithVar p D) : IsArithVar (toSpZ Y) D :=
  have := h.finite
  ⟨inferInstance, inferInstance, h.isIntegral, isProjOver_toSpZ h.isProjOver,
    specZIsTerminal.hom_ext (p ≫ spMap (Int.castRingHom k))
      (toSpZ Y ≫ spMap (Int.castRingHom ℤ)) ▸ h.flat, h.dim_eq⟩
structure PPCode (S : Scheme.{0}) : Type where

  C : ProjCode ℤ

  π : C.X ⟶ S

  [grp : GrpObj (Over.mk π)]

  isAb : IsAbelianScheme (Over.mk π)

  g : ℕ

  pos : 1 ≤ g

  smoothDim : SmoothOfRelativeDimension g π

  c : SmallPic (Over.mk π ⊗ Over.mk π).left

  isPol : IsPrincipalPol (Over.mk π) (smallPicEquiv _ c)
namespace PPCode
variable {S S' : Scheme.{0}}
def P (Q : PPCode S) : PPAS S :=
  letI := Q.grp
  { A := Over.mk Q.π, isAb := Q.isAb, g := Q.g, smoothDim := Q.smoothDim,
    c := smallPicEquiv _ Q.c, isPol := Q.isPol }
@[simp] theorem P_g (Q : PPCode S) : Q.P.g = Q.g := rfl
theorem isProjOver (Q : PPCode S) : IsProjOver (toSpZ Q.P.A.left) :=
  (specZIsTerminal.hom_ext Q.C.str (toSpZ Q.C.X) ▸ Q.C.isProjOver : IsProjOver (toSpZ Q.C.X))
theorem exists_isPull (P : PPAS S) (hg : 1 ≤ P.g) (f : S' ⟶ S)
    (h : IsProjOver (toSpZ (pullback P.A.hom f))) :
    ∃ (Q : PPCode S') (φ : Q.P.A.left ⟶ P.A.left), Q.g = P.g ∧ Q.P.IsPull P f φ := by
  obtain ⟨C, e, -⟩ := ProjCode.exists_iso h
  let B := (Over.pullback f).obj P.A
  let ε : B ≅ Over.mk (e.hom ≫ pullback.snd P.A.hom f) :=
    Over.isoMk e.symm (e.inv_hom_id_assoc _)
  letI := GrpObj.ofIso ε
  have : IsMonHom ε.hom := isMonHom_ofIso ε
  have : IsMonHom ε.symm.hom := inferInstanceAs (IsMonHom ε.inv)
  have H := ((isGrpPullback_of_iso ε.symm).comp (isGrpPullback_pullback P.A f)).congr
    (Category.id_comp f) rfl
  refine ⟨⟨C, _, PolPull.isAbelianScheme_of_isGrpPullback P.isAb H, P.g, hg,
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback H.1 P.smoothDim,
    (smallPicEquiv _).symm (CechPic.pull (sqMap H.1.w) P.c), ?_⟩, _, rfl, H, ?_⟩
  · rw [AddEquiv.apply_symm_apply]
    exact PPAS.isPrincipalPol_pull H P.isPol
  · exact AddEquiv.apply_symm_apply _ _
theorem exists_isPull_of_isIso (P : PPAS S) (hg : 1 ≤ P.g) (f : S' ⟶ S) [IsIso f]
    (h : IsProjOver (toSpZ P.A.left)) :
    ∃ (Q : PPCode S') (φ : Q.P.A.left ⟶ P.A.left), Q.g = P.g ∧ Q.P.IsPull P f φ :=
  exists_isPull P hg f (isProjOver_toSpZ
    (isProjOver_comp_of_finite ℤ _ _ (pullback.fst P.A.hom f) _ inferInstance h))
theorem exists_const {R : Type} [CommRing R] [Module.Finite ℤ R] (P : Out.PolAV (Sp R))
    (hg : 1 ≤ P.g) {f : S' ⟶ Sp R} (hf : IsProjOver f) :
    ∃ (Q : PPCode S') (φ : Q.P.A.left ⟶ P.A.left), Q.g = P.g ∧ Q.P.IsPull (.ofPolAV P) f φ :=
  exists_isPull (.ofPolAV P) hg f
    (isProjOver_toSpZ (ProjSpace.isProjOver_pullback (ProjSpace.isProjOver_polAV P) hf))
end PPCode
def omegaPullIso {S S' : Scheme.{0}} {P : PPAS S} {P' : PPAS S'} {f : S' ⟶ S}
    {φ : P'.A.left ⟶ P.A.left} (h : P'.IsPull P f φ) :
    (Scheme.Modules.pullback f).obj (omega P.A) ≅ omega P'.A := asIso (omegaBase h.1)
structure Surf : Type where

  C : ProjCode ℤ

  arith : IsArithVar C.str 1

  A : PPCode C.X
namespace Surf
variable (s : Surf)
instance : IsIntegral s.C.X := s.arith.isIntegral
def ch2 : ℝ := s.A.P.ch2Omega s.C.str
def degOm : ℝ := s.A.P.degOmega s.C.str
end Surf
theorem cxDeg_pullback_iso {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k}
    (e : Y ≅ X) (w : e.hom ≫ p = q) (E : X.Modules) (r : ℕ) :
    cxDeg q ((Scheme.Modules.pullback e.hom).obj E) r = cxDeg p E r := by
  subst w
  let ε : cxFibre (e.hom ≫ p) ≅ cxFibre p := @asIso _ _ _ _ (pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _)
    (by simp) (by simp)) (Limits.pullback.map_isIso ..)
  have h₁ : ε.hom ≫ cxFibre.fst p = cxFibre.fst (e.hom ≫ p) ≫ e.hom := pullback.lift_fst _ _ _
  have h₂ : ε.hom ≫ cxFibre.snd p = cxFibre.snd (e.hom ≫ p) :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hf (r : ℂ) : ε.hom.appTop (algebraMap ℂ Γ(cxFibre p, ⊤) r) =
      algebraMap ℂ Γ(cxFibre (e.hom ≫ p), ⊤) r := by
    change _ = (cxFibre.snd (e.hom ≫ p)).appTop _
    rw [← h₂, Scheme.Hom.comp_appTop]
    rfl
  rw [cxDeg, cxDeg, ← CxLine.degOfRank_pullback_iso ε hf]
  exact degOfRank_congr ℂ ((Scheme.Modules.pullbackComp _ _).app E ≪≫
    (Scheme.Modules.pullbackCongr h₁.symm).app E ≪≫ ((Scheme.Modules.pullbackComp _ _).app E).symm)
theorem Surf.exists_iso {X : Scheme.{0}} {p : X ⟶ Sp ℤ} (hX : IsArithVar p 1) (P : PPAS X)
    (hg : 1 ≤ P.g) (h : IsProjOver (toSpZ P.A.left)) :
    ∃ (s : Surf) (e : s.C.X ≅ X) (φ : s.A.P.A.left ⟶ P.A.left), e.hom ≫ p = s.C.str ∧
      s.A.g = P.g ∧ s.A.P.IsPull P e.hom φ ∧ s.degOm = P.degOmega p := by
  obtain ⟨C, e, he⟩ := ProjCode.exists_iso hX.isProjOver
  obtain ⟨Q, φ, hQ, H⟩ := PPCode.exists_isPull_of_isIso P hg e.hom h
  have := hX.isIntegral
  have := hX.flat
  refine ⟨⟨C, ⟨inferInstance, inferInstance, .of_isIso e.inv, C.isProjOver, ?_, ?_⟩, Q⟩, e, φ, he,
    hQ, H, congrArg Int.cast ?_⟩
  · rw [← he, Category.assoc]
    infer_instance
  · exact (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).trans hX.dim_eq
  · rw [PPAS.degOmega, PPAS.degOmega, ← cxDeg_congr (omegaPullIso H), cxDeg_pullback_iso e he,
      PPCode.P_g, hQ]
structure SurfFp : Type where

  p : ℕ

  [prime : Fact p.Prime]

  C : ProjCode (ZMod p)

  surf : IsProjSurface (ZMod p) C.X

  A : PPCode C.X
namespace SurfFp
attribute [instance] prime
variable (s : SurfFp)
instance : IsIntegral s.C.X := s.surf.1
def ch2Q : ℚ := degCh2 (ZMod s.p) (omega s.A.P.A) s.A.g
def ch2 : ℝ := s.ch2Q
open IndefiniteRowSideFullHecke.GenericFiniteMaps in

def IsFlagCh2 (a : ℚ) : Prop :=
  ∃ (T : Scheme.{0}) (_ : Algebra (ZMod s.p) Γ(T, ⊤)) (_ : IsIntegral T) (ρ : T ⟶ s.C.X) (m : ℕ)
    (l : List (LB T)), IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface (ZMod s.p) T ∧
      ρ ≫ strHom (ZMod s.p) s.C.X = strHom (ZMod s.p) T ∧ IsGenFinite ρ m ∧
      HasFlag ((Scheme.Modules.pullback ρ).obj (omega s.A.P.A)) l ∧
      a = (l.map fun L => (interNum (ZMod s.p) (structureModule T) ![L, L] : ℚ) / 2).sum / m
end SurfFp
theorem degCh2_pullback_iso {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)]
    [Algebra k Γ(Y, ⊤)] (e : Y ≅ X) (w : e.hom ≫ strHom k X = strHom k Y) {E : X.Modules} {r : ℕ}
    (hE : IsVB E r) : degCh2 k ((Scheme.Modules.pullback e.hom).obj E) r = degCh2 k E r := by
  have hf (a : k) : e.hom.appTop (algebraMap k Γ(X, ⊤) a) = algebraMap k Γ(Y, ⊤) a := by
    rw [algebraMap_eq_strHom, algebraMap_eq_strHom, ← w, Scheme.Hom.comp_appTop]
    rfl
  have := DualPull.isIso_theta e.hom hE
  have h₁ := CxLine.degOfRank_pullback_iso e hf E r
  have h₂ := CxLine.degOfRank_pullback_iso e hf (dual E) r
  rw [degOfRank_congr k (asIso (DualPull.theta e.hom E))] at h₂
  simp only [degOfRank] at h₁ h₂
  rw [degCh2, degCh2]
  congr 2
  linarith
theorem SurfFp.exists_iso (p : ℕ) [Fact p.Prime] {T : Scheme.{0}} [Algebra (ZMod p) Γ(T, ⊤)]
    (hT : IsProjSurface (ZMod p) T) (P : PPAS T) (hg : 1 ≤ P.g) (h : IsProjOver (toSpZ P.A.left)) :
    ∃ (s : SurfFp) (e : s.C.X ≅ T) (φ : s.A.P.A.left ⟶ P.A.left), s.p = p ∧ s.A.g = P.g ∧
      s.A.P.IsPull P e.hom φ ∧ s.ch2Q = degCh2 (ZMod p) (omega P.A) P.g := by
  obtain ⟨C, e, he⟩ := ProjCode.exists_iso hT.2.2
  obtain ⟨Q, φ, hQ, H⟩ := PPCode.exists_isPull_of_isIso P hg e.hom h
  have := hT.1
  refine ⟨⟨p, C, ⟨.of_isIso e.inv, ?_, C.strHom_eq ▸ C.isProjOver⟩, Q⟩, e, φ, rfl, hQ, H, ?_⟩
  · exact (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).trans hT.2.1
  · change degCh2 (ZMod p) (omega Q.P.A) Q.g = _
    rw [← IndefiniteRowSideFullHecke.ZeroSectionBase.degCh2_congr (omegaPullIso H), hQ,
      degCh2_pullback_iso e (he.trans C.strHom_eq.symm) P.isVB_omega]
structure SurfSt : Type 1 where

  Surf : Type

  surfCh2 : Surf → ℝ

  surfDegOm : Surf → ℝ

  SurfFp : Type

  surfFpCh2 : SurfFp → ℝ
def surfSt : SurfSt where
  Surf := Surf
  surfCh2 := Surf.ch2
  surfDegOm := Surf.degOm
  SurfFp := SurfFp
  surfFpCh2 := SurfFp.ch2
namespace SurfSt
variable {D : D7}
def of (X : DivX D) : SurfSt := ⟨X.Surf, X.surfCh2, X.surfDegOm, X.SurfFp, X.surfFpCh2⟩
def put (t : SurfSt) (X : DivX D) : DivX D :=
  { X with
    Surf := t.Surf
    surfCh2 := t.surfCh2
    surfDegOm := t.surfDegOm
    SurfFp := t.SurfFp
    surfFpCh2 := t.surfFpCh2 }
@[simp] theorem of_put (t : SurfSt) (X : DivX D) : of (t.put X) = t := rfl
@[simp] theorem put_of (X : DivX D) : (of X).put X = X := rfl
end SurfSt
variable {D : D7} {X : DivX D}
def HasTrueSurf (X : DivX D) : Prop := SurfSt.of X = surfSt
theorem Surf.exists_const (F : Type) [Field F] [NumberField F] (W : _root_.WeierstrassCurve (𝓞 F))
    [W.IsElliptic] : ∃ (s : Surf) (e : s.C.X ≅ PSpace (𝓞 F) 1)
      (φ : s.A.P.A.left ⟶ (WeierstrassCurve.ellPolAV W).A.left), s.A.g = 1 ∧
        s.A.P.IsPull (.ofPolAV (WeierstrassCurve.ellPolAV W)) (e.hom ≫ PSpace.str (𝓞 F) 1) φ := by
  have h := ProjModel.isArithVar_pspace (𝓞 F) (ProjModel.ringKrullDim_ringOfIntegers F) 1
  obtain ⟨Q, -⟩ := PPCode.exists_const (WeierstrassCurve.ellPolAV W) le_rfl h.isProjOver
  obtain ⟨s, e, -⟩ := Surf.exists_iso (isArithVar_toSpZ h) Q.P Q.pos Q.isProjOver
  obtain ⟨Q', φ, hg, H⟩ := PPCode.exists_const (WeierstrassCurve.ellPolAV W) le_rfl
    (isProjOver_comp_of_finite _ _ _ e.hom _ inferInstance h.isProjOver)
  exact ⟨⟨s.C, s.arith, Q'⟩, e, φ, hg, H⟩
instance : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 5 * r) := ⟨fun r h => by
  have e : IsSquare (29 : ℚ) := ⟨2 * r - 5, by linear_combination (-4) * h⟩
  exact absurd (Rat.isSquare_ofNat_iff.1 e) (by decide +kernel)⟩
abbrev QuadraticFieldTwentyNine : Type := QuadraticAlgebra ℚ 1 5
instance : NumberField QuadraticFieldTwentyNine := NumberField.of_module_finite ℚ _
theorem omega_sq_sqrtTwentyNine : (QuadraticAlgebra.omega : QuadraticFieldTwentyNine) ^ 2 = 1 + 5 * QuadraticAlgebra.omega := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_add, Algebra.smul_def, Algebra.smul_def]
  simp
def fundamentalUnitSqrtTwentyNine : 𝓞 QuadraticFieldTwentyNine := ⟨QuadraticAlgebra.omega, Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X - 1,
  by monicity!, by simp [omega_sq_sqrtTwentyNine]⟩
theorem fundamentalUnit_sq : fundamentalUnitSqrtTwentyNine ^ 2 = 1 + 5 * fundamentalUnitSqrtTwentyNine := by
  refine RingOfIntegers.ext ?_
  simp only [map_pow, map_add, map_mul, map_one, map_ofNat]
  exact omega_sq_sqrtTwentyNine
def tateCurveSqrtTwentyNine : _root_.WeierstrassCurve (𝓞 QuadraticFieldTwentyNine) := ⟨1, 0, fundamentalUnitSqrtTwentyNine ^ 2, 0, 0⟩
theorem tateCurve_discriminant : tateCurveSqrtTwentyNine.Δ = -fundamentalUnitSqrtTwentyNine ^ 10 := by
  simp only [tateCurveSqrtTwentyNine, _root_.WeierstrassCurve.Δ, _root_.WeierstrassCurve.b₂,
    _root_.WeierstrassCurve.b₄, _root_.WeierstrassCurve.b₆, _root_.WeierstrassCurve.b₈]
  linear_combination (fundamentalUnitSqrtTwentyNine ^ 8 + 5 * fundamentalUnitSqrtTwentyNine ^ 7 - fundamentalUnitSqrtTwentyNine ^ 6) * fundamentalUnit_sq
instance : tateCurveSqrtTwentyNine.IsElliptic := ⟨tateCurve_discriminant ▸ ((IsUnit.of_mul_eq_one (fundamentalUnitSqrtTwentyNine - 5)
  (by linear_combination fundamentalUnit_sq)).pow 10).neg⟩
theorem Surf.exists_g_eq_one : ∃ s : Surf, s.A.g = 1 :=
  have ⟨s, _, _, h, _⟩ := Surf.exists_const QuadraticFieldTwentyNine tateCurveSqrtTwentyNine
  ⟨s, h⟩
instance : Nonempty Surf := Surf.exists_g_eq_one.nonempty
theorem SurfFp.exists_const (p : ℕ) [Fact p.Prime] (W : _root_.WeierstrassCurve (ZMod p))
    [W.IsElliptic] : ∃ (C : ProjCode (ZMod p)) (h : IsProjSurface (ZMod p) C.X) (A : PPCode C.X)
      (φ : A.P.A.left ⟶ (WeierstrassCurve.ellPolAV W).A.left),
        Nonempty (C.X ≅ PSpace (ZMod p) 2) ∧ (SurfFp.mk p C h A).A.g = 1 ∧
        A.P.IsPull (.ofPolAV (WeierstrassCurve.ellPolAV W)) C.str φ := by
  obtain ⟨C, e, -⟩ := ProjCode.exists_iso (ProjSpace.isProjOver_str (ZMod p) 2)
  obtain ⟨Q, φ, hg, H⟩ := PPCode.exists_const (WeierstrassCurve.ellPolAV W) le_rfl C.isProjOver
  have := ProjSpace.isIntegral_of_isDomain (ZMod p) 2
  exact ⟨C, ⟨.of_isIso e.inv, (IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso e).isHomeomorph).trans (ProjSpace.topologicalKrullDim_eq _ 2),
    C.strHom_eq ▸ C.isProjOver⟩, Q, φ, ⟨e⟩, hg, H⟩
theorem SurfFp.secondChernFinite_constantFamily (s : SurfFp) (P : PPAS (Sp (ZMod s.p))) (hg : P.g = 1) (hs : s.A.g = 1)
    {φ : s.A.P.A.left ⟶ P.A.left} (H : s.A.P.IsPull P s.C.str φ) : s.ch2Q = 0 := by
  obtain ⟨U, t, hU, ht⟩ := (hg ▸ P.isVB_omega : IsVB (omega P.A) 1) (IsLocalRing.closedPoint _)
  obtain rfl : U = ⊤ := top_le_iff.1 fun x _ => by
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint _)]
  have e : omega s.A.P.A ≅ structureModule s.C.X :=
    (omegaPullIso H).symm ≪≫ (ht.pullback s.C.str).iso (isFrame_one ⊤)
  have e' : dual (structureModule s.C.X) ≅ structureModule s.C.X :=
    (isFrame_one ⊤).dual.iso (isFrame_one ⊤)
  rw [ch2Q, IndefiniteRowSideFullHecke.ZeroSectionBase.degCh2_congr e, hs, degCh2, chi_congr _ e']
  simp [two_mul]
theorem SurfFp.exists_g_eq_one (p : ℕ) [Fact p.Prime] :
    ∃ s : SurfFp, s.p = p ∧ s.A.g = 1 ∧ s.ch2Q = 0 :=
  have ⟨C, h, A, _, _, hg, H⟩ := SurfFp.exists_const p (.ofJ 0)
  ⟨.mk p C h A, rfl, hg, SurfFp.secondChernFinite_constantFamily _ _ rfl hg H⟩
instance : Nonempty SurfFp := have ⟨s, _⟩ := SurfFp.exists_g_eq_one 2; ⟨s⟩
end GlobalTheory.ShFam.Pad


