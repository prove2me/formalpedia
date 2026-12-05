-- Prove2me | Definitions.hex_a7.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_BarCompSubsetClosure
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T23:01:57.035974+00:00
-- url     : https://prove2.me/theorems/a7e97416-4dde-5640-b969-19c36b2ba9fb
-- title:
--   Bar Comp Subset Closure
-- statement:
--   Definitions and structural lemmas for Bar Comp Subset Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BarCompSubsetClosure.lean

import Mathlib
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fb.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsResolProjSpace
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_7d.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DenseInterior_23def473f6482931
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LeastOrderBoundOfOrdTieTriv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_29.hex_92.Thm_GlobalTheory_AbLaw_SecBC_sec_ext
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_2d.hex_ce.Thm_GlobalTheory_AbLaw_Seesaw_sec_ext
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_1a.hex_ef.Thm_GlobalTheory_AllWt_cuspW_le_secZ
import Theorems.hex_56.hex_e1.Thm_GlobalTheory_AllWt_exOf_add
import Theorems.hex_5b.hex_a0.Thm_GlobalTheory_AllWt_liesOff_iff
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_fd.hex_d7.Thm_GlobalTheory_AmpleLocal_sec_ext
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_09.hex_ba.Thm_GlobalTheory_CompHS_IsoOver_bijective
import Theorems.hex_34.hex_f7.Thm_GlobalTheory_CompHS_IsoOver_bijective_pull
import Theorems.hex_d3.hex_d3.Thm_GlobalTheory_CompHS_Modif_bijective_pull
import Theorems.hex_db.hex_85.Thm_GlobalTheory_CompHS_isoOver_of_isOpenImmersion
import Theorems.hex_8d.hex_89.Thm_GlobalTheory_CompHS_restr_injective_of_dense
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_8e.hex_e5.Thm_GlobalTheory_Cris_SqExt_val_pull
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_ce.hex_30.Thm_GlobalTheory_FlagMod_FlagCover_IsVal_eq_val
import Theorems.hex_cb.hex_40.Thm_GlobalTheory_FlagMod_FlagCover_evR_toRule_of_isReduced
import Theorems.hex_a8.hex_a4.Thm_GlobalTheory_FlagMod_FlagCover_exists_alg_chartFr
import Theorems.hex_49.hex_ad.Thm_GlobalTheory_FlagMod_FlagCover_exists_toRule_eq
import Theorems.hex_c8.hex_90.Thm_GlobalTheory_FlagMod_FlagCover_isReduced_Yo
import Theorems.hex_5f.hex_41.Thm_GlobalTheory_FlagMod_FlagCover_isVal_val
import Theorems.hex_19.hex_63.Thm_GlobalTheory_FlagMod_FlagCover_toRule_injective
import Theorems.hex_2f.hex_62.Thm_GlobalTheory_FlagMod_FlagCover_toRule_mem_secZ
import Theorems.hex_03.hex_a2.Thm_GlobalTheory_FlagMod_FlagCover_val_eq
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_FlagMod_FlagCover_val_mul
import Theorems.hex_ee.hex_8e.Thm_GlobalTheory_FlagMod_Frames_LL_add_g
import Theorems.hex_bc.hex_2d.Thm_GlobalTheory_FlagMod_Frames_isLB_LL
import Theorems.hex_e2.hex_d9.Thm_GlobalTheory_FlagMod_ext_ev_field
import Theorems.hex_23.hex_73.Thm_GlobalTheory_FlagMod_frX_snd
import Theorems.hex_60.hex_11.Thm_GlobalTheory_FlagTan_IsDef_val_eq
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_FlagTan_snd_dir
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_ec.hex_d1.Thm_GlobalTheory_Frames_NonzeroGenerates_sec_ext
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_44.hex_3d.Thm_GlobalTheory_IsSymplecticBasis_bijective
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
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
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_32.hex_d0.Thm_GlobalTheory_Reg_TieUniq_sec_ext
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_ce.hex_57.Thm_GlobalTheory_SecGlue_sec_ext
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_TrivOrderTieCompare_isClopen_comp
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_d4.hex_ae.Thm_GlobalTheory_Vanishing_H0_bijective_ofSec_top
import Theorems.hex_f9.hex_6f.Thm_GlobalTheory_Vanishing_H0_val_fun_smul
import Theorems.hex_d2.hex_7e.Thm_GlobalTheory_Vanishing_H0_val_ofSec
import Theorems.hex_f3.hex_e5.Thm_GlobalTheory_Vanishing_H0_val_pull
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5f.hex_b5.Thm_GlobalTheory_WeilExp_val_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_4d.hex_6a.Thm_GlobalTheory_evalPair_C
import Theorems.hex_ac.hex_16.Thm_GlobalTheory_evalPair_X
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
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
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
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
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FlagTan.fst_dir
attribute [local simp] GlobalTheory.FlagTan.snd_dir
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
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
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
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
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.evalPair_C
attribute [local simp] GlobalTheory.evalPair_X
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.laurentEval_single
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
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GlobalTheory.torusCoord_apply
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
namespace GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0 GlobalTheory.HermTools GlobalTheory.HilbertSamuel
open GlobalTheory.AllWt (Psi secZ exOf wtOf cuspOn latOn normOn petOn GoodOn suppOn LiesOn LiesOff)
open GlobalTheory.FlagMod (FlagCover FlagModel Frames frX ev)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open GlobalTheory.CompHt (hodgeWt uPrime)
section Gaps
variable {N : ℕ}
def gap (v : Fin N → ℤ) (k : ℕ) : ℤ := if h : k + 1 < N then v ⟨k, by omega⟩ - v ⟨k + 1, h⟩ else 0
def ofGaps (a : ℕ) (g : ℕ → ℤ) : Fin N → ℤ := fun i => ∑ k ∈ Finset.range a, g k - ∑ k ∈ Finset.range i, g k
def floorGaps (a : ℕ) (n : ℤ) (v : Fin N → ℤ) : Fin N → ℤ := ofGaps a fun k => gap v k / n
def remGaps (a : ℕ) (n : ℤ) (v : Fin N → ℤ) : Fin N → ℤ := ofGaps a fun k => gap v k - n * (gap v k / n)
example : floorGaps 1 3 ![7, 0, -8] = ![2, 0, -2] ∧ remGaps 1 3 ![7, 0, -8] = ![1, 0, -2] ∧
    floorGaps 0 3 ![0, 1] = ![0, 1] := by decide
end Gaps
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
structure WtPar (Dw : Datum H) where

  u : AllWt.Weight Dw

  c₀ : ℤ

  a : ℕ

  T : ℕ
namespace WtPar
variable (P : WtPar Dw)
def T₁ : ℤ := P.T + dimFlag Dw + 1
def uMinus : AllWt.Weight Dw := P.u - P.c₀ • hodgeWt Dw
def u₁ : AllWt.Weight Dw := fun τ => floorGaps P.a P.T₁ ((P.uMinus - FlagTan.kap Dw) τ)
def rem : AllWt.Weight Dw := fun τ => remGaps P.a P.T₁ ((P.uMinus - FlagTan.kap Dw) τ)
def u₂ : AllWt.Weight Dw := P.u₁ + P.rem
def uc : AllWt.Weight Dw := FlagTan.kap Dw + P.u₂ + dimFlag Dw • P.u₁
def u' : AllWt.Weight Dw := uPrime Dw P.u₁
def ub : AllWt.Weight Dw := fun τ => floorGaps P.a (dimFlag Dw + 3) (P.u₁ τ)
def wt (j : ℕ) : AllWt.Weight Dw := P.uc + j • P.u₁
end WtPar
structure TorFlag (Xo : Moduli Dw l) (c : Coeff l) where

  Y : Model Xo c (RingHom.id c.F)

  smooth : SmoothOfRelativeDimension Dw.dim Y.s

  snc : ReciprocityTheory.AnForm.R.FinalTheorems.Snc (LogKS.boundary Y)

  logKS : LogKS.HasLogKS Y.t Y.s (LogKS.interior Y)

  flag : FlagModel Y
abbrev TorFlag.X (T : TorFlag Xo c) : FlagCover T.Y := T.flag.toFlagCover
section Flag
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y)
abbrev flagStr : X.YY ⟶ Sp c.F := X.π ≫ Y.s
def flagOpen : X.YY.Opens := X.π ⁻¹ᵁ LogKS.interior Y
instance isOpenImmersion_inc : IsOpenImmersion X.inc := inferInstanceAs (IsOpenImmersion (pullback.fst X.π Y.j))
theorem opensRange_inc : X.inc.opensRange = flagOpen X := Scheme.Hom.opensRange_pullbackFst _ _
theorem top_le_inc : ⊤ ≤ X.inc ⁻¹ᵁ flagOpen X := fun z _ => (opensRange_inc X).le ⟨z, rfl⟩
instance isReduced_flag : IsReduced X.YY :=
  have : ∀ x : X.YY, _root_.IsReduced (X.YY.presheaf.stalk x) := fun x => have := (X.normal x).1; inferInstance
  isReduced_of_isReduced_stalk _
theorem dense_flagOpen : Dense (flagOpen X : Set X.YY) := by
  have : IsIso (spMap (RingHom.id c.F)) := by
    show IsIso (Spec.map (𝟙 _))
    infer_instance
  let r := pullback.fst (X.π ≫ Y.s) (spMap (RingHom.id c.F))
  refine (r.surjective.denseRange.dense_image r.continuous X.dense).mono ?_
  rintro _ ⟨z, ⟨x, hx⟩, rfl⟩
  refine ⟨x, ?_⟩
  rw [Model.j, Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, FlagMod.genMap,
    pullback.lift_fst]
theorem ptY_str {S : Type} [CommRing S] [Algebra c.F S] (P : FrPt Xo c S) :
    X.ptY P ≫ flagStr X = spMap (algebraMap c.F S) := by
  rw [← Category.assoc, (X.lies_ptY P).1, Category.assoc, Model.j, Category.assoc, pullback.condition,
    ← Category.assoc Y.jQ, Y.jQ_over, ← Category.assoc, FlagMod.frX_snd]
  exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
def commonLL : Common X.F.LL where
  isLB := X.F.isLB_LL
  J := X.F.J
  U := X.F.U
  cover y := Opens.mem_iSup.1 (X.F.cover.ge (Set.mem_univ y))
  idx _ k := k
  mem _ _ _ := Iff.rfl
  add a b y k k' h h' := Units.ext <| by
    rw [Units.val_mul]
    refine (val_tr _ y (memInf h h')).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (val_tr _ y (memInf h h')) (val_tr _ y (memInf h h'))).symm)
    exact (congrArg (fun u => ger y (memInf h h') u.val) (X.F.LL_add_g a b k k')).trans (map_mul _ _ _)
variable {X} {e : Ix Dw → ℤ}
def toSecO (m : H0 (flagStr X) (X.LL e) (flagOpen X)) : X.SecO e := toSec (H0.pull X.inc (top_le_inc X) m)
theorem coef_toSecO {S : Type} [CommRing S] (m : H0 (flagStr X) (X.LL e) (flagOpen X)) (k : X.F.J) (w : Sp S ⟶ X.Yo)
    (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k) (hO : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ flagOpen X) :
    FlagCover.coef (toSecO m) k w hz = H0.val (B := X.LL e) (w ≫ X.inc) k hO hz m :=
  (val_ofSec (p := X.inc ≫ flagStr X) (O := ⊤) w (pIdx (X.LL e) X.inc k) le_top (FlagCover.le_pull hz) _).symm.trans
    ((congrArg _ (ofSec_toSec _)).trans (val_pull _ _ _ _ _ _ hO hz m))
theorem bijective_toSecO : Function.Bijective (toSecO : H0 (flagStr X) (X.LL e) (flagOpen X) → X.SecO e) :=
  (Equiv.ofBijective _ bijective_ofSec_top).symm.bijective.comp
    ((isoOver_of_isOpenImmersion X.inc (opensRange_inc X).ge).bijective_pull (X.F.isLB_LL e) _ le_top)
variable (X e) in

def ruleOf : H0 (flagStr X) (X.LL e) (flagOpen X) →ₗ[c.F] secZ Xo c e where
  toFun m := ⟨FlagCover.toRule (toSecO m), FlagCover.toRule_mem_secZ _⟩
  map_add' m m' := Subtype.ext <| funext₂ fun p P => by
    refine (FlagCover.IsVal.eq_val fun S' _ _ ψ P' hP k hz Q t hQ ht => ?_).symm
    have hO := FlagMod.le_preimage_map (z := X.pt P') X.inc (top_le_inc X) le_top
    change ψ (FlagCover.val _ P + FlagCover.val _ P) = _
    rw [map_add, FlagCover.isVal_val _ P S' ψ P' hP k hz Q t hQ ht, FlagCover.isVal_val _ P S' ψ P' hP k hz Q t hQ ht,
      coef_toSecO _ _ _ _ hO, coef_toSecO _ _ _ _ hO, coef_toSecO _ _ _ _ hO, map_add, mul_add]
  map_smul' a m := Subtype.ext <| funext₂ fun p P => by
    refine (FlagCover.IsVal.eq_val fun S' _ _ ψ P' hP k hz Q t hQ ht => ?_).symm
    have hO := FlagMod.le_preimage_map (z := X.pt P') X.inc (top_le_inc X) le_top
    change ψ (a • FlagCover.val _ P) = _
    rw [map_smul, FlagCover.isVal_val _ P S' ψ P' hP k hz Q t hQ ht, coef_toSecO _ _ _ _ hO, coef_toSecO _ _ _ _ hO,
      Algebra.smul_def, mul_left_comm]
    refine congrArg (_ * ·) (Eq.symm ((val_fun_smul (B := X.LL e) _ k hO hz _ m).trans (congrArg (· * _) ?_)))
    exact evalPt_algX_of_eq _ _ (by rw [X.pt_inc]; exact ptY_str X P') _ _ a
theorem bijective_ruleOf : Function.Bijective (ruleOf X e) := by
  have := X.isReduced_Yo Function.injective_id fun x => ⟨x, 1, one_ne_zero, mul_one x⟩
  refine ⟨fun m m' h => bijective_toSecO.1 (FlagCover.toRule_injective (congrArg Subtype.val h)), fun f => ?_⟩
  obtain ⟨s, hs⟩ := FlagCover.exists_toRule_eq (X := X) f.2
  obtain ⟨m, rfl⟩ := bijective_toSecO.2 s
  exact ⟨m, Subtype.ext hs⟩
variable (X e) in

def secOf : secZ Xo c e ≃ₗ[c.F] H0 (flagStr X) (X.LL e) (flagOpen X) :=
  (LinearEquiv.ofBijective _ bijective_ruleOf).symm
open Classical in

theorem evR_eq_val_secOf {S : Type} [CommRing S] [Algebra c.F S] [_root_.IsReduced S] (f : secZ Xo c e)
    {P Q : FrPt Xo c S} {k : X.F.J} {z : Sp S ⟶ X.YY} {hz : ⊤ ≤ z ⁻¹ᵁ X.F.U k} (hO : ⊤ ≤ z ⁻¹ᵁ flagOpen X)
    {t : Ix Dw → Sˣ} (hQ : X.F.ChartFr k z hz Q) (ht : FrBor t Q P) :
    evR Xo c f.1 P = (∏ ix, t ix ^ e ix).val * H0.val (B := X.LL e) z k hO hz (secOf X e f) := by
  obtain rfl : z = X.pt P ≫ X.inc := (FlagCover.eq_ptY (hQ.lies.frBor ht)).trans (X.pt_inc P).symm
  obtain ⟨m, rfl⟩ := (secOf X e).symm.surjective f
  rw [LinearEquiv.apply_symm_apply, ← coef_toSecO, ← FlagCover.val_eq _ hQ ht]
  exact FlagCover.evR_toRule_of_isReduced _ P
theorem exists_chartFr {S : Type} [CommRing S] (z : Sp S ⟶ X.YY) (hO : ⊤ ≤ z ⁻¹ᵁ flagOpen X) :
    ∃ _ : Algebra c.F S, ∀ (k : X.F.J) (hz : ⊤ ≤ z ⁻¹ᵁ X.F.U k), ∃ Q : FrPt Xo c S, X.F.ChartFr k z hz Q := by
  have hr : Set.range z ⊆ Set.range X.inc := by
    rintro _ ⟨s, rfl⟩; exact (opensRange_inc X).ge (hO (Set.mem_univ s))
  obtain ⟨w, rfl⟩ : ∃ w, w ≫ X.inc = z := ⟨_, IsOpenImmersion.lift_fac X.inc z hr⟩
  obtain ⟨a, h⟩ := FlagCover.exists_alg_chartFr w
  exact ⟨a, fun k hz => (h k hz).imp fun _ => And.left⟩
end Flag
section Component
variable {Y : Model Xo c (RingHom.id c.F)} (X : FlagCover Y) (Z : Comp Xo c)
variable (Y) in

def barComp : Y.X.Opens := ⟨(closure (Y.j '' (Z : Set (Xo.XF c))ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩
theorem j_mem_barComp (x : Xo.XF c) : Y.j x ∈ barComp Y Z ↔ x ∈ (Z : Set (Xo.XF c)) := by
  have h := Y.j.isOpenEmbedding.isOpenMap.preimage_closure_image Y.j.isOpenEmbedding.injective Y.j.continuous _
    (TrivOrderTieCompare.isClopen_comp Z).compl.isClosed
  exact (not_congr (Set.ext_iff.1 h x)).trans not_not
abbrev Y₀ : Scheme.{0} := (X.π ⁻¹ᵁ barComp Y Z).toScheme
abbrev inc₀ : Y₀ X Z ⟶ X.YY := (X.π ⁻¹ᵁ barComp Y Z).ι
abbrev str₀ : Y₀ X Z ⟶ Sp c.F := inc₀ X Z ≫ flagStr X
def U₀ : (Y₀ X Z).Opens := inc₀ X Z ⁻¹ᵁ flagOpen X
def bd₀ : Closeds (Y₀ X Z) := (U₀ X Z).compl
instance isReduced_Y₀ : IsReduced (Y₀ X Z) := isReduced_of_isOpenImmersion (inc₀ X Z)
theorem dense_U₀ : Dense (U₀ X Z : Set (Y₀ X Z)) :=
  (dense_flagOpen X).preimage (inc₀ X Z).isOpenEmbedding.isOpenMap
theorem ptY_le_iff {S : Type} [CommRing S] [Algebra c.F S] (P : FrPt Xo c S) :
    ⊤ ≤ X.ptY P ⁻¹ᵁ (X.π ⁻¹ᵁ barComp Y Z) ↔ LiesOn Z P := by
  rw [← Scheme.Hom.comp_preimage, (X.lies_ptY P).1]
  exact ⟨fun h s => (j_mem_barComp Z _).1 (h (Set.mem_univ s)), fun h s _ => (j_mem_barComp Z _).2 (h s)⟩
def IsVariety₀ : Prop :=
  SmoothOfRelativeDimension (dimFlag Dw) (str₀ X Z) ∧ IsProjOver (str₀ X Z) ∧ GeometricallyConnected (str₀ X Z)
abbrev LL₀ (e : Ix Dw → ℤ) : LB (Y₀ X Z) := (X.LL e).pull (inc₀ X Z)
abbrev L₀ (la : AllWt.Weight Dw) : LB (Y₀ X Z) := LL₀ X Z (exOf Dw la 0)
theorem exOf_add_zero (a b : AllWt.Weight Dw) : exOf Dw (a + b) 0 = exOf Dw a 0 + exOf Dw b 0 :=
  AllWt.exOf_add a b 0 0
def common₀ : Common (L₀ X Z) := ((commonLL X).pull (inc₀ X Z)).comap (fun la => exOf Dw la 0) exOf_add_zero
theorem isLB_L₀ (la : AllWt.Weight Dw) : (L₀ X Z la).IsLB := (common₀ X Z).isLB la
def sec₀ (e : Ix Dw → ℤ) : secZ Xo c e →ₗ[c.F] H0 (str₀ X Z) (LL₀ X Z e) (U₀ X Z) :=
  H0.pull (inc₀ X Z) le_rfl ∘ₗ (secOf X e).toLinearMap
theorem eq_zero_of_sec₀ {e : Ix Dw → ℤ} {f : secZ Xo c e} (hf : f.1 ∈ suppOn Z) (h : sec₀ X Z e f = 0) : f = 0 := by
  refine (secOf X e).map_eq_zero_iff.1 (LB.sec_ext fun k => FlagMod.ext_ev_field fun L _ z hz => ?_)
  have hO := FlagMod.le_preimage_mono inf_le_left hz
  have hk := FlagMod.le_preimage_mono inf_le_right hz
  refine Eq.trans (b := 0) ?_ (map_zero _).symm
  obtain ⟨_, hQ⟩ := exists_chartFr z hO
  obtain ⟨Q, hQ⟩ := hQ k hk
  by_cases hZ : LiesOn Z Q
  · have hY := (ptY_le_iff X Z Q).2 hZ
    rw [← FlagCover.eq_ptY hQ.lies] at hY
    have hr : Set.range z ⊆ Set.range (inc₀ X Z) := by
      rintro _ ⟨s, rfl⟩; exact ⟨⟨_, hY (Set.mem_univ s)⟩, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w, w ≫ inc₀ X Z = z := ⟨_, IsOpenImmersion.lift_fac _ z hr⟩
    exact (H0.val_pull (O := flagOpen X) (W := U₀ X Z) (inc₀ X Z) le_rfl w (pIdx (X.LL e) _ k) hO (fun s hs => mem_pIdx.2 (hk hs)) hO hk _).symm.trans
      ((congrArg _ h).trans (map_zero _))
  · have a := evR_eq_val_secOf f hO hQ ((GlobalTheory.Reg.BorelGroupoid.frBor_groupoid E H Dw l Xo c L).1 Q)
    simp only [Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one, one_mul] at a
    exact a.symm.trans (hf L Q ((AllWt.liesOff_iff Z Q).2 hZ))
def vanBd (la : AllWt.Weight Dw) : Submodule c.F (H0 (str₀ X Z) (L₀ X Z la) ⊤) where
  carrier := {s | ∀ y ∈ bd₀ X Z, ∀ i hi, germ i y (memTop y) hi s ∈ IsLocalRing.maximalIdeal _}
  zero_mem' y _ i hi := by rw [map_zero]; exact zero_mem _
  add_mem' hs ht y hy i hi := by rw [map_add]; exact add_mem (hs y hy i hi) (ht y hy i hi)
  smul_mem' a s hs y hy i hi := by rw [germ_smul]; exact Ideal.mul_mem_left _ _ (hs y hy i hi)
variable {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
abbrev Cusp (la : AllWt.Weight Dw) : Submodule c.F (Rul Xo c) := cuspOn U Z (wtOf Dw la 0)
theorem cusp_le_secZ (la : AllWt.Weight Dw) : Cusp Z U la ≤ secZ Xo c (exOf Dw la 0) :=
  (AllWt.cuspOn_le U Z _).trans (AllWt.cuspW_le_secZ _)
def cuspSec (la : AllWt.Weight Dw) : Cusp Z U la →ₗ[c.F] H0 (str₀ X Z) (L₀ X Z la) (U₀ X Z) :=
  sec₀ X Z _ ∘ₗ Submodule.inclusion (cusp_le_secZ Z U la)
theorem cuspSec_injective (la : AllWt.Weight Dw) : Function.Injective (cuspSec X Z U la) :=
  (injective_iff_map_eq_zero _).2 fun f h =>
    Submodule.inclusion_injective (cusp_le_secZ Z U la) ((eq_zero_of_sec₀ X Z f.2.2 h).trans (map_zero _).symm)
def space (la : AllWt.Weight Dw) : Submodule c.F (H0 (str₀ X Z) (L₀ X Z la) ⊤) :=
  (LinearMap.range (cuspSec X Z U la)).comap (restr le_top)
def Extends (la : AllWt.Weight Dw) : Prop :=
  ∀ f : Cusp Z U la, ∃ s ∈ vanBd X Z la, restr le_top s = cuspSec X Z U la f
abbrev baseId (la : AllWt.Weight Dw) : (Y₀ X Z).IdealSheafData := baseIdeal (isLB_L₀ X Z la) (space X Z U la)
abbrev FreeOnOpen (la : AllWt.Weight Dw) : Prop := NoBase (isLB_L₀ X Z la) (space X Z U la) (U₀ X Z)
def ofSpace (la : AllWt.Weight Dw) : space X Z U la →ₗ[c.F] Cusp Z U la :=
  (LinearEquiv.ofInjective _ (cuspSec_injective X Z U la)).symm.toLinearMap ∘ₗ
    (restr le_top ∘ₗ (space X Z U la).subtype).codRestrict _ fun s => s.2
theorem cuspSec_ofSpace (la : AllWt.Weight Dw) (s : space X Z U la) :
    cuspSec X Z U la (ofSpace X Z U la s) = restr le_top s.1 :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (cuspSec_injective X Z U la)).apply_symm_apply ⟨_, s.2⟩)
theorem ofSpace_injective (la : AllWt.Weight Dw) : Function.Injective (ofSpace X Z U la) := fun s s' h =>
  Subtype.ext (restr_injective_of_dense le_top (dense_U₀ X Z) (by rw [← cuspSec_ofSpace, h, cuspSec_ofSpace]))
variable {X Z U} {la : AllWt.Weight Dw}
def Extends.equiv (h : Extends X Z U la) : Cusp Z U la ≃ₗ[c.F] space X Z U la :=
  (LinearEquiv.ofBijective _ ⟨ofSpace_injective X Z U la, fun f => (h f).elim fun s hs =>
    ⟨⟨s, f, hs.2.symm⟩, cuspSec_injective X Z U la ((cuspSec_ofSpace X Z U la _).trans hs.2)⟩⟩).symm
theorem Extends.space_le (h : Extends X Z U la) : space X Z U la ≤ vanBd X Z la := by
  rintro s ⟨f, hf⟩
  obtain ⟨s', hs', e⟩ := h f
  exact restr_injective_of_dense le_top (dense_U₀ X Z) (e.trans hf) ▸ hs'
def Extends.toVanBd (h : Extends X Z U la) : Cusp Z U la →ₗ[c.F] vanBd X Z la :=
  Submodule.inclusion h.space_le ∘ₗ h.equiv.toLinearMap
end Component
end GlobalTheory.CompHS


