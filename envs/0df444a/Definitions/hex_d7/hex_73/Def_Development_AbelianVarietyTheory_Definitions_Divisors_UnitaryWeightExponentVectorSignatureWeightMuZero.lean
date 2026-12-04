-- Prove2me | Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_UnitaryWeightExponentVectorSignatureWeightMuZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:17:54.840762+00:00
-- url     : https://prove2.me/theorems/d7738fcd-4d30-5fec-8ce5-9b80b21cff02
-- title:
--   Unitary Weight Exponent Vector Signature Weight Mu Zero
-- statement:
--   Definitions and structural lemmas for Unitary Weight Exponent Vector Signature Weight Mu Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/UnitaryWeightExponentVectorSignatureWeightMuZero.lean

import Mathlib
import Definitions.hex_97.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfComp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_4a.hex_9f.Thm_Formalism_L2_Pj_gen_unit
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_73.hex_db.Thm_GlobalTheory_FlagMod_Frames_ev_LL_g
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_FlagMod_Frames_ev_T_none
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_FlagMod_Frames_initSpan_vecAt_eq
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_FlagMod_Frames_step_eq
import Theorems.hex_30.hex_66.Thm_GlobalTheory_FlagMod_Frames_uAt_spMap
import Theorems.hex_a4.hex_2b.Thm_GlobalTheory_FlagMod_eq_frX
import Theorems.hex_77.hex_ed.Thm_GlobalTheory_FlagMod_ev_congr
import Theorems.hex_7f.hex_ff.Thm_GlobalTheory_FlagMod_ev_spMap
import Theorems.hex_5d.hex_e2.Thm_GlobalTheory_FlagMod_frBor_of_frVec
import Theorems.hex_6a.hex_63.Thm_GlobalTheory_FlagMod_frPt_eq_of_tie
import Theorems.hex_54.hex_ea.Thm_GlobalTheory_FlagMod_frVec_of_frBor
import Theorems.hex_4d.hex_07.Thm_GlobalTheory_FlagMod_frX_frBor
import Theorems.hex_91.hex_01.Thm_GlobalTheory_FlagMod_frX_frMap
import Theorems.hex_23.hex_73.Thm_GlobalTheory_FlagMod_frX_snd
import Theorems.hex_f5.hex_5d.Thm_GlobalTheory_FlagMod_glue_val
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_FlagMod_initSpan_le_of_tri
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_44.hex_29.Thm_GlobalTheory_FlagMod_le_preimage_inf
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_FlagMod_mem_initSpan
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_FlagMod_thTie_change
import Theorems.hex_42.hex_bc.Thm_GlobalTheory_FlagMod_vec_apply
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_FlagMod_vec_iff_toModel
import Theorems.hex_a7.hex_71.Thm_GlobalTheory_FlagMod_vec_mem_eigLie
import Theorems.hex_ce.hex_39.Thm_GlobalTheory_FlagMod_xF_ext
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_Frames_ChgBC_frChg_baseChange
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_f7.hex_ad.Thm_GlobalTheory_Frames_frBor_iff_frChg
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_14.hex_25.Thm_GlobalTheory_Reg_BorelGroupoid_frBor_groupoid
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_Reg_MChart_nonempty_lift
import Theorems.hex_16.hex_ba.Thm_GlobalTheory_Reg_MChart_tie_baseChange
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_9a.hex_1f.Thm_GlobalTheory_Reg_TieUniq_frPt_eq_of_tie
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_Reg_evLaws_genFr_atlas
import Theorems.hex_65.hex_96.Thm_GlobalTheory_Reg_exists_frPt_tie
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e8.hex_b9.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_comp__4a0bc5d1b73d
import Theorems.hex_f7.hex_9e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_comp__7a01e427db9f
import Theorems.hex_b3.hex_1a.Thm_P2M_GlobalTheory_LiftBaseChange_spMap_comp__61d589053ff2
import Theorems.hex_cd.hex_76.Thm_P2M_GlobalTheory_SecGlue_spMap_comp__8f671bc530ae
import Theorems.hex_0f.hex_ab.Thm_P2M_GlobalTheory_TanMod_spMap_comp__ec2060aa7fa9
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_dd.hex_4d.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_refl
import Theorems.hex_9b.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_frMap_trans
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
noncomputable section
namespace GlobalTheory.FlagMod
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AllWt (secZ Weight exOf Psi)
section PullLB
variable {Z Z' : Scheme.{0}} {S : Type} [CommRing S] (L : LB Z) (f : Z' ⟶ Z)
theorem le_pull_chart {w : Sp S ⟶ Z'} {j : PUnit → L.ι} (hz : ⊤ ≤ (w ≫ f) ⁻¹ᵁ L.U (j PUnit.unit)) :
    ⊤ ≤ w ⁻¹ᵁ (L.pull f).U j := fun p hp => mem_pull.2 (hz hp)
theorem ev_pull_g (j j' : PUnit → L.ι) (w : Sp S ⟶ Z') (hw : ⊤ ≤ w ⁻¹ᵁ ((L.pull f).U j ⊓ (L.pull f).U j'))
    (hh : ⊤ ≤ (w ≫ f) ⁻¹ᵁ (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit))) :
    ev w _ hw ((L.pull f).g j j').val = ev (w ≫ f) _ hh (L.g (j PUnit.unit) (j' PUnit.unit)).val := by
  have hg : (L.pull f).g j j' =
      res (show (L.pull f).U j ⊓ (L.pull f).U j' ≤ f ⁻¹ᵁ (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) from
        fun p hp => ⟨mem_pull.1 hp.1, mem_pull.1 hp.2⟩) (pullU f _ (L.g (j PUnit.unit) (j' PUnit.unit))) := by
    show ∏ _k : PUnit.{1}, _ ^ (1 : ℤ) = _
    rw [Fintype.prod_unique]
    exact zpow_one _
  rw [hg]
  exact ev_appLE w f _ hw hh _
variable {L} in

def secPull (s : L.Sec) : (L.pull f).Sec where
  f j := (f.appLE (L.U (j PUnit.unit)) _ (fun _ hp => mem_pull.1 hp)).hom (s.f (j PUnit.unit))
  compat j j' := ext_ev fun S _ w hw => by
    have hh : ⊤ ≤ (w ≫ f) ⁻¹ᵁ (L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) :=
      fun p hp => ⟨(mem_pull (F := f)).1 (hw hp).1, (mem_pull (F := f)).1 (hw hp).2⟩
    have h := congrArg (ev (w ≫ f) _ hh) (s.compat (j PUnit.unit) (j' PUnit.unit))
    have a := le_preimage_mono inf_le_left hh
    have b := le_preimage_mono inf_le_right hh
    rw [map_mul, ev_res _ _ hh a, ev_res _ _ hh b] at h
    rw [map_mul, ev_res w _ hw (le_pull_chart L f a), ev_res w _ hw (le_pull_chart L f b)]
    exact ((ev_appLE w f _ _ a _).trans h).trans
      (congrArg₂ (· * ·) (ev_pull_g L f j j' w hw hh).symm (ev_appLE w f _ _ b _).symm)
end PullLB
section Tri
variable {R : Type} [CommRing R] {m : ℕ} {N : Type} [AddCommGroup N] [Module R N]
theorem exists_tri_of_le {v v' : Fin m → N} (h : ∀ i, initSpan R v' i ≤ initSpan R v i) :
    ∃ b : Matrix (Fin m) (Fin m) R, b.BlockTriangular id ∧ ∀ i, v' i = ∑ j, b j i • v j := by
  have ex : ∀ i : Fin m, ∃ a : Fin m → R, (∀ j : Fin m, (i : ℕ) + 1 ≤ j → a j = 0) ∧ ∑ j, a j • v j = v' i :=
    fun i => mem_initSpan.1 (h _ (Submodule.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩))
  choose a ha ha' using ex
  exact ⟨fun j i => a i j, fun j i hj => ha i j hj, fun i => (ha' i).symm⟩
theorem exists_tri_of_eq {v v' : Fin m → N} (hv : LinearIndependent R v) (h : ∀ i, initSpan R v' i = initSpan R v i) :
    ∃ b : Matrix (Fin m) (Fin m) R, b.BlockTriangular id ∧ (∀ i, IsUnit (b i i)) ∧ ∀ i, v' i = ∑ j, b j i • v j := by
  obtain ⟨b, hb, e⟩ := exists_tri_of_le fun i => (h i).le
  obtain ⟨b', hb', e'⟩ := exists_tri_of_le fun i => (h i).ge
  refine ⟨b, hb, fun i => IsUnit.of_mul_eq_one (b' i i) ?_, e⟩
  have h1 := e' i
  simp only [e, Finset.smul_sum, smul_smul] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.sum_smul] at h1
  have h2 := (Fintype.linearIndependent_iffₛ.1 hv) (fun j => (1 : Matrix (Fin m) (Fin m) R) j i)
    (fun j => ∑ k, b' k i * b j k) (by rw [← h1]; simp [Matrix.one_apply]) i
  rw [← tri_mul_diag hb hb', Matrix.mul_apply]
  simp only [Matrix.one_apply_eq] at h2
  rw [h2]
  exact Finset.sum_congr rfl fun _ _ => _root_.mul_comm _ _
end Tri
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
theorem frBor_baseChange {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    (φ : S →ₐ[c.F] T) {t : Ix Dw → Sˣ} {y y' : FrPt Xo c S} {z z' : FrPt Xo c T} (h : FrBor t y y')
    (hz : FrMap φ y z) (hz' : FrMap φ y' z') : FrBor (fun i => Units.map (φ : S →* T) (t i)) z z' := by
  obtain ⟨g, hg2, hg1, hg⟩ := (GlobalTheory.Frames.frBor_iff_frChg y y' t).1 h
  have hc := (GlobalTheory.Frames.ChgBC.frChg_baseChange E H Dw l Xo c S T φ y y' z z' g _ hg hz).1 hz'
  exact (GlobalTheory.Frames.frBor_iff_frChg z z' _).2
    ⟨fun τ => (g τ).map φ, fun τ i j hij => by simp [hg2 τ i j hij], fun τ i => by simp [hg1], hc⟩
theorem exists_frMap {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    (φ : S →ₐ[c.F] T) (y : FrPt Xo c S) : ∃ z, FrMap φ y z := (evLaws_genFr_atlas E H Dw l Xo c).1.bc S T φ y
theorem frMap_refl {S : Type} [CommRing S] [Algebra c.F S] (y : FrPt Xo c S) : FrMap (AlgHom.id c.F S) y y :=
  (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c S S (AlgHom.id c.F S) y).2.1
theorem frMap_unique {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T]
    {φ : S →ₐ[c.F] T} {y : FrPt Xo c S} {z z' : FrPt Xo c T} (h : FrMap φ y z) (h' : FrMap φ y z') : z = z' :=
  (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c S T φ y).1 z z' h h'
theorem spMap_algId {S : Type} [CommRing S] [Algebra c.F S] {Z : Scheme.{0}} (z : Sp S ⟶ Z) :
    spMap (AlgHom.id c.F S).toRingHom ≫ z = z := (congrArg (· ≫ z) (Spec.map_id _)).trans (Category.id_comp _)
theorem spMap_algComp {S S' S'' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S'] [CommRing S'']
    [Algebra c.F S''] (ψ : S →ₐ[c.F] S') (χ : S' →ₐ[c.F] S'') {Z : Scheme.{0}} (z : Sp S ⟶ Z) :
    spMap (χ.comp ψ).toRingHom ≫ z = spMap χ.toRingHom ≫ spMap ψ.toRingHom ≫ z := by
  rw [← Category.assoc, spMap_comp']; rfl
namespace Frames
variable {Z : Scheme.{0}} {π : Z ⟶ Y.X} (F : Frames Y π) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S']
  [Algebra c.F S']
def Lies (z : Sp S ⟶ Z) (P : FrPt Xo c S) : Prop :=
  z ≫ π = frX P ≫ Y.j ∧ ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (ψ : S →ₐ[c.F] S') (P' : FrPt Xo c S'),
    FrMap ψ P P' → ∀ (k : F.J) (z' : Sp S' ⟶ Z) (_ : spMap ψ.toRingHom ≫ z = z') (hz : ⊤ ≤ z' ⁻¹ᵁ F.U k)
      (hx : z' ≫ π = frX P' ≫ Y.j) (σ : E →+* ℂ) (i : ℕ),
      initSpan S' (frVec Y P' rfl σ) i = initSpan S' (F.vecAt k z' hz hx σ) i
def TopEigen : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra c.F S] (y : Sp S ⟶ Xo.XF c), y ≫ pullback.snd _ _ = spMap (algebraMap c.F S) →
    ∀ (z : Sp S ⟶ Z) (hx : z ≫ π = y ≫ Y.j) (k : F.J) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (σ : E →+* ℂ),
      initSpan S (F.vecAt k z hz hx σ) (Dw.mult σ) = eigLie c (y ≫ Y.j) σ
def ChartFr (k : F.J) (z : Sp S ⟶ Z) (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) (Q : FrPt Xo c S) : Prop :=
  (F.M k).toMChart.Comparison₂ (ev (z ≫ π) (F.M k).U (F.inM hz rfl)) (F.uAt k z hz) Q
variable {F}
theorem ChartFr.over {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q : FrPt Xo c S} (h : F.ChartFr k z hz Q) :
    frX Q ≫ Y.j = z ≫ π := by
  obtain ⟨Λ, -⟩ := h
  rw [← eq_frX Q Λ.xF_fst Λ.xF_snd, Λ.xF_j, spMap_ev]
theorem ChartFr.frVec_eq {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q : FrPt Xo c S} (h : F.ChartFr k z hz Q)
    {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (hQ : frX Q ≫ Y.j = x) (σ : E →+* ℂ) :
    frVec Y Q hQ σ = F.vecAt k z hz hx σ := by
  subst hx
  obtain ⟨Λ, h1, -⟩ := h
  exact funext fun i => (vec_iff_toModel _ Λ (eq_frX Q Λ.xF_fst Λ.xF_snd) (frX_fst Q) hQ _ (Q.tan σ i)).1 (h1 σ i)
theorem ChartFr.unique {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q Q' : FrPt Xo c S} (h : F.ChartFr k z hz Q)
    (h' : F.ChartFr k z hz Q') : Q = Q' := frPt_eq_of_tie _ h h'
theorem ChartFr.frMap {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q : FrPt Xo c S} (h : F.ChartFr k z hz Q)
    {ψ : S →ₐ[c.F] S'} {Q' : FrPt Xo c S'} (hQ : FrMap ψ Q Q') {z' : Sp S' ⟶ Z} (ez : spMap ψ.toRingHom ≫ z = z')
    (hz' : ⊤ ≤ z' ⁻¹ᵁ F.U k) : F.ChartFr k z' hz' Q' := by
  subst ez
  have := MChart.tie_baseChange E H Dw l Xo c O β Y _ S S' _ ψ _ Q Q' h hQ
  unfold ChartFr
  rw [ev_congr (Category.assoc _ _ _) _ _ (le_preimage_comp _ (F.inM hz rfl)), ev_spMap _ _ _ (F.inM hz rfl),
    funext (F.uAt_spMap k _ z hz hz')]
  exact this
theorem ChartFr.frBor {k k' : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {hz' : ⊤ ≤ z ⁻¹ᵁ F.U k'}
    {Q Q' : FrPt Xo c S} (h : F.ChartFr k z hz Q) (h' : F.ChartFr k' z hz' Q') (hh : ⊤ ≤ z ⁻¹ᵁ (F.U k ⊓ F.U k')) :
    FrBor (F.TAt k k' z hh) Q Q' := by
  refine frBor_of_frVec (F.inM hz rfl) h.over h'.over _ (fun σ => (F.B k k' σ).map (ev z _ hh))
    (fun σ => F.B_map_tri k k' σ _) (fun σ i => rfl) (fun σ i => ?_) (fun e i => ?_)
  · rw [h.frVec_eq rfl, h'.frVec_eq rfl]
    exact F.vecAt_eq_sum k k' z hz hz' hh rfl σ i
  · obtain ⟨x', xo', v', t1', t2', t3', s', t4'⟩ := Q'
    dsimp only at e
    subst e
    obtain ⟨Λ, -, hs⟩ := h
    obtain ⟨Λ', -, hs'⟩ := h'
    have hM := le_preimage_inf (F.inM hz rfl) (F.inM hz' rfl)
    exact (thTie_change _ _ _ _ hM Λ Λ' hs hs' i).trans
      (congrArg (fun a => scal Q.x a i * Q.s.f i) (F.ev_T_none k k' z hh rfl hM).symm)
theorem TopEigen.exists_chartFr (hT : F.TopEigen) {y : Sp S ⟶ Xo.XF c}
    (hy : y ≫ pullback.snd _ _ = spMap (algebraMap c.F S)) {z : Sp S ⟶ Z} (hx : z ≫ π = y ≫ Y.j) (k : F.J)
    (hz : ⊤ ≤ z ⁻¹ᵁ F.U k) : ∃ Q : FrPt Xo c S, F.ChartFr k z hz Q := by
  obtain ⟨Λ⟩ := MChart.nonempty_lift E H Dw l Xo c O β Y (F.M k).toMChart S _ y hy
    (hx.symm.trans (spMap_ev (z ≫ π) (F.M k).hU (F.inM hz rfl)).symm)
  have hE : ∀ σ cv, (F.M k).toMChart.Eig (ev (z ≫ π) (F.M k).U (F.inM hz rfl)) σ cv ↔
      ∃ a : Fin (Dw.mult σ) → S, (F.uAt k z hz σ).mulVec a = cv := fun σ cv => by
    rw [ev_congr hx _ _ (F.inM hz hx), ← vec_mem_eigLie, ← hT S y hy z hx k hz σ, mem_initSpan]
    simp only [sum_vecAt, (vec _ _ _).injective.eq_iff]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, fun j hj => absurd j.2 (not_lt.2 hj), h⟩⟩
  obtain ⟨Q, -, hQ⟩ := exists_frPt_tie GlobalTheory.abelianSchemeLaws_all.2.secTwist E H Dw l Xo c O β Y _ S _ _ Λ
    (F.uAt k z hz) (fun σ i => (hE σ _).2 ⟨Pi.single i 1, by rw [Matrix.mulVec_single_one]; rfl⟩)
    (fun σ cv h => by
      obtain ⟨a, ha⟩ := (hE σ cv).1 h
      obtain ⟨w, hw⟩ := F.uAt_split k z hz σ
      refine ⟨a, ha, fun b hb => ?_⟩
      have := congrArg w.mulVec (hb.trans ha.symm)
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hw, Matrix.one_mulVec, Matrix.one_mulVec] at this)
  exact ⟨Q, hQ⟩
theorem Lies.frMap {z : Sp S ⟶ Z} {P : FrPt Xo c S} (h : F.Lies z P) {ψ : S →ₐ[c.F] S'} {P' : FrPt Xo c S'}
    (hP : FrMap ψ P P') : F.Lies (spMap ψ.toRingHom ≫ z) P' :=
  ⟨by rw [Category.assoc, h.1, ← Category.assoc, frX_frMap hP], fun S'' _ _ χ P'' hP' k z' ez =>
    h.2 S'' (χ.comp ψ) P'' (PullbackSections.frMap_trans ψ χ hP hP') k z' ((spMap_algComp ψ χ z).trans ez)⟩
theorem Lies.frBor {z : Sp S ⟶ Z} {P P₁ : FrPt Xo c S} (h : F.Lies z P) {t : Ix Dw → Sˣ} (hB : FrBor t P P₁) :
    F.Lies z P₁ := by
  refine ⟨by rw [h.1, frX_frBor hB], fun S' _ _ ψ P₁' hP₁ k z' ez hz hx σ i => ?_⟩
  obtain ⟨P', hP⟩ := exists_frMap ψ P
  have hB' := frBor_baseChange ψ hB hP hP₁
  have hB'' := (BorelGroupoid.frBor_groupoid E H Dw l Xo c S').2.2.1 _ _ _ hB'
  have eX : frX P' ≫ Y.j = frX P₁' ≫ Y.j := by rw [frX_frBor hB']
  have key : ∀ (x : Sp S' ⟶ Y.X) (e : frX P' ≫ Y.j = x) (hx' : z' ≫ π = x),
      initSpan S' (frVec Y P' e σ) i = initSpan S' (F.vecAt k z' hz hx' σ) i := by
    rintro _ rfl hx'
    exact h.2 S' ψ P' hP k z' ez hz hx' σ i
  rw [← key _ eX hx]
  obtain ⟨b, hb, -, e⟩ := frVec_of_frBor (F.inM hz hx) eX rfl hB' σ
  obtain ⟨b', hb', -, e'⟩ := frVec_of_frBor (F.inM hz hx) rfl eX hB'' σ
  exact le_antisymm (initSpan_le_of_tri hb e i) (initSpan_le_of_tri hb' e' i)
theorem ChartFr.lies {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q : FrPt Xo c S} (h : F.ChartFr k z hz Q) :
    F.Lies z Q := by
  refine ⟨h.over.symm, fun S' _ _ ψ Q' hQ k' z' ez hz' hx σ i => ?_⟩
  have hk : ⊤ ≤ z' ⁻¹ᵁ F.U k := ez ▸ le_preimage_comp _ hz
  rw [(h.frMap hQ ez hk).frVec_eq hx rfl, F.initSpan_vecAt_eq k k' z' hk hz']
theorem Lies.initSpan_eq {z : Sp S ⟶ Z} {P : FrPt Xo c S} (h : F.Lies z P) {k : F.J} (hz : ⊤ ≤ z ⁻¹ᵁ F.U k)
    {x : Sp S ⟶ Y.X} (hx : z ≫ π = x) (hP : frX P ≫ Y.j = x) (σ : E →+* ℂ) (i : ℕ) :
    initSpan S (frVec Y P hP σ) i = F.step z hx σ i := by
  subst hP
  rw [F.step_eq k z hz]
  exact h.2 S (AlgHom.id c.F S) P (frMap_refl P) k z (spMap_algId z) hz hx σ i
theorem ChartFr.exists_frBor {k : F.J} {z : Sp S ⟶ Z} {hz : ⊤ ≤ z ⁻¹ᵁ F.U k} {Q P : FrPt Xo c S}
    (h : F.ChartFr k z hz Q) (hP : F.Lies z P) : ∃ t, FrBor t Q P := by
  have ex : ∀ σ, ∃ b : Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) S, b.BlockTriangular id ∧ (∀ i, IsUnit (b i i)) ∧
      ∀ i, frVec Y P hP.1.symm σ i = ∑ j, b j i • frVec Y Q h.over σ j := fun σ => by
    rw [h.frVec_eq rfl]
    exact exists_tri_of_eq (F.linearIndependent_vecAt k z hz rfl σ) fun i =>
      (hP.initSpan_eq hz rfl _ σ i).trans (F.step_eq k z hz rfl σ i)
  choose b hb hu hv using ex
  have e : P.x = Q.x := by
    rw [← frX_fst, ← frX_fst, xF_ext (Y := Y) (frX_snd P) (frX_snd Q) (hP.1.symm.trans h.over.symm)]
  obtain ⟨x', xo', v', t1', t2', t3', s', t4'⟩ := P
  dsimp only at e
  subst e
  obtain ⟨u0, hu0⟩ := gen_unit Q.s s' Q.gen t4'
  exact ⟨_, frBor_of_frVec (F.inM hz rfl) h.over hP.1.symm
    (fun ix => match ix with | none => u0 | some p => (hu p.1 p.2).unit) b hb (fun _ _ => rfl) hv fun _ => hu0⟩
def coord (M : GChart Y) (h : ∀ σ, Dw.mult σ ≤ M.n) : Frames Y M.U.ι where
  J := Unit
  U _ := ⊤
  cover := iSup_const
  M _ := M
  le _ := fun p _ => p.2
  u _ σ := (1 : Matrix _ _ _).submatrix id (Fin.castLE (h σ))
  split _ σ := ⟨(1 : Matrix _ _ _).submatrix (Fin.castLE (h σ)) id, by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul,
      Matrix.submatrix_one _ (Fin.castLE_injective _)]⟩
  tri _ _ σ := ⟨1, Matrix.blockTriangular_one, by
    have e : chg M.toMChart M.toMChart = 1 := Module.Basis.toMatrix_self _
    rw [e, Matrix.map_one _ (map_zero _) (map_one _)]
    exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm⟩
example (M : GChart Y) (h : ∀ σ, Dw.mult σ ≤ M.n) (z : Sp S ⟶ M.U.toScheme) (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) :
    (coord M h).vecAt () z le_top rfl σ i =
      lieBasis M.toMChart _ ((coord M h).inM (k := ()) le_top rfl) (Fin.castLE (h σ) i) := by
  have hu : ∀ j : Fin M.n, (coord M h).uAt () z le_top σ j i = if j = Fin.castLE (h σ) i then 1 else 0 := fun j => by
    show ev z ⊤ le_top ((1 : Matrix (Fin M.n) (Fin M.n) _) j (Fin.castLE (h σ) i)) = _
    rw [Matrix.one_apply, apply_ite (ev z ⊤ le_top), map_one, map_zero]
  refine (congrArg (vec M.toMChart _ ((coord M h).inM (k := ()) le_top rfl)) (funext hu)).trans ?_
  exact (vec_apply _ _ _ _).trans (by simp)
end Frames
section Weights
theorem mult_of_mem (τ : Psi H) : Dw.mult τ.1 = Dw.p := by simp [Datum.mult, τ.2]
theorem mult_conj (τ : Psi H) : Dw.mult (conjEmb τ.1) = Dw.q := by simp [Datum.mult, GlobalTheory.AllWt.conj_not_mem τ]
variable (Dw) in

def mu0 : Weight Dw := fun _ i => if (i : ℕ) < Dw.p then 1 else -1
end Weights
def genMap {Z : Scheme.{0}} (π : Z ⟶ Y.X) : pullback (π ≫ Y.s) (spMap β) ⟶ pullback Y.s (spMap β) :=
  pullback.lift (pullback.fst _ _ ≫ π) (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
structure FlagCover (Y : Model Xo c β) where
  YY : Scheme.{0}
  π : YY ⟶ Y.X
  proper : IsProper π
  normal : Geo.Tor.IsNormalScheme YY
  flat : Flat (π ≫ Y.s)
  F : Frames Y π
  dense : Dense (genMap π ⁻¹' Set.range Y.jQ)
  top : F.TopEigen
  rep : ∀ (S : Type) [CommRing S] [Algebra c.F S] (P : FrPt Xo c S), ∃! z : Sp S ⟶ YY, F.Lies z P
structure FlagModel (Y : Model Xo c β) extends FlagCover Y where
  fin : ∀ (K : Type) [Field K] [IsAlgClosed K] (z : Sp K ⟶ YY),
    {z' : Sp K ⟶ YY | ∃ hx : z' ≫ π = z ≫ π, ∀ σ i, F.step z' hx σ i = F.step z rfl σ i}.Finite
namespace FlagCover
variable (X : FlagCover Y) {S S' : Type} [CommRing S] [Algebra c.F S] [CommRing S'] [Algebra c.F S']
abbrev Yo : Scheme.{0} := pullback X.π Y.j
abbrev inc : X.Yo ⟶ X.YY := pullback.fst X.π Y.j
abbrev gr (σ : E →+* ℂ) (i : Fin (Dw.mult σ)) : LB X.YY := X.F.gr σ i
abbrev LL (e : Ix Dw → ℤ) : LB X.YY := X.F.LL e
abbrev de : LB X.YY := X.F.de
abbrev detOm : LB X.YY := X.F.detOm
def Llam (la : Weight Dw) : LB X.YY := X.F.LL (exOf Dw la 0)
def ptY (P : FrPt Xo c S) : Sp S ⟶ X.YY := (X.rep S P).exists.choose
theorem lies_ptY (P : FrPt Xo c S) : X.F.Lies (X.ptY P) P := (X.rep S P).exists.choose_spec
variable {X} in
theorem eq_ptY {P : FrPt Xo c S} {z : Sp S ⟶ X.YY} (h : X.F.Lies z P) : z = X.ptY P :=
  (X.rep S P).unique h (X.lies_ptY P)
def pt (P : FrPt Xo c S) : Sp S ⟶ X.Yo := pullback.lift (X.ptY P) (frX P) (X.lies_ptY P).1
theorem pt_inc (P : FrPt Xo c S) : X.pt P ≫ X.inc = X.ptY P := pullback.lift_fst _ _ _
theorem pt_snd (P : FrPt Xo c S) : X.pt P ≫ pullback.snd _ _ = frX P := pullback.lift_snd _ _ _
theorem ptY_frMap {ψ : S →ₐ[c.F] S'} {P : FrPt Xo c S} {P' : FrPt Xo c S'} (h : FrMap ψ P P') :
    spMap ψ.toRingHom ≫ X.ptY P = X.ptY P' := eq_ptY ((X.lies_ptY P).frMap h)
theorem pt_frMap {ψ : S →ₐ[c.F] S'} {P : FrPt Xo c S} {P' : FrPt Xo c S'} (h : FrMap ψ P P') :
    spMap ψ.toRingHom ≫ X.pt P = X.pt P' :=
  pullback.hom_ext (by rw [Category.assoc, pt_inc, pt_inc, X.ptY_frMap h])
    (by rw [Category.assoc, pt_snd, pt_snd, frX_frMap h])
theorem exists_chartFr (w : Sp S ⟶ X.Yo) (hw : w ≫ pullback.snd _ _ ≫ pullback.snd _ _ = spMap (algebraMap c.F S))
    (k : X.F.J) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k) :
    ∃ Q : FrPt Xo c S, X.F.ChartFr k (w ≫ X.inc) hz Q ∧ X.pt Q = w := by
  have hx : (w ≫ X.inc) ≫ X.π = (w ≫ pullback.snd _ _) ≫ Y.j := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hy : (w ≫ pullback.snd _ _) ≫ pullback.snd _ _ = spMap (algebraMap c.F S) := by rw [Category.assoc, hw]
  obtain ⟨Q, hQ⟩ := X.top.exists_chartFr hy hx k hz
  exact ⟨Q, hQ, pullback.hom_ext (by rw [pt_inc, ← eq_ptY hQ.lies])
    (by rw [pt_snd]; exact xF_ext (Y := Y) (frX_snd Q) hy (hQ.over.trans hx))⟩
abbrev SecO (e : Ix Dw → ℤ) : Type := ((X.F.LL e).pull X.inc).Sec
variable {X} {e : Ix Dw → ℤ}
omit [Algebra c.F S] in
theorem le_pull {w : Sp S ⟶ X.Yo} {k : X.F.J} (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k) :
    ⊤ ≤ w ⁻¹ᵁ ((X.F.LL e).pull X.inc).U (fun _ => k) := fun p hp => mem_pull.2 (hz hp)
def coef (s : X.SecO e) (k : X.F.J) (w : Sp S ⟶ X.Yo) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k) : S :=
  ev w _ (le_pull hz) (s.f fun _ => k)
def resO (s : (X.F.LL e).Sec) : X.SecO e := secPull X.inc s
omit [Algebra c.F S] in
open Classical in
theorem coef_change (s : X.SecO e) (k k' : X.F.J) (w : Sp S ⟶ X.Yo) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k)
    (hz' : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k') (hh : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ (X.F.U k ⊓ X.F.U k')) :
    coef s k w hz = (∏ ix, X.F.TAt k k' (w ≫ X.inc) hh ix ^ (-e ix)).val * coef s k' w hz' := by
  have hw := le_preimage_inf (le_pull (e := e) hz) (le_pull (e := e) hz')
  have h := congrArg (ev w _ hw) (s.compat (fun _ => k) (fun _ => k'))
  rw [map_mul] at h
  refine (ev_res w _ hw _ _).symm.trans (h.trans (congrArg₂ (· * ·) ?_ (ev_res w _ hw _ _)))
  rw [← X.F.ev_LL_g e k k' _ hh]
  exact ev_pull_g (X.F.LL e) X.inc (fun _ => k) (fun _ => k') w hw hh
omit [Algebra c.F S] [Algebra c.F S'] in
theorem coef_spMap (s : X.SecO e) (k : X.F.J) (φ : S →+* S') (w : Sp S ⟶ X.Yo) (hz : ⊤ ≤ (w ≫ X.inc) ⁻¹ᵁ X.F.U k)
    {w' : Sp S' ⟶ X.Yo} (ew : spMap φ ≫ w = w') (hz' : ⊤ ≤ (w' ≫ X.inc) ⁻¹ᵁ X.F.U k) :
    coef s k w' hz' = φ (coef s k w hz) := by
  subst ew
  rw [coef, ev_spMap φ w _ (le_pull hz)]
  rfl
open Classical in

def IsValAt (s : X.SecO e) (P : FrPt Xo c S) (a : S) : Prop :=
  ∀ (k : X.F.J) (hz : ⊤ ≤ (X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k) (Q : FrPt Xo c S) (t : Ix Dw → Sˣ),
    X.F.ChartFr k (X.pt P ≫ X.inc) hz Q → FrBor t Q P → a = (∏ ix, t ix ^ e ix).val * coef s k (X.pt P) hz
def IsVal (s : X.SecO e) (P : FrPt Xo c S) (a : S) : Prop :=
  ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (ψ : S →ₐ[c.F] S') (P' : FrPt Xo c S'), FrMap ψ P P' →
    IsValAt s P' (ψ a)
variable (X) in
theorem exists_chartFr_frBor (P : FrPt Xo c S) (k : X.F.J) (hz : ⊤ ≤ (X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k) :
    ∃ (Q : FrPt Xo c S) (t : Ix Dw → Sˣ), X.F.ChartFr k (X.pt P ≫ X.inc) hz Q ∧ FrBor t Q P := by
  have hl : X.F.Lies (X.pt P ≫ X.inc) P := by rw [pt_inc]; exact X.lies_ptY P
  obtain ⟨Q, hQ⟩ := X.top.exists_chartFr (frX_snd P) hl.1 k hz
  obtain ⟨t, ht⟩ := hQ.exists_frBor hl
  exact ⟨Q, t, hQ, ht⟩
open Classical in

theorem isValAt_of_chart (s : X.SecO e) {P Q : FrPt Xo c S} {k : X.F.J} {hz : ⊤ ≤ (X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k}
    {t : Ix Dw → Sˣ} (hQ : X.F.ChartFr k (X.pt P ≫ X.inc) hz Q) (ht : FrBor t Q P) :
    IsValAt s P ((∏ ix, t ix ^ e ix).val * coef s k (X.pt P) hz) := by
  intro k' hz' Q' t' hQ' ht'
  obtain ⟨-, g1, -, g3⟩ := BorelGroupoid.frBor_groupoid E H Dw l Xo c S
  have hh := le_preimage_inf hz hz'
  rw [g3 _ _ _ _ ht (g1 _ _ _ _ _ (hQ.frBor hQ' hh) ht'), coef_change s k k' _ hz hz' hh, ← _root_.mul_assoc,
    ← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  exact Finset.prod_congr rfl fun ix _ => by
    rw [Pi.mul_apply, mul_zpow, mul_right_comm, ← zpow_add, add_neg_cancel, zpow_zero, _root_.one_mul]
theorem existsUnique_isValAt (s : X.SecO e) (P : FrPt Xo c S) (k : X.F.J) (hz : ⊤ ≤ (X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k) :
    ∃! a, IsValAt s P a := by
  obtain ⟨Q, t, hQ, ht⟩ := X.exists_chartFr_frBor P k hz
  exact ⟨_, isValAt_of_chart s hQ ht, fun a ha => ha k hz Q t hQ ht⟩
theorem IsValAt.frMap {s : X.SecO e} {P : FrPt Xo c S} {a : S} (h : IsValAt s P a) {k : X.F.J}
    (hz : ⊤ ≤ (X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k) {ψ : S →ₐ[c.F] S'} {P' : FrPt Xo c S'} (hP : FrMap ψ P P') :
    IsValAt s P' (ψ a) := by
  classical
  obtain ⟨Q, t, hQ, ht⟩ := X.exists_chartFr_frBor P k hz
  obtain ⟨Q', hQQ⟩ := exists_frMap ψ Q
  have ez : spMap ψ.toRingHom ≫ X.pt P ≫ X.inc = X.pt P' ≫ X.inc := by rw [← Category.assoc, X.pt_frMap hP]
  have hz' : ⊤ ≤ (X.pt P' ≫ X.inc) ⁻¹ᵁ X.F.U k := ez ▸ le_preimage_comp _ hz
  have := isValAt_of_chart s (hQ.frMap hQQ ez hz') (frBor_baseChange ψ ht hQQ hP)
  convert this using 1
  rw [h k hz Q t hQ ht, map_mul, coef_spMap s k ψ.toRingHom _ hz (X.pt_frMap hP) hz']
  congr 1
  show (Units.map (ψ : S →* S') (∏ ix, t ix ^ e ix)).val = _
  simp only [map_prod, map_zpow]
theorem existsUnique_isVal (s : X.SecO e) (P : FrPt Xo c S) : ∃! a, IsVal s P a := by
  have tr : ∀ {S' : Type} [CommRing S'] [Algebra c.F S'] {ψ : S →ₐ[c.F] S'} {P' : FrPt Xo c S'}, FrMap ψ P P' →
      ∀ k, ⊤ ≤ (spMap ψ.toRingHom ≫ X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k ↔ ⊤ ≤ (X.pt P' ≫ X.inc) ⁻¹ᵁ X.F.U k :=
    fun hP k => by rw [← Category.assoc, X.pt_frMap hP]
  have ex : ∀ (S' : Type) [CommRing S'] [Algebra c.F S'] (ψ : S →ₐ[c.F] S') (k : X.F.J),
      ⊤ ≤ (spMap ψ.toRingHom ≫ X.pt P ≫ X.inc) ⁻¹ᵁ X.F.U k → ∃ b : S', ∀ P', FrMap ψ P P' → IsValAt s P' b := by
    intro S' _ _ ψ k h
    obtain ⟨P', hP⟩ := exists_frMap ψ P
    obtain ⟨b, hb, -⟩ := existsUnique_isValAt s P' k ((tr hP k).1 h)
    exact ⟨b, fun P'' hP'' => frMap_unique hP hP'' ▸ hb⟩
  choose val hval using ex
  obtain ⟨a, ha, hu⟩ := glue_val (X.pt P ≫ X.inc) X.F.cover val (fun S' S'' _ _ _ _ ψ χ k k' h h' => by
    obtain ⟨P', hP⟩ := exists_frMap ψ P
    obtain ⟨P'', hP'⟩ := exists_frMap χ P'
    have hP'' := PullbackSections.frMap_trans ψ χ hP hP'
    exact (existsUnique_isValAt s P'' k' ((tr hP'' k').1 h')).unique (hval _ _ k' h' P'' hP'')
      ((hval _ _ k h P' hP).frMap ((tr hP k).1 h) hP'))
  refine ⟨a, fun S' _ _ ψ P' hP k hz => ?_, fun b hb => hu b fun S' _ _ ψ k h => ?_⟩
  · rw [ha S' ψ k ((tr hP k).2 hz)]
    exact hval _ _ k _ P' hP k hz
  · obtain ⟨P', hP⟩ := exists_frMap ψ P
    exact (existsUnique_isValAt s P' k ((tr hP k).1 h)).unique (hb S' ψ P' hP) (hval _ _ k h P' hP)
def val (s : X.SecO e) (P : FrPt Xo c S) : S := (existsUnique_isVal s P).exists.choose
def toRule (s : X.SecO e) : Rul Xo c := fun _ P => val s P
variable (X)
example (k k' : X.F.J) : (X.LL 0).g k k' = 1 := Finset.prod_eq_one fun _ _ => zpow_zero _
end FlagCover
end GlobalTheory.FlagMod


