-- Prove2me | Definitions.hex_9c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEndPullEndPull
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEndPullEndPull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:01:50.476376+00:00
-- url     : https://prove2.me/theorems/9c24bed1-05ba-5f3d-a8e7-be7580d1b9c7
-- title:
--   Is End Pull End Pull
-- statement:
--   Definitions and structural lemmas for Is End Pull End Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsEndPullEndPull.lean

import Mathlib
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_ad.hex_b3.Thm_GlobalTheory_CommPairing_translT_fst
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_FamIntAt_exists_inv
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b3.hex_6e.Thm_GlobalTheory_GroupRingConst_powChar_apply
import Theorems.hex_ac.hex_cc.Thm_GlobalTheory_GroupRingConst_pt_single
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_KerPow_translPt_one
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_e0.hex_dd.Thm_GlobalTheory_MulSplit_translPt_eq
import Theorems.hex_93.hex_28.Thm_GlobalTheory_MulSplit_translPt_one
import Theorems.hex_e4.hex_d5.Thm_GlobalTheory_MulSplit_translT_one
import Theorems.hex_04.hex_89.Thm_GlobalTheory_MulSplit_translT_translT
import Theorems.hex_c3.hex_8f.Thm_GlobalTheory_NoBasePoint_translPt_eq
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_70.hex_85.Thm_GlobalTheory_SecRingIso_sv_add
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_SecTwist_translPt_one
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_SectionRingIso_exists_mul
import Theorems.hex_15.hex_93.Thm_GlobalTheory_SemiRigid_exists_const
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_65.hex_96.Thm_GlobalTheory_SymLiftConst_exists_gen_neg
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_ac.hex_88.Thm_GlobalTheory_SymLiftOdd_isGen_of_gm
import Theorems.hex_55.hex_30.Thm_GlobalTheory_ThetaAct_exists_inv
import Theorems.hex_01.hex_26.Thm_GlobalTheory_ThetaAct_exists_mul
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_ThetaAct_sv_add
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ThetaAct_translPt_one
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ThetaAct_translT_one
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_ThetaAct_translT_snd
import Theorems.hex_80.hex_69.Thm_GlobalTheory_ThetaAct_translT_translT
import Theorems.hex_16.hex_91.Thm_GlobalTheory_ThetaScalar_exists_scalar
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_ThetaScalar_translT_one
import Theorems.hex_40.hex_10.Thm_GlobalTheory_TorusNil_pt_one
import Theorems.hex_57.hex_4a.Thm_GlobalTheory_TransPullCompare_exists_pull_gen
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_VVRank_exists_isTwistPull
import Theorems.hex_17.hex_e7.Thm_GlobalTheory_VVRank_sv_of_isTwistPull
import Theorems.hex_84.hex_61.Thm_GlobalTheory_WeilMul_exists_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const
import Theorems.hex_cd.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_H1_val_constGen
import Theorems.hex_bc.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_gen_ext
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.GroupRingConst.powChar_apply
attribute [local simp] GlobalTheory.GroupRingConst.pt_single
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CommPairing (tval translT_fst)
open GlobalTheory.ThetaAct (sv sv_ext sv_add sv_smul translT_translT translT_one translT_snd translPt_one)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ThetaLaw
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
section Twist
variable {L : LB A.left} (hL : L.IsLB) {T : Over S} {ψ : T ⊗ A ⟶ T ⊗ A} {m : T ⊗ A ⟶ A} (hm : ψ ≫ snd T A = m)
  (hψ : ψ ≫ fst T A = fst T A) {a b : ℤ}
  (α : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])) (hα : α.IsGen)
def twistFun (v : SecM A L b T) : SecM A L a T :=
  SecM.ofSec A (VVRank.exists_isTwistPull A (hm := hm) hL hα (SecM.toSec A v)).choose
theorem sv_twistFun (v : SecM A L b T) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J} (hJ : Good L z J) :
    sv (twistFun hL hm α hα v) r z J = (val α r z J).val * sv v (r ≫ ψ.left) z J :=
  VVRank.sv_of_isTwistPull A (VVRank.exists_isTwistPull A (hm := hm) hL hα (SecM.toSec A v)).choose_spec r z hJ
def twist : SecM A L b T →ₗ[Γ(T.left, ⊤)] SecM A L a T where
  toFun := twistFun hL hm α hα
  map_add' v w := sv_ext hL fun y J hJ => by
    rw [sv_add _ _ _ _ hJ, sv_twistFun _ _ _ _ _ _ _ hJ, sv_twistFun _ _ _ _ _ _ _ hJ, sv_twistFun _ _ _ _ _ _ _ hJ,
      sv_add _ _ _ _ hJ, mul_add]
  map_smul' c v := sv_ext hL fun y J hJ => by
    have e : ψ.left ≫ (fst T A).left = (fst T A).left := by rw [← Over.comp_left, hψ]
    rw [RingHom.id_apply, sv_smul _ (twistFun hL hm α hα v) _ _ hJ, sv_twistFun _ _ _ _ _ _ _ hJ,
      sv_twistFun _ _ _ _ _ _ _ hJ, sv_smul _ v _ _ hJ, Category.assoc, e, mul_left_comm]
theorem sv_twist (v : SecM A L b T) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J} (hJ : Good L z J) :
    sv (twist hL hm hψ α hα v) r z J = (val α r z J).val * sv v (r ≫ ψ.left) z J :=
  sv_twistFun hL hm α hα v r z hJ
end Twist
section Group
variable {k : ℤ} {T : Over S}
theorem gen_ext {X Y : Scheme.{0}} {M : LB X} (hM : M.IsLB) {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
    {u u' : LB.Gen (LB.LinComb M φ ε)} (hu : u.IsGen) (hu' : u'.IsGen)
    (h : ∀ y J, Good M y J → val u (𝟙 _) y J = val u' (𝟙 _) y J) : u = u' := by
  have e := sec_ext_val hM (s := genSec u hu) (s' := genSec u' hu') fun y J hJ => by
    rw [sval_genSec _ _ _ _ hJ, sval_genSec _ _ _ _ hJ, h y J hJ]
  cases u; cases u'
  exact congrArg _ (funext fun j => Units.ext (e j))
theorem ext {L : LB A.left} (hL : L.IsLB) {θ θ' : ThetaGrp A L k T} (h : θ.pt = θ'.pt)
    (hv : ∀ y J, Good L y J → tval θ (𝟙 _) y J = tval θ' (𝟙 _) y J) : θ = θ' := by
  obtain ⟨a, u, hu⟩ := θ
  obtain ⟨a', u', hu'⟩ := θ'
  obtain rfl : a = a' := h
  obtain rfl : u = u' := gen_ext hL hu hu' hv
  rfl
theorem exists_scalar {L : LB A.left} (hL : L.IsLB) (k : ℤ) (c : Γ(T.left, ⊤)ˣ) :
    ∃ θ : ThetaGrp A L k T, θ.pt = 1 ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J),
      Good L z J → tval θ r z J = gm (r ≫ (fst T A).left) z ⊤ c := by
  obtain ⟨t, ht, hv⟩ := exists_gen hL (φ' := ![(snd T A).left, (translPt A (1 : T ⟶ A)).left]) (ε' := ![k, -k])
    (fun U _ f => by
      refine (Fintype.prod_empty _).trans ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, translPt_one, mul_inv_cancel])
    (constGen A L c) (isGen_of_gm _ fun y j j' h h' => by
      obtain rfl : j = j' := Subsingleton.elim _ _
      rw [trF, Fintype.prod_empty, _root_.one_mul])
  exact ⟨⟨1, t, ht⟩, rfl, fun Z r z J hJ => (hv Z r z J hJ).trans (H1.val_constGen L c r z J)⟩
variable {L : RigLB A}
instance : One (ThetaGrp A L.L k T) := ⟨(exists_scalar L.isLB k 1).choose⟩
instance : Mul (ThetaGrp A L.L k T) := ⟨fun θ θ' => (ThetaAct.exists_mul L.isLB θ θ').choose⟩
instance : Inv (ThetaGrp A L.L k T) := ⟨fun θ => (ThetaAct.exists_inv L.isLB θ).choose⟩
theorem pt_one : (1 : ThetaGrp A L.L k T).pt = 1 := (exists_scalar L.isLB k 1).choose_spec.1
theorem pt_mul' (θ θ' : ThetaGrp A L.L k T) : (θ * θ').pt = θ'.pt * θ.pt :=
  (ThetaAct.exists_mul L.isLB θ θ').choose_spec.1
theorem pt_inv (θ : ThetaGrp A L.L k T) : θ⁻¹.pt = θ.pt⁻¹ := (ThetaAct.exists_inv L.isLB θ).choose_spec.1
section Val
variable {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J : (Z ⟶ A.left) → L.L.ι} (hJ : Good L.L z J)
include hJ
theorem tval_one : tval (1 : ThetaGrp A L.L k T) r z J = 1 :=
  ((exists_scalar L.isLB k 1).choose_spec.2 Z r z J hJ).trans (map_one _)
theorem tval_mul (θ θ' : ThetaGrp A L.L k T) :
    tval (θ * θ') r z J = tval θ r z J * tval θ' (r ≫ (translT A θ.pt).left) z J :=
  (ThetaAct.exists_mul L.isLB θ θ').choose_spec.2 Z r z J hJ
theorem tval_inv (θ : ThetaGrp A L.L k T) : tval θ⁻¹ r z J = (tval θ (r ≫ (translT A θ.pt⁻¹).left) z J)⁻¹ :=
  (ThetaAct.exists_inv L.isLB θ).choose_spec.2 Z r z J hJ
end Val
instance group : Group (ThetaGrp A L.L k T) :=
  Group.ofLeftAxioms
    (fun a b c => ext L.isLB (by simp only [pt_mul', _root_.mul_assoc]) fun y J hJ => by
      simp only [tval_mul _ _ hJ, pt_mul', Category.assoc, translT_translT, _root_.mul_assoc])
    (fun a => ext L.isLB (by rw [pt_mul', pt_one, _root_.mul_one]) fun y J hJ => by
      rw [tval_mul _ _ hJ, tval_one _ _ hJ, pt_one, translT_one, Category.comp_id, _root_.one_mul])
    (fun a => ext L.isLB (by rw [pt_mul', pt_inv, pt_one, mul_inv_cancel]) fun y J hJ => by
      rw [tval_mul _ _ hJ, tval_inv _ _ hJ, tval_one _ _ hJ, pt_inv, inv_mul_cancel])
variable (L k T)
def scalar : Γ(T.left, ⊤)ˣ →* ThetaGrp A L.L k T :=
  MonoidHom.mk' (fun c => (exists_scalar L.isLB k c).choose) fun c d => by
    have p := fun c => (exists_scalar (T := T) L.isLB k c).choose_spec
    refine ext L.isLB (by rw [pt_mul', (p _).1, (p _).1, (p _).1, _root_.mul_one]) fun y J hJ => ?_
    rw [tval_mul _ _ hJ, (p _).2 _ _ _ _ hJ, (p _).2 _ _ _ _ hJ, (p _).2 _ _ _ _ hJ, Category.assoc, translT_fst, map_mul]
def op {L : RigLB A} {k : ℤ} {T : Over S} (θ : ThetaGrp A L.L k T) : Module.End Γ(T.left, ⊤) (SecM A L.L k T) :=
  twist L.isLB (ψ := translT A θ.pt) (lift_snd _ _) (lift_fst _ _) θ.φ θ.isGen
theorem sv_op {L : RigLB A} {k : ℤ} {T : Over S} (θ : ThetaGrp A L.L k T) (v : SecM A L.L k T) {Z : Scheme.{0}}
    (r : Z ⟶ (T ⊗ A).left) (z : Z) {J} (hJ : Good L.L z J) :
    sv (op θ v) r z J = (tval θ r z J).val * sv v (r ≫ (translT A θ.pt).left) z J :=
  sv_twist L.isLB _ _ θ.φ θ.isGen v r z hJ
def action : ThetaGrp A L.L k T →* Module.End Γ(T.left, ⊤) (SecM A L.L k T) where
  toFun := op
  map_one' := LinearMap.ext fun v => sv_ext L.isLB fun y J hJ => by
    rw [sv_op _ _ _ _ hJ, tval_one _ _ hJ, pt_one, translT_one, Category.comp_id, Units.val_one, _root_.one_mul]; rfl
  map_mul' a b := LinearMap.ext fun v => sv_ext L.isLB fun y J hJ => by
    rw [Module.End.mul_apply, sv_op _ _ _ _ hJ, sv_op _ _ _ _ hJ, sv_op _ _ _ _ hJ, tval_mul _ _ hJ, pt_mul', Category.assoc,
      translT_translT, Units.val_mul, _root_.mul_assoc]
variable {L k T}
variable [IsCommMonObj A]
theorem pt_mul (θ θ' : ThetaGrp A L.L k T) : (θ * θ').pt = θ.pt * θ'.pt := (pt_mul' θ θ').trans (mul_comm _ _)
variable (L k T) in

def ptHom : ThetaGrp A L.L k T →* (T ⟶ A) := MonoidHom.mk' ThetaGrp.pt pt_mul
def nval (ν : LB.Gen (negLB A L.L k T)) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) (J : (Z ⟶ A.left) → L.L.ι) :
    (Z.presheaf.stalk z)ˣ :=
  val (L := L.L) (φ := ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left]) (ε := ![k, -k]) ν r z J
omit [IsCommMonObj A] in

theorem negT_snd : (negT A T).left ≫ (snd T A).left = (snd T A ≫ (GrpObj.inv : A ⟶ A)).left := by
  rw [← Over.comp_left, negT, lift_snd]
omit [IsCommMonObj A] in

theorem negT_negT : (negT A T).left ≫ (negT A T).left = 𝟙 _ := by
  have e : snd T A ≫ (GrpObj.inv : A ⟶ A) = (snd T A)⁻¹ := rfl
  rw [← Over.comp_left, negT, comp_lift, lift_fst, e, GrpObj.comp_inv, lift_snd, inv_inv, lift_fst_snd]; rfl
theorem translT_negT (x : T ⟶ A) : (translT A x).left ≫ (negT A T).left = (negT A T).left ≫ (translT A x⁻¹).left := by
  have e : snd T A ≫ (GrpObj.inv : A ⟶ A) = (snd T A)⁻¹ := rfl
  rw [← Over.comp_left, ← Over.comp_left, negT, e, lift_transl, comp_lift, translT, lift_fst, GrpObj.comp_inv, lift_snd,
    translPt_eq, mul_inv, GrpObj.comp_inv]
theorem exists_conj (ν : LB.Gen (negLB A L.L k T)) (hν : ν.IsGen) (θ : ThetaGrp A L.L k T) :
    ∃ θ' : ThetaGrp A L.L k T, θ'.pt = θ.pt⁻¹ ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ (T ⊗ A).left) (z : Z) (J), Good L.L z J →
      tval θ' r z J = nval ν r z J * (tval θ (r ≫ (negT A T).left) z J * (nval ν (r ≫ (translT A θ.pt⁻¹).left) z J)⁻¹) := by
  have e₁ : (negT A T).left ≫ (translPt A θ.pt).left =
      (translT A θ.pt⁻¹).left ≫ (snd T A ≫ (GrpObj.inv : A ⟶ A)).left := by
    rw [← negT_snd, ← Category.assoc, translT_negT, inv_inv, Category.assoc, translT_snd]
  obtain ⟨t, ht, hv⟩ := exists_gen L.isLB (φ' := ![(snd T A).left, (translPt A θ.pt⁻¹).left]) (ε' := ![k, -k])
    (fun U _ f => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, negT_snd, translT_snd, e₁]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module)
    (LB.mulGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] _ _ ν (LB.mulGen L.L _ _ _ _
      (LB.pullGen L.L ![(snd T A).left, (translPt A θ.pt).left] ![k, -k] θ.φ (negT A T).left)
      (LB.invGen L.L _ _ (LB.pullGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] ν
        (translT A θ.pt⁻¹).left))))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ hν (DVR.mulGen_isGen _ _ _ _ _ _ _ (DVR.pullGen_isGen _ _ _ _ θ.isGen _)
      (DVR.invGen_isGen _ _ _ _ (DVR.pullGen_isGen _ _ _ _ hν _))))
  exact ⟨⟨_, t, ht⟩, rfl, fun Z r z J hJ => (hv Z r z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl
    ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) (val_pull hJ _ _ _)
      ((val_inv _ _).trans (congrArg (·⁻¹) (val_pull hJ _ _ _)))))))⟩
def conj (ν : LB.Gen (negLB A L.L k T)) (hν : ν.IsGen) : ThetaGrp A L.L k T →* ThetaGrp A L.L k T :=
  MonoidHom.mk' (fun θ => (exists_conj ν hν θ).choose) fun a b => by
    have p := fun θ => (exists_conj ν hν θ).choose_spec
    refine ext L.isLB ((p _).1.trans (Eq.trans ?_ (pt_mul _ _).symm)) fun y J hJ => ?_
    · rw [(p _).1, (p _).1, pt_mul, mul_inv]
    rw [tval_mul _ _ hJ, (p _).2 _ _ _ _ hJ, (p _).2 _ _ _ _ hJ, (p _).2 _ _ _ _ hJ, (p _).1, tval_mul _ _ hJ, pt_mul]
    simp only [Category.assoc, translT_negT, translT_translT, inv_inv, mul_inv_rev]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
section Conj
variable (ν : LB.Gen (negLB A L.L k T)) (hν : ν.IsGen)
theorem pt_conj (θ : ThetaGrp A L.L k T) : (conj ν hν θ).pt = θ.pt⁻¹ := (exists_conj ν hν θ).choose_spec.1
theorem tval_conj (θ : ThetaGrp A L.L k T) {Z : Scheme.{0}} (r : Z ⟶ (T ⊗ A).left) (z : Z) {J} (hJ : Good L.L z J) :
    tval (conj ν hν θ) r z J =
      nval ν r z J * (tval θ (r ≫ (negT A T).left) z J * (nval ν (r ≫ (translT A θ.pt⁻¹).left) z J)⁻¹) :=
  (exists_conj ν hν θ).choose_spec.2 Z r z J hJ
def negOp : Module.End Γ(T.left, ⊤) (SecM A L.L k T) :=
  twist L.isLB (ψ := negT A T) (lift_snd _ _) (lift_fst _ _) ν hν
variable (hp : Function.Surjective (fst T A).left.appTop.hom)
include hp
theorem conj_conj (θ : ThetaGrp A L.L k T) : conj ν hν (conj ν hν θ) = θ :=
  ext L.isLB (by rw [pt_conj, pt_conj, inv_inv]) fun y J hJ => by
    have e₁ : (negT A T).left ≫ (snd T A ≫ (GrpObj.inv : A ⟶ A)).left = (snd T A).left := by
      rw [← negT_snd, ← Category.assoc, negT_negT, Category.id_comp]
    obtain ⟨a, ha⟩ := H1.exists_const L.L L.isLB (fst T A).left hp
      (LB.mulGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] _ _ ν
        (LB.pullGen L.L ![(snd T A).left, (snd T A ≫ (GrpObj.inv : A ⟶ A)).left] ![k, -k] ν (negT A T).left))
      (DVR.mulGen_isGen _ _ _ _ _ _ _ hν (DVR.pullGen_isGen _ _ _ _ hν _)) (fun U _ f => by
        simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
          Matrix.cons_val_one, negT_snd, e₁]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_zpow, ofMul_one]
        module)
    have v : ∀ r : (T ⊗ A).left ⟶ (T ⊗ A).left,
        (nval ν r y J * nval ν (r ≫ (negT A T).left) y J).val = gs (r ≫ (fst T A).left) y ⊤ a := fun r =>
      (congrArg Units.val ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _)))).symm.trans (ha _ r y J hJ)
    have e : nval ν (𝟙 _) y J * nval ν (𝟙 _ ≫ (negT A T).left) y J = nval ν (𝟙 _ ≫ (translT A θ.pt).left) y J *
        nval ν ((𝟙 _ ≫ (translT A θ.pt).left) ≫ (negT A T).left) y J :=
      Units.ext (by rw [v, v, Category.assoc, translT_fst])
    rw [tval_conj _ _ _ _ _ hJ, tval_conj _ _ _ _ _ hJ, pt_conj, inv_inv]
    simp only [Category.assoc, negT_negT, translT_negT, Category.comp_id] at e ⊢
    apply Additive.ofMul.injective
    replace e := congrArg Additive.ofMul e
    simp only [ofMul_mul, ofMul_inv] at e ⊢
    linear_combination (norm := abel) e
end Conj
def delta (hs : L.IsSymmetric) (hp : Function.Surjective (fst T A).left.appTop.hom) :
    ThetaGrp A L.L k T ≃* ThetaGrp A L.L k T :=
  have h := (SymLiftConst.exists_gen_neg L hs k T).choose_spec
  { conj _ h with
    invFun := conj _ h
    left_inv := conj_conj _ h hp
    right_inv := conj_conj _ h hp }
section Delta
variable (hs : L.IsSymmetric) (hp : Function.Surjective (fst T A).left.appTop.hom)
end Delta
end Group
section EndPull
variable [IsCommMonObj A] {L : RigLB A} {φ : A ⟶ A} {a b : ℤ}
  (α₀ : LB.Gen (LB.LinComb L.L (K := Fin 2) ![𝟙 A.left, φ.left] ![a, -b])) (h₀ : α₀.IsGen) (T : Over S)
def endPull : SecM A L.L b T →ₗ[Γ(T.left, ⊤)] SecM A L.L a T :=
  twist L.isLB (ψ := PullbackSections.endT A T φ) (lift_snd _ _) (lift_fst _ _) _
    (TransPullCompare.exists_pull_gen L.isLB α₀ h₀ T).choose_spec.1
variable {T}
end EndPull
end GlobalTheory.ThetaLaw


