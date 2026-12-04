-- Prove2me | Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:51:19.82748+00:00
-- url     : https://prove2.me/theorems/287bf713-034f-5312-83cb-9ccb227c2d73
-- title:
--   Eq Of Specializes Of Finite
-- statement:
--   Definitions and structural lemmas for Eq Of Specializes Of Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqOfSpecializesOfFinite.lean

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_b3.hex_5d.Thm_GlobalTheory_Published_ArCalc_arMix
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
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
namespace GlobalTheory.Mean4O
structure ArMod (D : ℕ) where

  k : Type
  [ring : CommRing k]

  X : Scheme.{0}
  [int : IsIntegral X]

  p : X ⟶ Sp k
  av : IsArithVar p D
attribute [instance] ArMod.ring ArMod.int
def ArMod.proj (N : ℕ) : ArMod N :=
  @ArMod.mk N ℤ _ (PSpace ℤ N) (GlobalTheory.ProjSpace.isArithVar_int N).isIntegral (PSpace.str ℤ N)
    (GlobalTheory.ProjSpace.isArithVar_int N)
abbrev GeomPt {k : Type} [CommRing k] {X : Scheme.{0}} (p : X ⟶ Sp k) (ι : k →+* AlgebraicClosure ℚ) : Type :=
  GlobalTheory.Points.PtsOver p (spMap ι)
abbrev GeomPt.base {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
    (z : GeomPt p ι) : X :=
  z.1 (IsLocalRing.closedPoint (AlgebraicClosure ℚ))
abbrev GeomPt.push {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k}
    {ι : k →+* AlgebraicClosure ℚ} (π : X' ⟶ X) (hπ : π ≫ p = q) (z : GeomPt q ι) : GeomPt p ι :=
  GlobalTheory.Points.PtsOver.map π hπ _ z
section Points
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
def GeomPt.emb (z : GeomPt p ι) : X.residueField z.base →+* AlgebraicClosure ℚ :=
  (Scheme.descResidueField (Scheme.stalkClosedPointTo z.1)).hom
theorem GeomPt.charZero (z : GeomPt p ι) : CharZero (X.residueField z.base) := z.emb.charZero
theorem isProper_int {N : ℕ} (hX : IsArithVar p N) : IsProper (p ≫ spMap (Int.castRingHom k)) := by
  obtain ⟨N, j, _, hj⟩ := hX.isProjOver
  have := isProper_str k N
  have : IsProper p := hj ▸ inferInstance
  have : IsFinite (spMap (Int.castRingHom k)) :=
    (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hX.finite)
  infer_instance
end Points
section Dim
variable {X Y : Scheme.{0}}
end Dim
section Alg
variable {k : Type} [CommRing k] {X X' : Scheme.{0}} {p : X ⟶ Sp k} {q : X' ⟶ Sp k} {ι : k →+* AlgebraicClosure ℚ}
  {N : ℕ}
theorem asIdeal_eq_bot [IsDomain k] [Module.Finite ℤ k] (p : X ⟶ Sp k) (x : X) [CharZero (X.residueField x)] :
    (p x).asIdeal = ⊥ := by
  let P : PrimeSpectrum k := p x
  let e := (Scheme.Spec.residueFieldIso (.of k) (p x)).commRingCatIsoToRingEquiv.symm
  have : CharZero P.asIdeal.ResidueField := ((p.residueFieldMap x).hom.comp e.toRingHom).charZero
  refine Ideal.eq_bot_of_comap_eq_bot (R := ℤ) (I := P.asIdeal) (eq_bot_iff.2 fun n hn => ?_)
  have h := (Ideal.algebraMap_residueField_eq_zero (I := P.asIdeal)).2 hn
  rw [eq_intCast (algebraMap ℤ k), map_intCast] at h
  exact Int.cast_eq_zero.1 h
theorem exists_geomPt_mem (hX : IsArithVar p N) (ι : k →+* AlgebraicClosure ℚ) (x : X)
    [CharZero (X.residueField x)] {S : Set X} (hS : IsLocallyClosed S) (hx : x ∈ S) :
    ∃ z : GeomPt p ι, z.base ∈ S := by
  have := hX.isDomain
  have := hX.finite
  have := isProper_int hX
  have : LocallyOfFiniteType p := locallyOfFiniteType_of_comp p (spMap (Int.castRingHom k))
  let o : Sp (AlgebraicClosure ℚ) := IsLocalRing.closedPoint _
  have : CharZero ((Sp (AlgebraicClosure ℚ)).residueField o) := (RingHom.charZero_iff (RingHom.injective
    (Scheme.Spec.residueFieldIso (.of (AlgebraicClosure ℚ)) o).inv.hom)).1
      ((RingHom.charZero_iff (algebraMap (AlgebraicClosure ℚ) _).injective).1 inferInstance)
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback x o
    (PrimeSpectrum.ext ((asIdeal_eq_bot p x).trans (asIdeal_eq_bot (spMap ι) o).symm))
  let s := Limits.pullback.snd p (spMap ι)
  have : JacobsonSpace ↥(Limits.pullback p (spMap ι)) := LocallyOfFiniteType.jacobsonSpace s
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints (X := ↥(Limits.pullback p (spMap ι)))
    (Z := Limits.pullback.fst p (spMap ι) ⁻¹' S) ⟨w, Set.mem_preimage.2 (hw ▸ hx)⟩
    (hS.preimage (Limits.pullback.fst p (spMap ι)).continuous)
  let u := (pointEquivClosedPoint s).symm ⟨y, hc⟩
  have hu : u.1 o = y := congrArg Subtype.val ((pointEquivClosedPoint s).apply_symm_apply ⟨y, hc⟩)
  refine ⟨⟨u.1 ≫ Limits.pullback.fst p (spMap ι), ?_⟩, ?_⟩
  · rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, u.2, Category.id_comp]
  · change Limits.pullback.fst p (spMap ι) (u.1 o) ∈ S
    rwa [hu]
theorem dense_range_base [IsIntegral X] (hX : IsArithVar p N) (ι : k →+* AlgebraicClosure ℚ) :
    Dense (Set.range (GeomPt.base : GeomPt p ι → X)) := by
  have := hX.charZero
  have : CharZero X.functionField := ((X.germToFunctionField ⊤).hom.charZero_iff
    (X.germToFunctionField_injective ⊤)).1 this
  have : CharZero (X.residueField (genericPoint X)) :=
    (RingHom.charZero_iff (R := X.functionField) (X.residue (genericPoint X)).hom.injective).1 this
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨z, hz⟩ := exists_geomPt_mem hX ι (genericPoint X) hU.isLocallyClosed
    (((genericPoint_spec X).mem_open_set_iff hU).2 (by simpa using hne))
  exact ⟨_, hz, z, rfl⟩
end Alg
variable {D : D7} {Y : ShimX D.what₂.Tau}
def IsCompModel (A : SlopeTestRemainingChoices Y) (c : Y.Comp) (m : ArMod (dimY Y)) (b : Y.Pt → m.X) : Prop :=
  (∃ ι : m.k →+* AlgebraicClosure ℚ, IrreducibleSpace ↥(Limits.pullback m.p (spMap ι))) ∧
    b '' (Y.compPt ⁻¹' {c}) = {x | IsAlgPt x} ∧
    ∀ Z, A.dense c Z ↔ Z ⊆ Y.compPt ⁻¹' {c} ∧ Dense (b '' Z)
def IsBundleModel (A : SlopeTestRemainingChoices Y) (c : Y.Comp) (m : ArMod (dimY Y)) (b : Y.Pt → m.X) (L : Y.ALB) (sp nf : Prop) : Prop :=
  ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (q : X' ⟶ Sp m.k) (π : X' ⟶ m.X) (_ : π ≫ m.p = q) (H : HermLB q)
    (n d : ℕ), IsArithVar q (dimY Y) ∧ Surjective π ∧ π.residueDegree (genericPoint X') = d ∧ 0 < d ∧ 0 < n ∧
    H.IsSelfInter ((Module.finrank ℤ m.k : ℝ) * d * (n : ℝ) ^ (dimY Y + 1) * Y.arSelfC L c) ∧
    gdeg H (dimY Y) = (Module.finrank ℤ m.k : ℝ) * d * (n : ℝ) ^ dimY Y * Y.geoC L c ∧
    (sp ↔ H.SemiPos (dimY Y)) ∧ (nf ↔ NefFib H) ∧
    ∀ y, Y.compPt y = c → ∀ x : X', IsAlgPt x → π x = b y → IsPtHt H x (n * A.ht L y)
def TieArOn (A : SlopeTestRemainingChoices Y) (S : Set Y.ALB) : Prop :=
  ∃ sp nf : Y.ALB → Y.Comp → Prop, (∀ L ∈ S, (Y.semipos L ↔ ∀ c, sp L c) ∧ (Y.nefFib L ↔ ∀ c, nf L c)) ∧
    ∀ c : Y.Comp, ∃ (m : ArMod (dimY Y)) (b : Y.Pt → m.X),
      IsCompModel A c m b ∧ ∀ L ∈ S, IsBundleModel A c m b L (sp L c) (nf L c)
def approx (A : SlopeTestRemainingChoices Y) (s₀ : ℝ) : Set Y.ALB :=
  {L | ∃ (B : ℝ) (u : Wt Y) (s : ℚ), 2 ≤ B ∧ IsRat Y u ∧ 0 < s ∧ (s : ℝ) ≤ s₀ ∧ Dominant Y (A.sh u s) ∧ L = Y.Mbar B u s}
def TieAr (A : SlopeTestRemainingChoices Y) : Prop :=
  ∃ s₀ : ℝ, 0 < s₀ ∧ TieArOn A ({L | Y.semipos L ∧ Y.nefFib L} ∪ approx A s₀)
theorem TieArOn.mono {A : SlopeTestRemainingChoices Y} {S T : Set Y.ALB} (h : TieArOn A T) (hS : S ⊆ T) : TieArOn A S :=
  have ⟨sp, nf, h₀, h⟩ := h
  ⟨sp, nf, fun L hL => h₀ L (hS hL), fun c =>
    have ⟨m, b, h₁, h₂⟩ := h c
    ⟨m, b, h₁, fun L hL => h₂ L (hS hL)⟩⟩
def IsRelModel (A : SlopeTestRemainingChoices Y) (c : Y.Comp) (L : Y.ALB) (m : ArMod (dimY Y)) (H : HermLB m.p) : Prop :=
  ∃ (n : ℕ) (ν : ℝ) (r : m.X → Y.Pt → Prop), 0 < n ∧ 0 < ν ∧
    H.IsSelfInter (ν * (n : ℝ) ^ (dimY Y + 1) * Y.arSelfC L c) ∧
    gdeg H (dimY Y) = ν * (n : ℝ) ^ dimY Y * Y.geoC L c ∧
    (∀ x, IsAlgPt x → ∃ y, r x y) ∧ (∀ y, Y.compPt y = c → ∃ x, r x y) ∧
    (∀ x y, r x y → IsAlgPt x ∧ Y.compPt y = c ∧ IsPtHt H x (n * A.ht L y)) ∧
    ∀ Z, A.dense c Z → Dense {x : m.X | ∃ y ∈ Z, r x y}
def thick (Y : ShimX D.what₂.Tau) (F : Type) : ShimX D.what₂.Tau :=
  { Y with
    Pt := Y.Pt × F
    phiDR := fun p y => Y.phiDR p y.1
    phiMod := fun p y => Y.phiMod p y.1
    phiFr := fun p y => Y.phiFr p y.1
    compPt := fun y => Y.compPt y.1
    normDetT := fun p τ y => Y.normDetT p τ y.1
    normDetH := fun p τ y => Y.normDetH p τ y.1 }
def thickeningHeights (A : SlopeTestRemainingChoices Y) (F : Type) : SlopeTestRemainingChoices (thick Y F) where
  dir := A.dir
  w := A.w
  Ps := A.Ps
  ht L y := A.ht L y.1
  dense c Z := Z ⊆ (thick Y F).compPt ⁻¹' {c} ∧ A.dense c (Prod.fst '' Z)
namespace ProjEx
def htFn {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} (L : HermLB p) : X → ℝ :=
  Classical.epsilon fun h => L.IsArithHeight h
abbrev dm (D : D7) : ℕ := Formalism.DegreeFormula.dimFl D.what₂.Tau 2
abbrev emb : ℤ →+* AlgebraicClosure ℚ := Int.castRingHom _
def bun (N : ℕ) (a : ℕ × ℝ) : HermLB (PSpace.str ℤ N) :=
  ((GlobalTheory.ProjSpace.hermitianTwistingSheaf ℤ N).pow a.1).shift (fun _ => a.2) fun _ => rfl
def shim (D : D7) : ShimX D.what₂.Tau where
  N := 2
  j := 1
  j_pos := le_rfl
  j_lt := one_lt_two
  lev := ∅
  lev_prime := by simp
  Comp := Bool
  vol := 1
  chern := 0
  chern_homog _ _ _ _ := rfl
  arDeg _ _ := 0
  arDeg_homog _ _ _ _ _ _ := rfl
  arMix _ _ _ := 0
  arMix_HT _ _ _ _ := rfl
  arMix_DR _ _ _ _ := rfl
  CurveHT _ := Unit
  degHT _ _ _ := 0
  CurveDR _ := Unit
  degDR _ _ _ := 0
  FibComp _ := Unit
  fibInBd _ _ := False
  Pt := Bool × GeomPt (PSpace.str ℤ (dm D)) emb
  phiDR _ _ _ := 0
  phiMod _ _ _ := 0
  phiFr _ _ _ := 0
  XC := Bool
  rfn _ := Real.exp 1
  rfn_ge _ := le_rfl
  hLo _ := 1
  hUp _ := 1
  hLo_le _ := ⟨one_pos, le_rfl⟩
  connN _ := 0
  curvN _ := 0
  compOf c := c
  normDetInf _ _ := 1
  compPt := Prod.fst
  normDetT _ _ _ := 1
  normDetH _ _ _ := 1
  htDetT _ _ _ := 0
  ALB := Bool → ℕ × ℝ
  arSelf L := ∑ c, htFn (bun (dm D) (L c)) (genericPoint (ArMod.proj (dm D)).X)
  arSelfC L c := htFn (bun (dm D) (L c)) (genericPoint (ArMod.proj (dm D)).X)
  arSelf_sum _ := rfl
  geo L := ∑ c, gdeg (bun (dm D) (L c)) (dm D)
  geoC L c := gdeg (bun (dm D) (L c)) (dm D)
  geo_sum _ := rfl
  arVol L := ∑ c, (arVol (bun (dm D) (L c)) (dm D)).toReal
  semipos L := ∀ c, (bun (dm D) (L c)).SemiPos (dm D)
  nefFib L := ∀ c, NefFib (bun (dm D) (L c))
  arNef L := ∀ c, (bun (dm D) (L c)).IsNef (dm D)
  Mbar _ _ _ _ := (1, 0)
def aux (D : D7) : SlopeTestRemainingChoices (shim D) where
  dir _ _ := 0
  w _ := 1
  Ps _ _ := 0
  ht L y := htFn (bun (dm D) (L y.1)) y.2.base / Nat.card ((PSpace ℤ (dm D)).residueField y.2.base →+* ℂ)
  dense c Z := Z ⊆ Prod.fst ⁻¹' {c} ∧ Dense (GeomPt.base '' (Prod.mk c ⁻¹' Z))
example (D : D7) : (bun (dm D) (1, 0)).B = lbPow (GlobalTheory.ProjSpace.O1 ℤ (dm D)) 1 := rfl
example (N : ℕ) : Module.finrank ℤ (ArMod.proj N).k = 1 ∧
    (𝟙 (ArMod.proj N).X : _ ⟶ _).residueDegree (genericPoint (ArMod.proj N).X) = 1 :=
  ⟨Module.finrank_self ℤ, Scheme.Hom.residueDegree_id _⟩
example (D : D7) : (aux D).dense true (Prod.fst ⁻¹' {true}) ∧ ¬ (aux D).dense false (Prod.fst ⁻¹' {true}) := by
  have hd := dense_range_base (ArMod.proj (dm D)).av emb
  refine ⟨⟨le_rfl, hd.mono ?_⟩, fun h => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, rfl, rfl⟩
  · obtain ⟨_, z, -⟩ := hd.nonempty
    exact Bool.noConfusion (h.1 (show (true, z) ∈ Prod.fst ⁻¹' {true} from rfl))
end ProjEx
end GlobalTheory.Mean4O


