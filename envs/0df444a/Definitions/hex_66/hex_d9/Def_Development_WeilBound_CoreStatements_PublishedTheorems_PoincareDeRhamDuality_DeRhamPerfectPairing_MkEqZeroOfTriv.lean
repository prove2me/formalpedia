-- Prove2me | Definitions.hex_66.hex_d9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MkEqZeroOfTriv
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MkEqZeroOfTriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:32:37.558752+00:00
-- url     : https://prove2.me/theorems/66d9c9e2-7c4d-52ce-89e1-08d91a6ae1e1
-- title:
--   Mk Eq Zero Of Triv
-- statement:
--   Definitions and structural lemmas for Mk Eq Zero Of Triv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/PoincareDeRhamDuality/DeRhamPerfectPairing/MkEqZeroOfTriv.lean

import Mathlib
import Definitions.hex_f1.hex_05.Def_Development_WeilBound_CoreStatements_PublishedTheorems_PoincareDeRhamDuality_DeRhamPerfectPairing_MkEqZeroOfCover
import Theorems.hex_ff.hex_b8.Thm_CrystallinePoints_Pd_Rel_cls_eq
import Theorems.hex_cb.hex_81.Thm_CrystallinePoints_Pd_Rel_twist
import Theorems.hex_55.hex_42.Thm_CrystallinePoints_Pd_cv_of_mk_eq
import Theorems.hex_64.hex_f7.Thm_CrystallinePoints_Pd_exists_rel
import Theorems.hex_dc.hex_d5.Thm_CrystallinePoints_Pd_gam_map
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_a4.hex_78.Thm_GlobalTheory_ArcLieCompare_spMap_comp
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_3a.hex_53.Thm_GlobalTheory_CechDR_Hyp1_mk_surjective
import Theorems.hex_80.hex_54.Thm_GlobalTheory_CechDR_Hyp2_mk_surjective
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_ConjPermutes_spMap_comp
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_11.hex_13.Thm_GlobalTheory_FrameGen_exists_rel
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_d1.hex_10.Thm_GlobalTheory_Points_valR_zero
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_34.hex_a9.Thm_GlobalTheory_SS_WtRat_exists_rel
import Theorems.hex_65.hex_d8.Thm_GlobalTheory_SecGlue_exists_rel
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_SecTwist_exists_rel
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_93.hex_62.Thm_GlobalTheory_UnifParts_cls_eq
import Theorems.hex_63.hex_97.Thm_GlobalTheory_UnivBasisMove_exists_rel
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_93.hex_2d.Thm_GlobalTheory_WtBundle_exists_bundle
import Theorems.hex_54.hex_13.Thm_GlobalTheory_ZH_CrdCalc_valR_mul
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_ZH_SecCoord_exists_bundle
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_d6.hex_75.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_spMap_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechKS GlobalTheory.CechPic GlobalTheory.Points
namespace CrystallinePoints.Pd
variable {R R' : Type} [CommRing R] [CommRing R'] {X X' Y Y' : Scheme.{0}} {s : X ⟶ Sp R}
def oneAdd {B : Type} [CommRing B] (e a : B) (h : e * e = 0) : Bˣ :=
  ⟨1 + e * a, 1 - e * a, by linear_combination -(a * a) * h, by linear_combination -(a * a) * h⟩
theorem val_sq {B : Type} [CommRing B] (y : Sp B ⟶ Y) {η : Γ(Y, ⊤)} (hη : η * η = 0) :
    valR y ⊤ η * valR y ⊤ η = 0 := by
  rw [← valR_mul _ _ (le_preimage_top y), hη, valR_zero _ _ (le_preimage_top y)]
theorem map_val_sq {B B' : Type} [CommRing B] [CommRing B'] (ρ : B →+* B') (y : Sp B ⟶ Y) {η : Γ(Y, ⊤)}
    (hη : η * η = 0) : ρ (valR y ⊤ η) * ρ (valR y ⊤ η) = 0 := by
  rw [← map_mul, val_sq y hη, map_zero]
def kap (z : Z1 (FP s)) (π : Y ⟶ X) (η : Γ(Y, ⊤)) : Kap Y :=
  fun _ _ _ _ ρ y ↦ 1 + ρ (valR y ⊤ η) * cv z ρ (y ≫ π)
theorem aff_cover (π : Y ⟶ X) : ⨆ U : X.affineOpens, π ⁻¹ᵁ U.1 = ⊤ := by
  rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
theorem exists_bundle (z : Z1 (FP s)) (π : Y ⟶ X) {η : Γ(Y, ⊤)} (hη : η * η = 0) :
    ∃ g : ∀ U V : X.affineOpens, Γ(Y, π ⁻¹ᵁ U.1 ⊓ π ⁻¹ᵁ V.1)ˣ,
      LB.IsLB ⟨X.affineOpens, fun U ↦ π ⁻¹ᵁ U.1, g⟩ ∧ Rel ⟨X.affineOpens, fun U ↦ π ⁻¹ᵁ U.1, g⟩ (kap z π η) := by
  refine exists_rel (fun U : X.affineOpens ↦ π ⁻¹ᵁ U.1) (aff_cover π) (kap z π η)
    (fun U B _ y ↦ oneAdd (valR y ⊤ η) (gam z U B (y ≫ π)) (val_sq y hη)) fun U B B' _ _ ρ y hy ↦ ?_
  have hy' : Inn (y ≫ π) U.1 := hy
  change 1 + valR (spMap ρ ≫ y) ⊤ η * gam z U B' ((spMap ρ ≫ y) ≫ π) =
    ρ (1 + valR y ⊤ η * gam z U B (y ≫ π)) * (1 + ρ (valR y ⊤ η) * cv z ρ (y ≫ π))
  rw [Category.assoc, gam_map z U ρ hy', valR_spMap_comp _ _ _ (le_preimage_top y), map_add, map_mul, map_one]
  linear_combination -(ρ (gam z U B (y ≫ π)) * cv z ρ (y ≫ π)) * map_val_sq ρ y hη
theorem rel_of_mk_eq {z z' : Z1 (FP s)} (h : H1.mk _ z = H1.mk _ z') (π : Y ⟶ X) {η : Γ(Y, ⊤)} (hη : η * η = 0)
    {N : LB Y} (hN : Rel N (kap z' π η)) : Rel N (kap z π η) := by
  obtain ⟨g, hg⟩ := cv_of_mk_eq h
  refine hN.twist (fun B _ y ↦ oneAdd (valR y ⊤ η) (g B (y ≫ π)) (val_sq y hη)) fun B B' _ _ ρ y ↦ ?_
  change (1 + ρ (valR y ⊤ η) * cv z ρ (y ≫ π)) * ρ (1 + valR y ⊤ η * g B (y ≫ π)) =
    (1 + ρ (valR y ⊤ η) * cv z' ρ (y ≫ π)) * (1 + valR (spMap ρ ≫ y) ⊤ η * g B' ((spMap ρ ≫ y) ≫ π))
  rw [Category.assoc, hg, valR_spMap_comp _ _ _ (le_preimage_top y), map_add, map_mul, map_one]
  linear_combination ((cv z' ρ (y ≫ π) + (g B' (spMap ρ ≫ y ≫ π) - ρ (g B (y ≫ π)))) * ρ (g B (y ≫ π)) -
    cv z' ρ (y ≫ π) * g B' (spMap ρ ≫ y ≫ π)) * map_val_sq ρ y hη
theorem exists_class (s : X ⟶ Sp R) (c : H1OnPoints s) (π : Y ⟶ X) (η : Γ(Y, ⊤)) (hη : η * η = 0) :
    ∃ p : Pic Y, ∀ (z : Z1 (FP s)) (N : LB Y) (hN : N.IsLB), H1.mk _ z = c → Rel N (kap z π η) → p = cls N hN := by
  obtain ⟨z₀, rfl⟩ := H1.mk_surjective _ c
  obtain ⟨g, h₀, r₀⟩ := exists_bundle z₀ π hη
  exact ⟨cls _ h₀, fun z N hN e r ↦ Rel.cls_eq h₀ hN (rel_of_mk_eq e π hη r₀) r⟩
def Ecl : ETy := fun s c _ π η hη ↦ (exists_class s c π η hη).choose
section Inj
variable {π : Y ⟶ X} {t : Y ⟶ Sp (DualNumber R)} (hp : IsPullback π t s (spMap (algebraMap R (DualNumber R))))
def yeps {B : Type} [CommRing B] (x : Sp B ⟶ X) : Sp (DualNumber B) ⟶ Y :=
  hp.lift (spMap (algebraMap B (DualNumber B)) ≫ x) (spMap (dualMap (pre (x ≫ s)))) (by
    rw [← GlobalTheory.Cris.spMap_comp, dualMap_comp_algebraMap, GlobalTheory.Cris.spMap_comp (pre (x ≫ s)) (algebraMap B (DualNumber B)),
      spMap_pre, Category.assoc])
end Inj
end CrystallinePoints.Pd


