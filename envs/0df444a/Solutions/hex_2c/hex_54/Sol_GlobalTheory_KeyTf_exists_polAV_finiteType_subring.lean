-- Prove2me | solution 1 for GlobalTheory.KeyTf.exists_polAV_finiteType_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:39.122723+00:00
-- url     : https://prove2.me/submissions/10bab59d-2f93-4019-941f-196091bb5554

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_c6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRefinementOfIsLimit
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_c4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsProjectiveAbelianModel
import Definitions.hex_69.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RelAmpleSubring
import Definitions.hex_de.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFinsetKTrivOfSubring
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPolAVFiniteTypeSubring
import Theorems.hex_50.hex_bb.Thm_GlobalTheory_KeyTf_lbIso_pull_pull_of_comp
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_d2.hex_50.Thm_GlobalTheory_AmpleSubring_relAmple_subring
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_19.hex_d2.Thm_GlobalTheory_KeyTf_exists_finiteType_subring_adjoin
import Theorems.hex_bc.hex_6a.Thm_GlobalTheory_KeyTf_exists_projective_abelian_model
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_9d.hex_04.Thm_GlobalTheory_LBLimit_lb_descends_to_fg_subring
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_bf.hex_67.Thm_GlobalTheory_PolBaseChange_rigidified_pull
import Theorems.hex_df.hex_26.Thm_GlobalTheory_PolBaseChange_sym_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_1f.hex_ef.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback_spMap
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_c9.hex_8e.Thm_GlobalTheory_exists_finset_kTriv_of_subring
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_84.hex_37.Thm_GlobalTheory_pol_pull
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_rigidified_sym_descend_to_subring
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7b.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_sym_pull
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val


section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
namespace GlobalTheory.KeyTf
private theorem spMap_subtype_comp_inclusion' {S : Type} [CommRing S] {R R' : Subring S} (h : R ≤ R') :
    spMap R'.subtype ≫ spMap (Subring.inclusion h) = spMap R.subtype := by
  simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl
private theorem exists_lift_to_pullback_grpPullback {S : Type} [CommRing S] {R R' : Subring S} (h : R ≤ R') (A : Over (Sp S))
    [GrpObj A] (A₀ : Over (Sp R)) [GrpObj A₀] (φ : A.left ⟶ A₀.left) (H : IsGrpPullback A A₀ (spMap R.subtype) φ) :
    ∃ φ₁ : A.left ⟶ ((Over.pullback (spMap (Subring.inclusion h))).obj A₀).left,
      φ₁ ≫ pullback.fst A₀.hom (spMap (Subring.inclusion h)) = φ ∧
      IsGrpPullback A ((Over.pullback (spMap (Subring.inclusion h))).obj A₀) (spMap R'.subtype) φ₁ := by
  have w : φ ≫ A₀.hom = (A.hom ≫ spMap R'.subtype) ≫ spMap (Subring.inclusion h) := by
    rw [Category.assoc, spMap_subtype_comp_inclusion' h]
    exact H.1.w
  refine ⟨pullback.lift φ (A.hom ≫ spMap R'.subtype) w, pullback.lift_fst _ _ _, ?_⟩
  refine IsGrpPullback.cancel (isGrpPullback_pullback A₀ (spMap (Subring.inclusion h))) ?_ ?_
  · exact H.congr (spMap_subtype_comp_inclusion' h).symm (pullback.lift_fst _ _ _).symm
  · exact pullback.lift_snd _ _ _
private theorem exists_intermediate_abelian_model_factorization {S : Type} [CommRing S] {g : ℕ} {R R' : Subring S} (h : R ≤ R') (A : Over (Sp S))
    [GrpObj A] (A₀ : Over (Sp R)) [GrpObj A₀] (φ : A.left ⟶ A₀.left) (H : IsGrpPullback A A₀ (spMap R.subtype) φ)
    (hab : IsAbelianScheme A₀) (hpr : IsProjOver A₀.hom) (hsm : SmoothOfRelativeDimension g A₀.hom) :
    ∃ (A₁ : Over (Sp R')) (_ : GrpObj A₁) (φ₁ : A.left ⟶ A₁.left) (π : A₁.left ⟶ A₀.left), φ₁ ≫ π = φ ∧
      IsGrpPullback A₁ A₀ (spMap (Subring.inclusion h)) π ∧ IsGrpPullback A A₁ (spMap R'.subtype) φ₁ ∧
      IsAbelianScheme A₁ ∧ IsProjOver A₁.hom ∧ SmoothOfRelativeDimension g A₁.hom := by
  obtain ⟨φ₁, e, H₁⟩ := exists_lift_to_pullback_grpPullback h A A₀ φ H
  have hp := isGrpPullback_pullback A₀ (spMap (Subring.inclusion h))
  refine ⟨_, inferInstance, φ₁, _, e, hp, H₁, ?_, ?_, ?_⟩
  · exact Out.TLinPf.isAb_pullback _ A₀ hab
  · exact ProjSpace.isProjOver_of_isPullback_spMap (Subring.inclusion h) hp.1 hpr
  · exact (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hp.1 hsm
end GlobalTheory.KeyTf
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.KeyTf
namespace GlobalTheory.KeyTf
theorem _root_.solution :
    ∀ (S : Type) [CommRing S] [IsDomain S] [IsLocalRing S] (P : Out.PolAV (Sp S)), ∃ (R : Subring S) (P₀ : Out.PolAV (Sp R)) (φ : P.A.left ⟶ P₀.A.left), Algebra.FiniteType ℤ R ∧ P₀.g = P.g ∧ IsGrpPullback P.A P₀.A (spMap R.subtype) φ ∧ LBIso P.L (P₀.L.pull φ) := by
  classical
  intro S _ _ _ P
  obtain ⟨R₀, A₀, _, φ₀, hR₀, hab₀, hsm₀, hpr₀, H₀⟩ := exists_projective_abelian_model S P
  have := hab₀.proper
  obtain ⟨F₁, hF₁⟩ := LBLimit.lb_descends_to_fg_subring S R₀ P.A.left A₀.left P.A.hom A₀.hom φ₀ P.L H₀.1 P.isLB
  obtain ⟨R₁, hle₁, hsub₁, hR₁⟩ := exists_finiteType_subring_adjoin S R₀ F₁ hR₀
  obtain ⟨A₁, _, φ₁, π₁, e₁, Hπ₁, H₁, hab₁, hpr₁, hsm₁⟩ := exists_intermediate_abelian_model_factorization hle₁ P.A A₀ φ₀ H₀ hab₀ hpr₀ hsm₀
  obtain ⟨L₁, hL₁, hiso₁⟩ := hF₁ R₁ hle₁ hsub₁ A₁.left A₁.hom π₁ φ₁ Hπ₁.1 e₁ H₁.1.w
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing ℤ R₁
  obtain ⟨F₂, hF₂⟩ := AmpleSubring.relAmple_subring S R₁ P A₁ φ₁ L₁ hab₁ hpr₁ hL₁ H₁ hiso₁
  obtain ⟨F₃, hF₃⟩ := rigidified_sym_descend_to_subring S R₁ P A₁ φ₁ L₁ hab₁ hL₁ H₁ hiso₁
  obtain ⟨R₂, hle₂, hsub₂, hR₂⟩ := exists_finiteType_subring_adjoin S R₁ (F₂ ∪ F₃) hR₁
  rw [Finset.coe_union, Set.union_subset_iff] at hsub₂
  obtain ⟨A₂, _, φ₂, π₂, e₂, Hπ₂, H₂, hab₂, hpr₂, hsm₂⟩ := exists_intermediate_abelian_model_factorization hle₂ P.A A₁ φ₁ H₁ hab₁ hpr₁ hsm₁
  have ha₂ := hF₂ R₂ hle₂ hsub₂.1 A₂ π₂ Hπ₂
  have hrs₂ := hF₃ R₂ hle₂ hsub₂.2 A₂ π₂ Hπ₂
  have hL₂ := pull_isLB hL₁ π₂
  have hiso₂ := lbIso_pull_pull_of_comp P.isLB hL₁ e₂ hiso₁
  have : IsNoetherianRing R₂ := Algebra.FiniteType.isNoetherianRing ℤ R₂
  obtain ⟨F₄, hF₄⟩ := exists_finset_kTriv_of_subring S R₂ P A₂ φ₂ (L₁.pull π₂) hab₂ hL₂ ha₂ H₂ hiso₂
  obtain ⟨R₃, hle₃, hsub₃, hR₃⟩ := exists_finiteType_subring_adjoin S R₂ F₄ hR₂
  obtain ⟨A₃, _, φ₃, π₃, e₃, Hπ₃, H₃, hab₃, hpr₃, hsm₃⟩ := exists_intermediate_abelian_model_factorization hle₃ P.A A₂ φ₂ H₂ hab₂ hpr₂ hsm₂
  have hk₃ := hF₄ R₃ hle₃ hsub₃ A₃ π₃ Hπ₃
  have hL₃ := pull_isLB hL₂ π₃
  have hpol := pol_pull _ _ A₂ A₃ _ π₃ _ _ hL₂ hL₃ hab₂ Hπ₃ (PolBaseChange.lbIso_refl hL₃)
  have hiso₃ := lbIso_pull_pull_of_comp P.isLB hL₂ e₃ hiso₂
  refine ⟨R₃,
    { A := A₃
      isAb := hab₃
      g := P.g
      smoothDim := hsm₃
      L := (L₁.pull π₂).pull π₃
      isLB := hL₃
      rigid := PolBaseChange.rigidified_pull Hπ₃ hrs₂.1
      sym := PolBaseChange.sym_pull Hπ₃ hrs₂.2
      ample := hpol.2.1 ha₂
      ktriv := hk₃ }, φ₃, hR₃, rfl, H₃, hiso₃⟩
end GlobalTheory.KeyTf
