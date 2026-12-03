-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.appLE_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:01:45.401191+00:00
-- url     : https://prove2.me/submissions/cce44393-4ca8-4ea1-a7cc-05666540330d

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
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
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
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
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open HomogeneousLocalization
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {T : Scheme.{0}} [IsAffine T] (f : A →+* Γ(T, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) {r a : A} (hr : r ∈ 𝒜 1)
    (ha : a ∈ 𝒜 1) :
    (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) (T.basicOpen (f r))
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos hr).ge (ratio 𝒜 hr ha) *
      algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) (f r) =
        algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) (f a) := by
  have hW : IsAffineOpen (T.basicOpen (f r)) := (isAffineOpen_top T).basicOpen _
  let lam : Localization.Away (f r) →+* Γ(T, T.basicOpen (f r)) :=
    IsLocalization.Away.lift (f r) (g := algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)))
      (IsLocalization.Away.algebraMap_isUnit _)
  have hlam : ∀ x, lam (algebraMap _ _ x) = algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) x :=
    fun x ↦ IsLocalization.Away.lift_eq _ _ x
  have e1 : (T.isoOfEq (T.toSpecΓ_preimage_basicOpen (f r))).inv ≫ T.toSpecΓ ∣_ _ ≫
      (basicOpenIsoSpecAway (f r)).hom =
        (T.basicOpen (f r)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom lam) := by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom (algebraMap Γ(T, ⊤) (Localization.Away (f r)))))]
    rw [Category.assoc, Category.assoc, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
    refine (congrArg (_ ≫ ·) (morphismRestrict_ι T.toSpecΓ _)).trans ?_
    refine (Scheme.isoOfEq_inv_ι_assoc T _ _).trans ?_
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show lam.comp (algebraMap _ _) = _ from RingHom.ext hlam]
    exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top _).symm
  let ψ : Localization.Away r →+* Localization.Away (f r) :=
    IsLocalization.map (M := .powers r) (T := .powers (f r)) _ f (by
      rw [← Submonoid.map_le_iff_le_comap, Submonoid.map_powers])
  have e2 : (Proj.fromOfGlobalSections 𝒜 f hf).resLE _ _
      (Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ one_pos hr).ge ≫
        (Proj.basicOpenIsoSpec 𝒜 r hr one_pos).hom =
      ((T.isoOfEq (T.toSpecΓ_preimage_basicOpen (f r))).inv ≫ T.toSpecΓ ∣_ _ ≫
      (basicOpenIsoSpecAway (f r)).hom) ≫
        Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap (Away 𝒜 r) (Localization.Away r)))) := by
    rw [Proj.fromOfGlobalSections_resLE 𝒜 f hf one_pos hr, Proj.toBasicOpenOfGlobalSections]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [e1, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec,
    ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, Category.assoc, ← hW.isoSpec_hom, cancel_epi,
    ← Spec.map_comp, ← Spec.map_comp] at e2
  have e3 := congrArg (fun t ↦ t.hom (Away.isLocalizationElem hr ha)) (Spec.map_injective e2)
  refine (congrArg (· * _) e3).trans ?_
  rw [← hlam, ← hlam]
  change lam (ψ (Away.isLocalizationElem hr ha).val) * _ = _
  rw [← map_mul]
  congr 1
  have e4 : ∀ x, ψ (algebraMap _ _ x) = algebraMap _ _ (f x) := fun x ↦ IsLocalization.map_eq _ x
  rw [← e4, ← e4, ← map_mul]
  congr 1
  rw [Away.val_mk, Localization.mk_eq_mk', mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_eq_iff_eq_mul]
  simp [mul_comm]
end GlobalTheory.BasicOpenLocalExtension
