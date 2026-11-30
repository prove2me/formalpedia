-- Prove2me | solution 1 for GlobalTheory.ZM.SegreCoord.glue_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:35:45.632852+00:00
-- url     : https://prove2.me/submissions/60fd4afa-bf2a-44ee-b652-a36b51ce158c

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_4a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SegreCoordinates
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_ZM_SegreCoord_spc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_41.hex_2a.Thm_GlobalTheory_ZM_SegreCoord_hom_ext_affine
import Theorems.hex_81.hex_42.Thm_GlobalTheory_T_isSectionCoordinateVector_of_locally_on_ring
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SegreCoord
open GlobalTheory.ZM.RepBC GlobalTheory.AbLaw.Segre
variable {X : Scheme.{0}} {M : LB X} {σ : Type} {th : σ → M.Sec}
namespace GlobalTheory.ZM.SegreCoord
theorem _root_.solution (hM : M.IsLB) {R : Type} [CommRing R] (s : X ⟶ Sp R) {T : Type} [CommRing T] (β : R →+* T)
    (w : σ → T) (hw : Ideal.span (Set.range w) = ⊤)
    (h : ∀ (T' : Type) [CommRing T'] (φ : T →+* T') (k : σ), IsUnit (φ (w k)) →
      ∃! x : Sp T' ⟶ X, x ≫ s = spMap (φ.comp β) ∧ SecCoord M th x (fun i => φ (w i))) :
    ∃! x : Sp T ⟶ X, x ≫ s = spMap β ∧ SecCoord M th x w := by
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of T) w hw).openCover
  have hu : ∀ k, IsUnit (algebraMap T (Localization.Away (w k)) (w k)) := fun k =>
    IsLocalization.Away.algebraMap_isUnit (w k)
  choose x hx hx' using fun k => h (Localization.Away (w k)) (algebraMap _ _) k (hu k)
  have hc : ∀ k l : 𝒰.I₀, pullback.fst (𝒰.f k) (𝒰.f l) ≫ x k = pullback.snd (𝒰.f k) (𝒰.f l) ≫ x l := by
    intro k l
    refine hom_ext_affine _ _ _ _ fun T' _ y φ₁ φ₂ e₁ e₂ => ?_
    have e : φ₁.comp (algebraMap T _) = φ₂.comp (algebraMap T _) := by
      have : spMap (φ₁.comp (algebraMap T _)) = spMap (φ₂.comp (algebraMap T _)) := by
        rw [← spc _ φ₁, ← spc _ φ₂, ← e₁, ← e₂]
        exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (pullback.condition (f := 𝒰.f k) (g := 𝒰.f l))).trans
          (Category.assoc _ _ _).symm)
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
    refine (h T' (φ₁.comp (algebraMap T _)) k ((hu k).map φ₁)).unique ⟨?_, bc hM (hx k).2 φ₁⟩ ⟨?_, ?_⟩
    · rw [Category.assoc, (hx k).1, spc, RingHom.comp_assoc]
    · rw [Category.assoc, (hx l).1, spc, e, RingHom.comp_assoc]
    · rw [e]; exact bc hM (hx l).2 φ₂
  obtain ⟨g, hg⟩ : ∃ g : Sp T ⟶ X, ∀ k, spMap (algebraMap T (Localization.Away (w k))) ≫ g = x k :=
    ⟨𝒰.glueMorphisms x hc, fun k => 𝒰.ι_glueMorphisms x hc k⟩
  refine ⟨g, ⟨𝒰.hom_ext _ _ fun (k : σ) => ?_, ?_⟩, fun y hy => 𝒰.hom_ext _ _ fun (k : σ) => ?_⟩
  · change spMap (algebraMap T (Localization.Away (w k))) ≫ _ = spMap (algebraMap T (Localization.Away (w k))) ≫ _
    rw [← Category.assoc, hg, (hx k).1, spc]
  · refine GlobalTheory.T.isSectionCoordinateVector_of_locally_on_ring X M σ th T _ w hM hw fun p => ?_
    obtain ⟨k, hk⟩ : ∃ k : σ, p ∈ Set.range (spMap (algebraMap T (Localization.Away (w k)))) := 𝒰.exists_eq p
    refine ⟨Localization.Away (w k), inferInstance, algebraMap _ _, inferInstance, hk, ?_⟩
    rw [hg]
    exact (hx k).2
  · change spMap (algebraMap T (Localization.Away (w k))) ≫ _ = spMap (algebraMap T (Localization.Away (w k))) ≫ _
    rw [hg]
    refine hx' k _ ⟨?_, bc hM hy.2 _⟩
    rw [Category.assoc, hy.1, spc]
end GlobalTheory.ZM.SegreCoord
