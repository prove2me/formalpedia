-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.appLE_ratio_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:07:53.470918+00:00
-- url     : https://prove2.me/submissions/14a4b2c7-af2f-4ba6-b6f1-541258a0332d

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure
import Theorems.hex_3e.hex_1e.Thm_GlobalTheory_BasicOpenLocalExtension_appLE_ratio
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory GlobalTheory.BasicOpenLocalExtension
open HomogeneousLocalization
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
namespace GlobalTheory.BasicOpenLocalExtension
theorem _root_.solution {T : Scheme.{0}} [IsAffine T] (f : A →+* Γ(T, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) {r a : A} (hr : r ∈ 𝒜 1)
    (ha : a ∈ 𝒜 1) (W : T.Opens)
    (hW : W ≤ Proj.fromOfGlobalSections 𝒜 f hf ⁻¹ᵁ Proj.basicOpen 𝒜 r) {x y : Γ(T, ⊤)}
    (h : f a * x = f r * y) :
    (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) W hW (ratio 𝒜 hr ha) *
      T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op x =
        T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op y := by
  have hW' : W ≤ T.basicOpen (f r) :=
    hW.trans (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos hr).le
  have h1 : (Proj.fromOfGlobalSections 𝒜 f hf).appLE (Proj.basicOpen 𝒜 r) (T.basicOpen (f r))
      (Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos hr).ge (ratio 𝒜 hr ha) *
      algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) x =
        algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) y := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := Γ(T, T.basicOpen (f r))) (f r)).mul_left_cancel
    rw [← map_mul, ← h, map_mul, ← appLE_ratio 𝒜 f hf hr ha]
    ring
  have h2 := congrArg (T.presheaf.map (homOfLE hW').op) h1
  have h3 : ∀ z, T.presheaf.map (homOfLE hW').op (algebraMap Γ(T, ⊤) Γ(T, T.basicOpen (f r)) z) =
      T.presheaf.map (homOfLE le_top : W ⟶ ⊤).op z := fun z ↦ by
    change T.presheaf.map (homOfLE hW').op (T.presheaf.map (homOfLE le_top).op z) = _
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rwa [map_mul, h3, h3, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at h2
end GlobalTheory.BasicOpenLocalExtension
