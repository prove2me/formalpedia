-- Prove2me | solution 1 for GlobalTheory.BasicOpenLocalExtension.basicOpen_ratio_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:01:34.456151+00:00
-- url     : https://prove2.me/submissions/bc0842b3-47ec-4b72-823c-e0fd4bcfc643

import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBasicOpenOfMemClosure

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
theorem _root_.solution {r a : A} (hr : r ∈ 𝒜 1) (ha : a ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratio 𝒜 hr ha) ≤ Proj.basicOpen 𝒜 a := by
  intro y hy
  have hy' : y ∈ Proj.basicOpen 𝒜 r := (Proj 𝒜).basicOpen_le _ hy
  have h1 : (⟨y, hy'⟩ : (Proj.basicOpen 𝒜 r).toScheme) ∈
      (Proj.basicOpen 𝒜 r).ι ⁻¹ᵁ (Proj 𝒜).basicOpen (ratio 𝒜 hr ha) := hy
  rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen] at h1
  have h2 : (⟨y, hy'⟩ : (Proj.basicOpen 𝒜 r).toScheme) ∈
      (Proj.basicOpenIsoSpec 𝒜 r hr one_pos).hom ⁻¹ᵁ
        PrimeSpectrum.basicOpen (Away.isLocalizationElem hr ha) := h1
  rw [← Proj.awayι_preimage_basicOpen 𝒜 hr one_pos ha one_pos, ← Scheme.Hom.comp_preimage,
    Proj.awayι, Iso.hom_inv_id_assoc] at h2
  exact h2
end GlobalTheory.BasicOpenLocalExtension
