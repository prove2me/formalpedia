-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_finset_of_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:21:51.134388+00:00
-- url     : https://prove2.me/submissions/d59468ba-1085-4e24-82b3-d846e3b6d9eb

import Mathlib
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {𝒢 W : Type*} [Group 𝒢]
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (Φ : 𝒢 → W) (G Γ : Subgroup 𝒢)
    (hΦ : ∀ g g', Φ g = Φ g' ↔ g⁻¹ * g' ∈ G) (C : Set 𝒢)
    (hfin : (Φ '' C ∩ Φ '' (Γ : Set 𝒢)).Finite) :
    ∃ T : Finset 𝒢, (∀ δ ∈ T, δ ∈ Γ) ∧ ∀ g ∈ G, ∀ γ ∈ Γ, ∀ c ∈ C, g = γ * c →
      ∃ δ ∈ T, γ * δ ∈ G ∧ δ⁻¹ * c ∈ G := by
  classical
  have hch : ∀ s ∈ hfin.toFinset, ∃ δ ∈ Γ, Φ δ = s := fun s hs => by
    obtain ⟨-, δ, hδ, rfl⟩ := hfin.mem_toFinset.1 hs
    exact ⟨δ, hδ, rfl⟩
  choose! f hfΓ hfΦ using hch
  refine ⟨hfin.toFinset.image f, fun δ hδ => ?_, fun g hg γ hγ c hc hgc => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hδ
    exact hfΓ s hs
  · have h1 : Φ γ⁻¹ = Φ c := (hΦ _ _).2 (by rw [inv_inv, ← hgc]; exact hg)
    have hs : Φ c ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨⟨c, hc, rfl⟩, γ⁻¹, inv_mem hγ, h1⟩
    refine ⟨f (Φ c), Finset.mem_image_of_mem _ hs, ?_, (hΦ _ _).1 (hfΦ _ hs)⟩
    have := (hΦ γ⁻¹ (f (Φ c))).1 (by rw [hfΦ _ hs, h1])
    rwa [inv_inv] at this
end GroundTheory.Automorphic.Anisotropic
