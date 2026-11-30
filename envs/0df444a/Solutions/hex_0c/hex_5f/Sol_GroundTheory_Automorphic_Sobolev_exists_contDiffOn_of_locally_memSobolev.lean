-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_contDiffOn_of_locally_memSobolev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:23.9306+00:00
-- url     : https://prove2.me/submissions/500d5817-1f0d-40cf-ac81-d8eb8309b0b1

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_fa.hex_16.Thm_GroundTheory_Automorphic_Sobolev_exists_contDiff_of_memSobolev
import Theorems.hex_a7.hex_d6.Thm_GroundTheory_Automorphic_Sobolev_exists_contDiffOn_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {u : 𝓢'(E, ℂ)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ ψ : 𝓢(E, ℂ), (∀ᶠ y in nhds x, ψ y = 1) ∧
      ∀ t, MemSobolev t 2 (smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω →
      u φ = ∫ x, φ x • g x := by
  refine exists_contDiffOn_of_local hΩ (fun φ ψ _ _ _ _ ↦ map_add u φ ψ) fun x hx ↦ ?_
  obtain ⟨ψ, hψ1, hψ⟩ := h x hx
  obtain ⟨t, ht1, htopen, hxt⟩ := eventually_nhds_iff.1 hψ1
  obtain ⟨G, hG, hrep⟩ := exists_contDiff_of_memSobolev hψ
  refine ⟨t ∩ Ω, G, htopen.inter hΩ, ⟨hxt, hx⟩, Set.inter_subset_right, hG, fun φ _ hφ ↦ ?_⟩
  rw [← hrep φ, smulLeftCLM_apply_apply]
  congr 1
  ext y
  rw [SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth, smul_eq_mul]
  by_cases hy : φ y = 0
  · rw [hy, mul_zero]
  · rw [ht1 y (hφ (subset_tsupport _ hy)).1, one_mul]
end GroundTheory.Automorphic.Sobolev
