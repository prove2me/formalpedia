-- Prove2me | solution 1 for GlobalTheory.identity_of_localForm_halfPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:40:39.959231+00:00
-- url     : https://prove2.me/submissions/db0670db-7ccb-4778-96fc-29f7d2a60fc5

import Mathlib
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicIdentityContinuation
import Theorems.hex_52.hex_c5.Thm_GlobalTheory_meromorphicAt_of_localForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (f₁ f₂ : ℂ → ℂ) (c : ℝ),
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₁ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s₀ : ℂ, ∃ (k : ℕ) (U : Set ℂ) (Hol : ℂ → ℂ), U ∈ 𝓝 s₀ ∧ (∀ s ∈ U, s ≠ s₀ → Hol s = (s - s₀) ^ k * f₂ s) ∧
      DifferentiableOn ℂ Hol U) →
    (∀ s : ℂ, c < s.re → f₁ s = f₂ s) → ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, f₁ s = f₂ s := by
  intro f₁ f₂ c h₁ h₂ hc s₀
  have hM : MeromorphicOn (f₁ - f₂) Set.univ := fun z _ =>
    (meromorphicAt_of_localForm (h₁ z)).sub (meromorphicAt_of_localForm (h₂ z))
  set y : ℂ := ((c + 1 : ℝ) : ℂ)
  have hy : meromorphicOrderAt (f₁ - f₂) y = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : y ∈ {s : ℂ | c < s.re} := by simp [y]
    have hN : {s : ℂ | c < s.re} ∈ 𝓝[≠] y := nhdsWithin_le_nhds (hopen.mem_nhds hmem)
    filter_upwards [hN] with s hs
    simp [hc s hs]
  have hs₀ : meromorphicOrderAt (f₁ - f₂) s₀ = ⊤ := by
    by_contra hne
    exact hM.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ s₀)
      (Set.mem_univ y) hne hy
  rw [meromorphicOrderAt_eq_top_iff] at hs₀
  filter_upwards [hs₀] with s hs
  simpa [sub_eq_zero] using hs
end GlobalTheory
