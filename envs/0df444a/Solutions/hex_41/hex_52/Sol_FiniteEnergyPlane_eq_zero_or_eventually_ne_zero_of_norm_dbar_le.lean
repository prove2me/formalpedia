-- Prove2me | solution 1 for FiniteEnergyPlane.eq_zero_or_eventually_ne_zero_of_norm_dbar_le
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:22:57.219771+00:00
-- url     : https://prove2.me/submissions/b999ac68-a5e0-468a-ac7d-5df67a3e9d47

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Theorems.hex_e4.hex_2a.Thm_FiniteEnergyPlane_eventually_eq_zero_of_norm_dbar_le



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

/-- On a preconnected open set, a smooth `g` with `|∂ₛg + i ∂ₜg| ≤ M |g|` either vanishes
identically or has only isolated zeros. -/
theorem eq_zero_or_eventually_ne_zero_of_norm_dbar_le_aux (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 := by
  classical
  set u : Set ℂ := {z | ∀ᶠ y in 𝓝 z, g y = 0} with hu
  have huo : IsOpen u := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact hz.eventually_nhds
  by_cases hex : ∃ z ∈ U, ∃ᶠ y in 𝓝[≠] z, g y = 0
  · left
    obtain ⟨z₀, hz₀, hfr⟩ := hex
    have hz₀u : z₀ ∈ u := eventually_eq_zero_of_norm_dbar_le g U hU hg M hM z₀ hz₀ hfr
    have hsub : U ⊆ u := by
      refine hUc.subset_of_closure_inter_subset huo ⟨z₀, hz₀, hz₀u⟩ ?_
      rintro z ⟨hzc, hzU⟩
      by_contra hzu
      have hfr' : ∃ᶠ y in 𝓝[≠] z, g y = 0 := by
        rw [frequently_nhdsWithin_iff]
        have := mem_closure_iff_frequently.1 hzc
        refine this.mono fun y hy => ⟨hy.self_of_nhds, ?_⟩
        rintro rfl
        exact hzu hy
      exact hzu (eventually_eq_zero_of_norm_dbar_le g U hU hg M hM z hzU hfr')
    exact fun z hz => (hsub hz).self_of_nhds
  · right
    push_neg at hex
    intro z hz
    have := hex z hz
    simpa [Filter.Frequently] using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

theorem solution (g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hg : ContDiffOn ℝ ∞ g U) (M : ℝ)
    (hM : ∀ z ∈ U, ‖fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I‖ ≤ M * ‖g z‖) :
    (∀ z ∈ U, g z = 0) ∨ ∀ z ∈ U, ∀ᶠ y in 𝓝[≠] z, g y ≠ 0 :=
  eq_zero_or_eventually_ne_zero_of_norm_dbar_le_aux g U hU hUc hg M hM
