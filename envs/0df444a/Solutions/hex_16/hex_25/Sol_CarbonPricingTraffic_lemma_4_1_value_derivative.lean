-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_value_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:30:14.963289+00:00
-- url     : https://prove2.me/submissions/39e58c15-8719-46eb-ab54-06cce7ffe676

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_84.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_value_function

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (t : ℝ) (ht : 0 < t) (D : ℝ)
    (hD : HasDerivAt (fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible)) D t) :
    ∀ x ∈ N.WE1 τ g0 t, N.G1 g0 x = D := by
  intro x hx
  set v : ℝ → ℝ := fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible) with hv
  obtain ⟨-, -, hsup⟩ := lemma_4_1_value_function N τ Φ hΦ g0 hg0
  obtain ⟨hvt, hsg⟩ := hsup t ht.le x hx
  -- `φ(μ) = v(t) + (μ - t) G(x) - v(μ)` is `≥ 0` near `t` and vanishes at `t`
  set φ : ℝ → ℝ := fun μ => v t + (μ - t) * N.G1 g0 x - v μ with hφ
  have hmin : IsLocalMin φ t := by
    filter_upwards [Ioi_mem_nhds ht] with μ hμ
    have := hsg μ (le_of_lt hμ)
    simp only [hφ, sub_self, zero_mul, add_zero]
    linarith
  have hφd : HasDerivAt φ (N.G1 g0 x - D) t := by
    have h1 : HasDerivAt (fun μ : ℝ => (μ - t) * N.G1 g0 x) (N.G1 g0 x) t := by
      simpa using ((hasDerivAt_id t).sub_const t).mul_const (N.G1 g0 x)
    exact ((h1.const_add (v t)).sub hD)
  have := hmin.hasDerivAt_eq_zero hφd
  linarith
