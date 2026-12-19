-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_budget_price_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:15:17.417502+00:00
-- url     : https://prove2.me/submissions/ffe8e426-c244-4ede-a06c-a950446ba25c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_a3.hex_27.Thm_CarbonPricingTraffic_section_7_affine_emission_price_sensitivity

open CarbonPricingTraffic in
theorem solution (N : Inst) (A : N.Path → N.Path → ℝ)
    (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ m : ℝ, 0 < m ∧ ∀ (B l : ℝ), 0 ≤ l → ∀ x₀ ∈ N.WE1 τ g0 0, ∀ x ∈ N.WE1 τ g0 l,
      N.G1 g0 x ≤ B → m * (N.G1 g0 x₀ - B) ≤ l * ∑ ip, g0 ip ^ 2 := by
  intro τ
  obtain ⟨m, hm, h⟩ := section_7_affine_emission_price_sensitivity N A b g0 hA
  refine ⟨m, hm, fun B l hl x₀ hx₀ x hx hB => ?_⟩
  have := (h 0 l hl x₀ hx₀ x hx).2
  rw [sub_zero] at this
  nlinarith
