-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_emissions_budget_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:48:21.139276+00:00
-- url     : https://prove2.me/submissions/2eee243b-be15-4463-996c-1ae5b099f9ae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c4.hex_b3.Thm_CarbonPricingTraffic_section_7_price_corridor_emission_formula

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (lo hi B₁ B₂ : ℝ) (xlo xhi : N.Flow)
    (hxlo : xlo ∈ N.WE1 τ g lo) (hxhi : xhi ∈ N.WE1 τ g hi)
    (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow)
    (h₁ : lo ≤ l₁ ∧ l₁ ≤ hi) (hx₁ : x₁ ∈ N.WE1 τ g l₁)
    (hup₁ : lo < l₁ → B₁ ≤ N.G1 g x₁) (hdown₁ : l₁ < hi → N.G1 g x₁ ≤ B₁)
    (h₂ : lo ≤ l₂ ∧ l₂ ≤ hi) (hx₂ : x₂ ∈ N.WE1 τ g l₂)
    (hup₂ : lo < l₂ → B₂ ≤ N.G1 g x₂) (hdown₂ : l₂ < hi → N.G1 g x₂ ≤ B₂) :
    |N.G1 g x₂ - N.G1 g x₁| ≤ |B₂ - B₁| ∧ (B₁ ≤ B₂ → N.G1 g x₁ ≤ N.G1 g x₂) := by
  have e₁ := section_7_price_corridor_emission_formula N τ μ hμ hsm g B₁ lo hi xlo xhi hxlo hxhi
    l₁ x₁ h₁ hx₁ hup₁ hdown₁
  have e₂ := section_7_price_corridor_emission_formula N τ μ hμ hsm g B₂ lo hi xlo xhi hxlo hxhi
    l₂ x₂ h₂ hx₂ hup₂ hdown₂
  rw [e₁, e₂]
  refine ⟨?_, fun hB => min_le_min le_rfl (max_le_max le_rfl hB)⟩
  have hm := abs_max_sub_max_le_abs B₂ B₁ (N.G1 g xhi)
  rw [max_comm B₂, max_comm B₁] at hm
  have hn := abs_min_sub_min_le_max (N.G1 g xlo) (max (N.G1 g xhi) B₂) (N.G1 g xlo)
    (max (N.G1 g xhi) B₁)
  rw [sub_self, abs_zero] at hn
  exact hn.trans (max_le (abs_nonneg _) hm)
