-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_distance_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:24:10.956202+00:00
-- url     : https://prove2.me/submissions/d880e60d-1bef-4394-ab5c-16c76ca86235

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_3a.hex_7f.Thm_CarbonPricingTraffic_section_7_speed_dependent_emissions

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (ℓ : N.Path → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a * ℓ ip + c * τ x ip
    (∀ (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow), 0 ≤ l₁ → l₁ < l₂ → x₁ ∈ N.WE τ g (fun _ => l₁) →
      x₂ ∈ N.WE τ g (fun _ => l₂) → N.G1 ℓ x₂ ≤ N.G1 ℓ x₁) ∧
    (0 < c → ∀ (l : ℝ) (x y : N.Flow), 0 ≤ l → x ∈ N.WE τ g (fun _ => l) →
      y ∈ N.WE1 τ ℓ (a / c) → N.G1 ℓ y ≤ N.G1 ℓ x) := by
  intro g
  have mono : ∀ (m₁ m₂ : ℝ) (x₁ x₂ : N.Flow), m₁ < m₂ → x₁ ∈ N.WE1 τ ℓ m₁ →
      x₂ ∈ N.WE1 τ ℓ m₂ → N.G1 ℓ x₂ ≤ N.G1 ℓ x₁ := by
    intro m₁ m₂ x₁ x₂ hm h₁ h₂
    have L := lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => ℓ) (fun _ => m₁) (fun _ => m₂)
      x₁ x₂ h₁ h₂
    exact L.2.2 () (fun k hk => absurd rfl hk) hm
  refine ⟨fun l₁ l₂ x₁ x₂ h0 hl h₁ h₂ => ?_, fun hc0 l x y hl hx hy => ?_⟩
  · have e₁ := (section_7_speed_dependent_emissions N τ ℓ a c l₁ ha.le hc h0).1
    have e₂ := (section_7_speed_dependent_emissions N τ ℓ a c l₂ ha.le hc (h0.trans hl.le)).1
    have h₁' : x₁ ∈ N.WE1 τ ℓ (l₁ * a / (1 + l₁ * c)) := e₁ ▸ h₁
    have h₂' : x₂ ∈ N.WE1 τ ℓ (l₂ * a / (1 + l₂ * c)) := e₂ ▸ h₂
    refine mono _ _ x₁ x₂ ?_ h₁' h₂'
    have p1 : 0 < 1 + l₁ * c := by positivity
    have p2 : 0 < 1 + l₂ * c := by nlinarith
    rw [div_lt_div_iff₀ p1 p2]
    nlinarith [mul_pos ha (sub_pos.2 hl)]
  · have e := (section_7_speed_dependent_emissions N τ ℓ a c l ha.le hc hl).1
    have hx' : x ∈ N.WE1 τ ℓ (l * a / (1 + l * c)) := e ▸ hx
    refine mono _ _ x y ?_ hx' hy
    have p1 : 0 < 1 + l * c := by positivity
    rw [div_lt_div_iff₀ p1 hc0]
    nlinarith
