-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_travel_time_scaling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:17:25.045367+00:00
-- url     : https://prove2.me/submissions/ac6ab3bd-15fc-4390-9fea-539b090f26ec

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) :
    (∀ θ lam : ℝ, 0 < θ → N.WE1 (fun x ip => θ * τ x ip) g0 lam = N.WE1 τ g0 (lam / θ)) ∧
    (∀ θ₁ θ₂ lam B : ℝ, 0 < θ₁ → 0 ≤ lam → (N.WE1 τ g0 (lam / θ₂)).Nonempty →
      (∀ y ∈ N.WE1 τ g0 (lam / θ₂), N.G1 g0 y ≤ B) →
      ∀ θ ∈ Set.Icc θ₁ θ₂, ∀ x ∈ N.WE1 (fun x ip => θ * τ x ip) g0 lam, N.G1 g0 x ≤ B) := by
  have hscale : ∀ θ lam : ℝ, 0 < θ →
      N.WE1 (fun x ip => θ * τ x ip) g0 lam = N.WE1 τ g0 (lam / θ) := by
    intro θ lam hθ
    have hcost : ∀ x ip, Inst.pricedCost (fun x ip => θ * τ x ip) (N.single g0) (fun _ => lam) x ip
        = θ * Inst.pricedCost τ (N.single g0) (fun _ => lam / θ) x ip := by
      intro x ip
      simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton]
      field_simp
    ext x
    show N.IsWardrop _ x ↔ N.IsWardrop _ x
    unfold Inst.IsWardrop
    simp only [hcost]
    constructor
    · rintro ⟨hf, hw⟩
      exact ⟨hf, fun i p q hp => le_of_mul_le_mul_left (hw i p q hp) hθ⟩
    · rintro ⟨hf, hw⟩
      exact ⟨hf, fun i p q hp => mul_le_mul_of_nonneg_left (hw i p q hp) hθ.le⟩
  refine ⟨hscale, fun θ₁ θ₂ lam B hθ₁ hlam hne hcert θ hθ x hx => ?_⟩
  have hθpos : 0 < θ := lt_of_lt_of_le hθ₁ hθ.1
  have hθ₂ : 0 < θ₂ := lt_of_lt_of_le hθpos hθ.2
  rw [hscale θ lam hθpos] at hx
  obtain ⟨y, hy⟩ := hne
  have hle : lam / θ₂ ≤ lam / θ := div_le_div_of_nonneg_left hlam hθpos hθ.2
  rcases hle.lt_or_eq with hlt | heq
  · have := (lemma_4_1_monotone_costs N τ hmon (fun _ => g0) (fun _ => lam / θ₂)
      (fun _ => lam / θ) y x hy hx).2.2 () (fun k hk => absurd rfl hk) hlt
    exact le_trans this (hcert y hy)
  · rw [← heq] at hx; exact hcert x hx
