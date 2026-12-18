-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_4_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:50:35.926482+00:00
-- url     : https://prove2.me/submissions/5d557ab6-d397-4e04-872a-78797eefb46a

import Mathlib
import Theorems.hex_be.hex_f3.Thm_CarbonPricingTraffic_lemma_5_4_structure

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed)
    (S : Finset (Fin N.nI × Fin N.nE)) (ℓ : Fin N.nE → Fin (N.K + 1))
    (x₁ x₂ : N.PFlow) (π₁ π₂ : Fin N.nI → Fin N.nV → ℝ) (t₁ t₂ : ℝ)
    (h₁ : (x₁, π₁, t₁) ∈ N.statePoly hN S ℓ) (h₂ : (x₂, π₂, t₂) ∈ N.statePoly hN S ℓ)
    (hlt : t₁ < t₂) :
    (∀ t ∈ Set.Icc t₁ t₂,
      ((t₂ - t) / (t₂ - t₁)) • x₁ + ((t - t₁) / (t₂ - t₁)) • x₂ ∈ N.WEq hN t) ∧
    ((t₂ - t₁) / (t₂ - t₁)) • x₁ + ((t₁ - t₁) / (t₂ - t₁)) • x₂ = x₁ ∧
    ((t₂ - t₂) / (t₂ - t₁)) • x₁ + ((t₂ - t₁) / (t₂ - t₁)) • x₂ = x₂ := by
  have hd : (0 : ℝ) < t₂ - t₁ := sub_pos.mpr hlt
  have hne : t₂ - t₁ ≠ 0 := hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · rintro t ⟨ht1, ht2⟩
    have hθ0 : (0 : ℝ) ≤ (t₂ - t) / (t₂ - t₁) := div_nonneg (by linarith) hd.le
    have hθ1 : (t₂ - t) / (t₂ - t₁) ≤ 1 := by rw [div_le_one hd]; linarith
    have key := (lemma_5_4_structure N hN S ℓ).2.2 x₁ x₂ π₁ π₂ t₁ t₂ h₁ h₂ _ hθ0 hθ1
    have e1 : 1 - (t₂ - t) / (t₂ - t₁) = (t - t₁) / (t₂ - t₁) := by field_simp; ring
    have e2 : (t₂ - t) / (t₂ - t₁) * t₁ + (1 - (t₂ - t) / (t₂ - t₁)) * t₂ = t := by
      field_simp; ring
    rw [e2, e1] at key
    exact key
  · rw [div_self hne, sub_self, zero_div, one_smul, zero_smul, add_zero]
  · rw [div_self hne, sub_self, zero_div, one_smul, zero_smul, zero_add]
