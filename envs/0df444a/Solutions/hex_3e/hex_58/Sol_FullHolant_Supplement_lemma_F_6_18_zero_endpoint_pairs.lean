-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_18_zero_endpoint_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:20:45.026395+00:00
-- url     : https://prove2.me/submissions/e21d93b1-2b24-4ca9-8cf6-9c6cffa71542

import Mathlib

set_option autoImplicit false

theorem solution (N : ℕ) (hN : Odd N) (x01 x02 x03 x12 x13 x23 : ℂ)
    (hB1 : (x01 = 0 ∧ x23 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x01 = ρ ∧ x23 = ρ * α)
    (hB2 : (x02 = 0 ∧ x13 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x02 = ρ ∧ x13 = ρ * α)
    (hB3 : (x03 = 0 ∧ x12 = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ x03 = ρ ∧ x12 = ρ * α)
    (hR12 : ∃ α : ℂ, α ^ N = 1 ∧ ((x13 = -α * x01 ∧ x23 = -α * x02) ∨
      (x02 = 0 ∧ x13 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x13 = α * x02)))
    (hR13 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x01 ∧ x23 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x23 = α * x01) ∨ (x01 = 0 ∧ x23 = 0 ∧ x12 = α * x03)))
    (hR23 : ∃ α : ℂ, α ^ N = 1 ∧ ((x12 = -α * x02 ∧ x13 = -α * x03) ∨
      (x03 = 0 ∧ x12 = 0 ∧ x13 = α * x02) ∨ (x02 = 0 ∧ x13 = 0 ∧ x12 = α * x03))) :
    ¬ (x01 ≠ 0 ∧ x02 ≠ 0 ∧ x03 ≠ 0) ∧
    (x01 ≠ 0 → x02 ≠ 0 → ∃ ρ δ γ : ℂ, ρ ≠ 0 ∧ δ ^ N = 1 ∧ γ ^ N = 1 ∧
      x01 = ρ ∧ x23 = ρ * δ ∧ x13 = ρ * (-γ) ∧ x02 = ρ * (-(δ * γ⁻¹))) := by
  have hN0 : N ≠ 0 := hN.pos.ne'
  have ne0 : ∀ α : ℂ, α ^ N = 1 → α ≠ 0 := by
    intro α hα h0; rw [h0, zero_pow hN0] at hα; exact zero_ne_one hα
  -- a nonzero pair has both entries nonzero, with ratio in μ_N
  have pair : ∀ a b : ℂ, ((a = 0 ∧ b = 0) ∨ ∃ ρ α : ℂ, ρ ≠ 0 ∧ α ^ N = 1 ∧ a = ρ ∧ b = ρ * α) →
      a ≠ 0 → ∃ α : ℂ, α ^ N = 1 ∧ b = a * α := by
    intro a b h ha
    rcases h with ⟨h0, -⟩ | ⟨ρ, α, -, hα, rfl, rfl⟩
    · exact absurd h0 ha
    · exact ⟨α, hα, rfl⟩
  -- with both pairs nonzero, the reflection relation is proportional and gives a -μ_N ratio
  have ratio : ∀ a b c d : ℂ, a ≠ 0 → b ≠ 0 → (∃ α : ℂ, α ^ N = 1 ∧ d = a * α) →
      (∃ α : ℂ, α ^ N = 1 ∧ ((c = -α * a ∧ d = -α * b) ∨ (b = 0 ∧ c = 0 ∧ d = α * a) ∨
        (a = 0 ∧ d = 0 ∧ c = α * b))) →
      ∃ γ δ : ℂ, γ ^ N = 1 ∧ δ ^ N = 1 ∧ c = -γ * a ∧ d = a * δ ∧ b = -(δ * γ⁻¹) * a := by
    intro a b c d ha hb ⟨δ, hδ, hd⟩ ⟨γ, hγ, h⟩
    rcases h with ⟨hc, hd'⟩ | ⟨h0, -, -⟩ | ⟨h0, -, -⟩
    · refine ⟨γ, δ, hγ, hδ, hc, hd, ?_⟩
      have hγ0 := ne0 γ hγ
      rw [hd] at hd'
      field_simp
      linear_combination hd'
    · exact absurd h0 hb
    · exact absurd h0 ha
  have neg_ratio : ∀ a b : ℂ, ∀ γ δ : ℂ, γ ^ N = 1 → δ ^ N = 1 → b = -(δ * γ⁻¹) * a →
      ∃ ε : ℂ, ε ^ N = 1 ∧ b = -ε * a := by
    intro a b γ δ hγ hδ hb
    exact ⟨δ * γ⁻¹, by simp [mul_pow, inv_pow, hγ, hδ], hb⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨γ₁, δ₁, hγ₁, hδ₁, -, -, e12⟩ := ratio _ _ _ _ h1 h2 (pair _ _ hB1 h1) hR12
    obtain ⟨γ₂, δ₂, hγ₂, hδ₂, -, -, e13⟩ := ratio _ _ _ _ h1 h3 (pair _ _ hB1 h1) hR13
    obtain ⟨γ₃, δ₃, hγ₃, hδ₃, -, -, e23⟩ := ratio _ _ _ _ h2 h3
      (by obtain ⟨α, hα, e⟩ := pair _ _ hB2 h2; exact ⟨α, hα, e⟩) hR23
    obtain ⟨ε₁, hε₁, f12⟩ := neg_ratio _ _ _ _ hγ₁ hδ₁ e12
    obtain ⟨ε₂, hε₂, f13⟩ := neg_ratio _ _ _ _ hγ₂ hδ₂ e13
    obtain ⟨ε₃, hε₃, f23⟩ := neg_ratio _ _ _ _ hγ₃ hδ₃ e23
    have e : -ε₂ = ε₃ * ε₁ := by
      apply mul_right_cancel₀ h1
      rw [← f13, f23, f12]; ring
    have : (-ε₂) ^ N = 1 := by rw [e, mul_pow, hε₁, hε₃, one_mul]
    rw [neg_pow, hε₂, hN.neg_one_pow] at this
    norm_num at this
  · intro h1 h2
    obtain ⟨γ, δ, hγ, hδ, hc, hd, hb⟩ := ratio _ _ _ _ h1 h2 (pair _ _ hB1 h1) hR12
    refine ⟨x01, δ, γ, h1, hδ, hγ, rfl, hd, ?_, ?_⟩
    · rw [hc]; ring
    · rw [hb]; ring
