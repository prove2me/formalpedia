-- Prove2me | solution 1 for AlgCoverage.OddOrder.eq_7_1_7_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:54:22.572609+00:00
-- url     : https://prove2.me/submissions/fd555485-4743-42d8-8138-a37bf87b7086

import Mathlib
import Definitions.hex_44.hex_d1.Def_AlgCoverage_OddOrder_Convolution

open AlgCoverage.OddOrder

namespace P2M_2f3d3fc0

lemma sum_shift {K : Type*} [Group K] [Fintype K] (f : K → ℝ) (z : K) :
    ∑ x : K, f (x⁻¹ * z) = ∑ y : K, f y := by
  refine Fintype.sum_bijective (fun x => x⁻¹ * z) ?_ _ _ (fun _ => rfl)
  constructor
  · intro a b h
    simpa using h
  · intro y
    exact ⟨z * y⁻¹, by group⟩

end P2M_2f3d3fc0

theorem solution (K : Type*) [Group K] [Fintype K] (μ₁ μ₂ : K → ℝ)
    (h₁ : IsSubprob μ₁) (h₂ : IsSubprob μ₂)
    (hle₁ : ∀ z, μ₁ z ≤ haar K z) (hle₂ : ∀ z, μ₂ z ≤ haar K z)
    (δ₁ δ₂ : ℝ) (hδ₁ : ∑ z, μ₁ z = 1 - δ₁) (hδ₂ : ∑ z, μ₂ z = 1 - δ₂) :
    (∀ z, conv μ₁ μ₂ z = (1 - δ₁ - δ₂) * haar K z +
        conv (fun w => haar K w - μ₁ w) (fun w => haar K w - μ₂ w) z) ∧
    ∀ z, max (1 - δ₁ - δ₂) 0 / (Fintype.card K : ℝ) ≤ conv μ₁ μ₂ z ∧
      conv μ₁ μ₂ z ≤ 1 / (Fintype.card K : ℝ) := by
  have hn : (0 : ℝ) < (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hn0 : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hn
  -- the decomposition (7.1)
  have key : ∀ z, conv μ₁ μ₂ z = (1 - δ₁ - δ₂) * haar K z +
      conv (fun w => haar K w - μ₁ w) (fun w => haar K w - μ₂ w) z := by
    intro z
    have hs2 : ∑ x : K, μ₂ (x⁻¹ * z) = 1 - δ₂ := by
      rw [P2M_2f3d3fc0.sum_shift μ₂ z, hδ₂]
    simp only [conv, haar]
    have expand : ∀ x : K, (1 / (Fintype.card K : ℝ) - μ₁ x) *
        (1 / (Fintype.card K : ℝ) - μ₂ (x⁻¹ * z)) =
        (1 / (Fintype.card K : ℝ)) * (1 / (Fintype.card K : ℝ))
          - (1 / (Fintype.card K : ℝ)) * μ₂ (x⁻¹ * z)
          - (1 / (Fintype.card K : ℝ)) * μ₁ x + μ₁ x * μ₂ (x⁻¹ * z) := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => expand x)]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp only [← Finset.mul_sum]
    rw [hs2, hδ₁]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  refine ⟨key, ?_⟩
  intro z
  constructor
  · -- lower bound
    have hnu : 0 ≤ conv (fun w => haar K w - μ₁ w) (fun w => haar K w - μ₂ w) z := by
      simp only [conv]
      apply Finset.sum_nonneg
      intro x _
      apply mul_nonneg
      · linarith [hle₁ x]
      · linarith [hle₂ (x⁻¹ * z)]
    have hmu : 0 ≤ conv μ₁ μ₂ z := by
      simp only [conv]
      apply Finset.sum_nonneg
      intro x _
      exact mul_nonneg (h₁.1 x) (h₂.1 _)
    rw [div_le_iff₀ hn]
    rcases le_total (1 - δ₁ - δ₂) 0 with h | h
    · rw [max_eq_right h]
      nlinarith
    · rw [max_eq_left h]
      have hk := key z
      have hh : haar K z = 1 / (Fintype.card K : ℝ) := rfl
      rw [hh] at hk
      rw [hk]
      have : (1 - δ₁ - δ₂) * (1 / (Fintype.card K : ℝ)) * (Fintype.card K : ℝ)
          = (1 - δ₁ - δ₂) := by field_simp
      nlinarith
  · -- upper bound
    simp only [conv]
    calc ∑ x : K, μ₁ x * μ₂ (x⁻¹ * z) ≤ ∑ x : K, μ₁ x * (1 / (Fintype.card K : ℝ)) := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (h₁.1 x)
          simpa [haar] using hle₂ (x⁻¹ * z)
      _ = (∑ x : K, μ₁ x) * (1 / (Fintype.card K : ℝ)) := by rw [Finset.sum_mul]
      _ ≤ 1 * (1 / (Fintype.card K : ℝ)) := by
          apply mul_le_mul_of_nonneg_right h₁.2
          positivity
      _ = 1 / (Fintype.card K : ℝ) := one_mul _
