-- Prove2me | solution 1 for MindUpload.MixedTolerance.exactEndpointBudgetForMixedTolerance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:08:56.794795+00:00
-- url     : https://prove2.me/submissions/b6e0f50f-e8d4-4aa7-8dc8-52db18caeb1f

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Abs


def agrees (e r x y : ℝ) : Prop := |x-y| ≤ e + r * max x y

theorem solution
    (e₁ e₂ r₁ r₂ x y : ℝ) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hR₁ : r₁ < 1) (hR₂ : r₂ < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∃ z : ℝ, 0 ≤ z ∧ agrees e₁ r₁ x z ∧ agrees e₂ r₂ z y) ↔
      ((1-r₁)*(1-r₂)*y ≤ x+e₁+(1-r₁)*e₂ ∧
       (1-r₂)*(1-r₁)*x ≤ y+e₂+(1-r₂)*e₁) := by
  have char : ∀ e r u v : ℝ, 0 ≤ e → 0 ≤ r → 0 ≤ u → 0 ≤ v →
      (agrees e r u v ↔ ((1 - r) * v ≤ u + e ∧ (1 - r) * u ≤ v + e)) := by
    intro e r u v he hr hu hv
    unfold agrees
    rw [abs_le]
    have hu' : 0 ≤ r * u := mul_nonneg hr hu
    have hv' : 0 ≤ r * v := mul_nonneg hr hv
    rcases le_total u v with h | h
    · rw [max_eq_right h]
      constructor
      · intro H; constructor <;> grind
      · intro H; constructor <;> grind
    · rw [max_eq_left h]
      constructor
      · intro H; constructor <;> grind
      · intro H; constructor <;> grind
  have ha : 0 < 1 - r₁ := by grind
  have hb : 0 < 1 - r₂ := by grind
  have ha1 : 1 - r₁ ≤ 1 := by grind
  have hb1 : 1 - r₂ ≤ 1 := by grind
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    rw [char _ _ _ _ he₁ hr₁ hx hz] at h1
    rw [char _ _ _ _ he₂ hr₂ hz hy] at h2
    constructor
    · have k := mul_le_mul_of_nonneg_left h2.1 ha.le
      rw [mul_assoc]
      calc (1 - r₁) * ((1 - r₂) * y) ≤ (1 - r₁) * (z + e₂) := k
        _ = (1 - r₁) * z + (1 - r₁) * e₂ := mul_add _ _ _
        _ ≤ x + e₁ + (1 - r₁) * e₂ := by grind
    · have k := mul_le_mul_of_nonneg_left h1.2 hb.le
      grind
  · rintro ⟨c1, c2⟩
    refine ⟨max (max 0 ((1 - r₁) * x - e₁)) ((1 - r₂) * y - e₂), ?_, ?_, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · rw [char _ _ _ _ he₁ hr₁ hx (le_trans (le_max_left _ _) (le_max_left _ _))]
      constructor
      · rw [mul_max_of_nonneg _ _ ha.le, mul_max_of_nonneg _ _ ha.le]
        have f1 : (1 - r₁) * x ≤ x := mul_le_of_le_one_left hx ha1
        have f2 : (1 - r₁) * ((1 - r₁) * x) ≤ (1 - r₁) * x :=
          mul_le_of_le_one_left (mul_nonneg ha.le hx) ha1
        have f3 : (1 - r₁) * e₁ ≤ e₁ := mul_le_of_le_one_left he₁ ha1
        have f4 : 0 ≤ (1 - r₁) * e₁ := mul_nonneg ha.le he₁
        refine max_le (max_le ?_ ?_) ?_
        · grind
        · grind
        · grind
      · have := le_max_right (max 0 ((1 - r₁) * x - e₁)) ((1 - r₂) * y - e₂)
        have := le_max_right 0 ((1 - r₁) * x - e₁)
        have := le_max_left (max 0 ((1 - r₁) * x - e₁)) ((1 - r₂) * y - e₂)
        grind
    · rw [char _ _ _ _ he₂ hr₂ (le_trans (le_max_left _ _) (le_max_left _ _)) hy]
      constructor
      · have := le_max_right (max 0 ((1 - r₁) * x - e₁)) ((1 - r₂) * y - e₂)
        grind
      · rw [mul_max_of_nonneg _ _ hb.le, mul_max_of_nonneg _ _ hb.le]
        have f1 : (1 - r₂) * y ≤ y := mul_le_of_le_one_left hy hb1
        have f2 : (1 - r₂) * ((1 - r₂) * y) ≤ (1 - r₂) * y :=
          mul_le_of_le_one_left (mul_nonneg hb.le hy) hb1
        have f3 : (1 - r₂) * e₂ ≤ e₂ := mul_le_of_le_one_left he₂ hb1
        have f4 : 0 ≤ (1 - r₂) * e₂ := mul_nonneg hb.le he₂
        refine max_le (max_le ?_ ?_) ?_
        · grind
        · grind
        · grind


