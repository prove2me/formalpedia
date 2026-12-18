-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:19:43.407267+00:00
-- url     : https://prove2.me/submissions/ca067680-805b-4d85-b194-0060379c8c41

import Mathlib

theorem solution {X : Type} (F : Set X) (Φ G : X → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : X)
    (hl₁ : 0 ≤ l₁) (hl : l₁ < l₂) (hx₁ : x₁ ∈ F) (hx₂ : x₂ ∈ F)
    (hmin₁ : ∀ y ∈ F, Φ x₁ + l₁ * G x₁ ≤ Φ y + l₁ * G y)
    (hmin₂ : ∀ y ∈ F, Φ x₂ + l₂ * G x₂ ≤ Φ y + l₂ * G y) :
    Φ x₁ - Φ x₂ ≤ l₁ * (G x₂ - G x₁) ∧ Φ x₁ - Φ x₂ ≥ l₂ * (G x₂ - G x₁) ∧
    (l₂ - l₁) * (G x₂ - G x₁) ≤ 0 ∧ G x₂ ≤ G x₁ ∧ Φ x₁ ≤ Φ x₂ := by
  have a := hmin₁ x₂ hx₂
  have b := hmin₂ x₁ hx₁
  have h1 : Φ x₁ - Φ x₂ ≤ l₁ * (G x₂ - G x₁) := by linarith
  have h2 : Φ x₁ - Φ x₂ ≥ l₂ * (G x₂ - G x₁) := by linarith
  have h3 : (l₂ - l₁) * (G x₂ - G x₁) ≤ 0 := by linarith
  have h4 : G x₂ ≤ G x₁ := by
    by_contra hc
    push Not at hc
    have : 0 < (l₂ - l₁) * (G x₂ - G x₁) := mul_pos (by linarith) (by linarith)
    linarith
  refine ⟨h1, h2, h3, h4, ?_⟩
  have : l₁ * (G x₂ - G x₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl₁ (by linarith)
  linarith
