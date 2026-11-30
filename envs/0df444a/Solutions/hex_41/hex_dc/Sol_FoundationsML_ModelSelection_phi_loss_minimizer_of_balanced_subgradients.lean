-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_loss_minimizer_of_balanced_subgradients
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:47:37.771112+00:00
-- url     : https://prove2.me/submissions/9c2a9562-600d-4344-b128-8600ba1221b0

import Mathlib

theorem solution (Φ : ℝ → ℝ) (η u v₁ v₂ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    ∀ w, η * Φ (-u) + (1 - η) * Φ u ≤ η * Φ (-w) + (1 - η) * Φ w := by
  intro w
  obtain ⟨h0, h1⟩ := hη
  have a := mul_le_mul_of_nonneg_left (hv₁ (-w)) h0
  have b := mul_le_mul_of_nonneg_left (hv₂ w) (sub_nonneg.mpr h1)
  have key : η * (v₁ * (-w - -u)) + (1 - η) * (v₂ * (w - u)) = 0 := by
    have : η * (v₁ * (-w - -u)) = -((1 - η) * v₂) * (w - u) := by rw [← hbal]; ring
    rw [this]; ring
  nlinarith [a, b, key]
