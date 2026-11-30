-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_binary_alpha_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:54.958079+00:00
-- url     : https://prove2.me/submissions/7730fa03-205f-4bc6-8e3a-2d9fd45ff6b4

import Mathlib

open Finset in
theorem solution (m k : ℕ) (D : Fin m → Fin k → Fin k → ℝ) (h : Fin m → Fin k → ℝ)
    (hh : ∀ i l, h i l = 1 ∨ h i l = -1)
    (W : ℝ → ℝ)
    (hW : ∀ b, W b = ∑ i, ∑ l0, ∑ l1, if h i l0 - h i l1 = 2 * b then D i l0 l1 else 0)
    (hWp : 0 < W 1) (hWm : 0 < W (-1)) :
    (∀ α : ℝ, ∑ i, ∑ l0, ∑ l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
      W 0 + W 1 * Real.exp α + W (-1) * Real.exp (-α)) ∧
    ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W (-1) / W 1)) * (h i l0 - h i l1)) =
      W 0 + 2 * Real.sqrt (W (-1) * W 1) ∧
    ∀ α : ℝ, ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W (-1) / W 1)) * (h i l0 - h i l1)) ≤
      ∑ i, ∑ l0, ∑ l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) := by
  have hZ : ∀ α : ℝ, ∑ i, ∑ l0, ∑ l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
      W 0 + W 1 * Real.exp α + W (-1) * Real.exp (-α) := by
    intro α
    have pt : ∀ i l0 l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
        (if h i l0 - h i l1 = 2 * 0 then D i l0 l1 else 0) +
        (if h i l0 - h i l1 = 2 * 1 then D i l0 l1 else 0) * Real.exp α +
        (if h i l0 - h i l1 = 2 * (-1) then D i l0 l1 else 0) * Real.exp (-α) := by
      intro i l0 l1
      rcases hh i l0 with h0 | h0 <;> rcases hh i l1 with h1 | h1 <;>
        rw [h0, h1] <;> norm_num <;> left <;> ring
    simp only [pt, sum_add_distrib, ← sum_mul, hW]
  refine ⟨hZ, ?_, ?_⟩
  · rw [hZ]
    set s := Real.exp (1 / 2 * Real.log (W (-1) / W 1)) with hs
    have hspos : 0 < s := Real.exp_pos _
    have hs2 : s * s = W (-1) / W 1 := by
      rw [hs, ← Real.exp_add, show 1 / 2 * Real.log (W (-1) / W 1) +
        1 / 2 * Real.log (W (-1) / W 1) = Real.log (W (-1) / W 1) by ring,
        Real.exp_log (div_pos hWm hWp)]
    have hinv : Real.exp (-(1 / 2 * Real.log (W (-1) / W 1))) = s⁻¹ := by
      rw [Real.exp_neg]
    rw [hinv]
    have e1 : Real.sqrt (W (-1) * W 1) = W 1 * s := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (mul_pos hWp hspos)]
      have : W 1 * s * (W 1 * s) = W 1 * W 1 * (s * s) := by ring
      rw [this, hs2]; field_simp
    have e2 : W (-1) * s⁻¹ = W 1 * s := by
      field_simp
      rw [sq, hs2]; field_simp
    rw [e2, e1]; ring
  · intro α
    rw [hZ, hZ, Real.exp_neg, Real.exp_neg]
    set s := Real.exp (1 / 2 * Real.log (W (-1) / W 1)) with hs
    have hspos : 0 < s := Real.exp_pos _
    have hs2 : s * s = W (-1) / W 1 := by
      rw [hs, ← Real.exp_add, show 1 / 2 * Real.log (W (-1) / W 1) +
        1 / 2 * Real.log (W (-1) / W 1) = Real.log (W (-1) / W 1) by ring,
        Real.exp_log (div_pos hWm hWp)]
    set u := Real.exp α with hu
    have hupos : 0 < u := Real.exp_pos _
    have hWs : W (-1) = W 1 * (s * s) := by rw [hs2]; field_simp
    rw [hWs]
    have key : W 1 * s + W 1 * (s * s) * s⁻¹ ≤ W 1 * u + W 1 * (s * s) * u⁻¹ := by
      have e1 : W 1 * (s * s) * s⁻¹ = W 1 * s := by field_simp
      rw [e1]
      have : W 1 * u + W 1 * (s * s) * u⁻¹ - (W 1 * s + W 1 * s) = W 1 * (u - s) ^ 2 / u := by
        field_simp; ring
      have : 0 ≤ W 1 * (u - s) ^ 2 / u := by positivity
      linarith
    linarith
