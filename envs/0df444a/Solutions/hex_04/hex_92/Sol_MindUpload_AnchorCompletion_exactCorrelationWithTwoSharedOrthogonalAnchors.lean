-- Prove2me | solution 1 for MindUpload.AnchorCompletion.exactCorrelationWithTwoSharedOrthogonalAnchors
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:07:13.382489+00:00
-- url     : https://prove2.me/submissions/31766454-60be-4bb4-b59c-e9d91f076ced

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution
    (a b p q c : ℝ) (hA : a^2+p^2 ≤ 1) (hB : b^2+q^2 ≤ 1) :
    (∃ u v w : ℝ,
        a^2+p^2+u^2 = 1 ∧ b^2+q^2+v^2+w^2 = 1 ∧ c = a*b+p*q+u*v) ↔
    (c-a*b-p*q)^2 ≤ (1-a^2-p^2)*(1-b^2-q^2) := by
  constructor
  · rintro ⟨u, v, w, h1, h2, hc⟩
    have hu : u ^ 2 = 1 - a ^ 2 - p ^ 2 := by linarith
    have hv : v ^ 2 + w ^ 2 = 1 - b ^ 2 - q ^ 2 := by linarith
    have : c - a * b - p * q = u * v := by linarith
    rw [this, ← hu, ← hv]
    nlinarith [sq_nonneg (u * w)]
  · intro h
    have hA' : 0 ≤ 1 - a ^ 2 - p ^ 2 := by linarith
    have hB' : 0 ≤ 1 - b ^ 2 - q ^ 2 := by linarith
    set u := Real.sqrt (1 - a ^ 2 - p ^ 2) with hu
    have hu2 : u ^ 2 = 1 - a ^ 2 - p ^ 2 := Real.sq_sqrt hA'
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    rcases hu0.lt_or_eq with hpos | hzero
    · set v := (c - a * b - p * q) / u with hv
      have huv : u * v = c - a * b - p * q := by rw [hv]; field_simp
      have hv2 : v ^ 2 ≤ 1 - b ^ 2 - q ^ 2 := by
        have h' : (u * v) ^ 2 ≤ u ^ 2 * (1 - b ^ 2 - q ^ 2) := by rw [huv, hu2]; exact h
        have hu2p : 0 < u ^ 2 := by positivity
        rw [mul_pow] at h'
        exact le_of_mul_le_mul_left h' hu2p
      refine ⟨u, v, Real.sqrt (1 - b ^ 2 - q ^ 2 - v ^ 2), by linarith, ?_, by linarith⟩
      rw [Real.sq_sqrt (by linarith)]; ring
    · have h0 : u ^ 2 = 0 := by rw [← hzero]; ring
      have hc0 : (c - a * b - p * q) ^ 2 ≤ 0 := by
        calc (c - a * b - p * q) ^ 2 ≤ (1 - a ^ 2 - p ^ 2) * (1 - b ^ 2 - q ^ 2) := h
          _ = 0 := by rw [← hu2, h0]; ring
      have hc1 : c - a * b - p * q = 0 := by nlinarith [sq_nonneg (c - a * b - p * q)]
      refine ⟨u, 0, Real.sqrt (1 - b ^ 2 - q ^ 2), by linarith, ?_, by linarith⟩
      rw [Real.sq_sqrt hB']; ring


