-- Prove2me | solution 1 for MetricTSPSublinear.figure_2_4_conflicts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:22:33.609749+00:00
-- url     : https://prove2.me/submissions/2146f41f-b94d-4ca8-9717-8504399a41dd

import Mathlib

theorem solution :
    (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2) = {(2, 6), (3, 5), (3, 6)} ∧
    (∀ p ∈ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2), p.1 = 3 ∨ p.2 = 6) ∧
    (3 - 1) + (6 - 1) ≤ 7 ∧
    ¬ (∀ p ∈ (Finset.Icc 1 3 ×ˢ Finset.Icc 1 6).filter (fun p : ℕ × ℕ => 7 < p.1 + p.2), p.2 = 6) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
