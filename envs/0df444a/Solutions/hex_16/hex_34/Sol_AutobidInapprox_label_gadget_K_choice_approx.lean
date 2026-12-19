-- Prove2me | solution 1 for AutobidInapprox.label_gadget_K_choice_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:22:38.169979+00:00
-- url     : https://prove2.me/submissions/a2db0e8c-e678-4e18-bc5e-50e502298fdc

import Mathlib

theorem solution (n M K β ε' : ℝ) (hn : 0 ≤ n) (hε : 0 < ε')
    (hβ0 : 0 ≤ β) (hβ : β ≤ ε' / (4 * (1 + ε'))) (hK : 0 < K) (hKM : 2 * M * n / ε' ≤ K) :
    M * n + K ≤ (1 - β) ^ 2 * (n + K) * (1 + ε') ∧ M * n + K ≤ (1 - β) * K * (1 + ε') := by
  have h1ε : 0 < 1 + ε' := by linarith
  -- 4 β (1 + ε') ≤ ε'
  have hβ' : 4 * β * (1 + ε') ≤ ε' := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have hβ1 : β ≤ 1 / 4 := by nlinarith
  -- (1 - β)² (1 + ε') ≥ 1 + ε'/2
  have hc : 1 + ε' / 2 ≤ (1 - β) ^ 2 * (1 + ε') := by nlinarith [sq_nonneg β]
  have hc1 : (1 - β) ^ 2 * (1 + ε') ≤ (1 - β) * (1 + ε') := by
    have : (1 - β) ^ 2 ≤ 1 - β := by nlinarith
    exact mul_le_mul_of_nonneg_right this h1ε.le
  -- K ε' / 2 ≥ M n
  have hKn : M * n ≤ K * (ε' / 2) := by
    rw [div_le_iff₀ hε] at hKM; linarith
  have base : M * n + K ≤ (1 - β) ^ 2 * (1 + ε') * K := by
    have := mul_le_mul_of_nonneg_right hc hK.le
    nlinarith
  constructor
  · have : (1 - β) ^ 2 * (1 + ε') * K ≤ (1 - β) ^ 2 * (n + K) * (1 + ε') := by
      have hq : 0 ≤ (1 - β) ^ 2 * (1 + ε') := by positivity
      nlinarith
    linarith
  · have := mul_le_mul_of_nonneg_right hc1 hK.le
    nlinarith
