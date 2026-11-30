-- Prove2me | solution 1 for FoundationsML.ModelSelection.srm_union_bound_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:46:25.601869+00:00
-- url     : https://prove2.me/submissions/cc30da3b-9d9d-41df-ad94-2a5dfa09d5d9

import Mathlib

open Real in
theorem solution (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) :
    Real.exp (-(2 * (m : ℝ) * (ε / 2 + Real.sqrt (Real.log k / m)) ^ 2)) ≤
      Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hq : 0 ≤ Real.log k / m := div_nonneg hlog hm'.le
  have hs := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg (Real.log k / m)
  have hsq : (k : ℝ) ^ 2 = Real.exp (2 * Real.log k) := by
    rw [show 2 * Real.log k = Real.log k + Real.log k by ring, Real.exp_add, Real.exp_log hk0]; ring
  rw [hsq, ← Real.exp_sub]
  apply Real.exp_le_exp.2
  have h1 : (m : ℝ) * (Real.log k / m) = Real.log k := by field_simp
  have h2 : 0 ≤ (m : ℝ) * (ε * Real.sqrt (Real.log k / m)) :=
    mul_nonneg hm'.le (mul_nonneg hε hs0)
  nlinarith [h1, h2, hs]
