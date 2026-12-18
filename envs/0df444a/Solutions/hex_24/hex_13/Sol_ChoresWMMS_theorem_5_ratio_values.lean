-- Prove2me | solution 1 for ChoresWMMS.theorem_5_ratio_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:29:37.071751+00:00
-- url     : https://prove2.me/submissions/e469b65c-a907-4928-b77e-8624a96f682c

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace ChoresWMMS.T5R

lemma sq_sqrt' (n : ℝ) (hn : 1 ≤ n) : Real.sqrt (5 * n ^ 2 - 4 * n) ^ 2 = 5 * n ^ 2 - 4 * n :=
  Real.sq_sqrt (by nlinarith)

end ChoresWMMS.T5R

open ChoresWMMS.T5R in
theorem solution :
    (∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * (((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) ^ 2 =
        (n : ℝ) * (((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) + ((n : ℝ) - 1)) ∧
    ((2 : ℝ) + Real.sqrt (5 * 2 ^ 2 - 4 * 2)) / (2 * 2) = (1 + Real.sqrt 3) / 2 ∧
    (1.366 : ℝ) < (1 + Real.sqrt 3) / 2 ∧ (1 + Real.sqrt 3) / 2 < 1.367 ∧
    (1.457 : ℝ) < ((3 : ℝ) + Real.sqrt (5 * 3 ^ 2 - 4 * 3)) / (2 * 3) ∧
    ((3 : ℝ) + Real.sqrt (5 * 3 ^ 2 - 4 * 3)) / (2 * 3) < 1.458 ∧
    ((4 : ℝ) + Real.sqrt (5 * 4 ^ 2 - 4 * 4)) / (2 * 4) = 3 / 2 ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n)) / (2 * n)) atTop
      (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := sq_sqrt' n hn'
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    generalize Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n) = t at hs ⊢
    field_simp
    linear_combination hs
  · have h12 : Real.sqrt (5 * 2 ^ 2 - 4 * 2) = 2 * Real.sqrt 3 := by
      rw [show (5 * 2 ^ 2 - 4 * 2 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h12]; ring
  · have : (1.732 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt 3 < 1.734 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : (5.742 : ℝ) < Real.sqrt (5 * 3 ^ 2 - 4 * 3) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt (5 * 3 ^ 2 - 4 * 3) < 5.748 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : Real.sqrt (5 * 4 ^ 2 - 4 * 4) = 8 := by
      rw [show (5 * 4 ^ 2 - 4 * 4 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  · have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 2 + Real.sqrt (5 - 4 / (n : ℝ)) / 2) atTop
        (𝓝 ((1 + Real.sqrt 5) / 2)) := by
      have h1 : Tendsto (fun n : ℕ => (5 : ℝ) - 4 / (n : ℝ)) atTop (𝓝 (5 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 4)
      rw [sub_zero] at h1
      have h2 := (Real.continuous_sqrt.tendsto 5).comp h1
      have h3 := (tendsto_const_nhds (x := (1 : ℝ) / 2)).add (h2.div_const 2)
      rw [show (1 + Real.sqrt 5) / 2 = 1 / 2 + Real.sqrt 5 / 2 by ring]
      exact h3
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hrw : Real.sqrt (5 * (n : ℝ) ^ 2 - 4 * n) = n * Real.sqrt (5 - 4 / (n : ℝ)) := by
      rw [show (5 * (n : ℝ) ^ 2 - 4 * n) = (n : ℝ) ^ 2 * (5 - 4 / n) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hn0.le]
    rw [hrw]
    field_simp
