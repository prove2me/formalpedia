-- Prove2me | solution 1 for SqueezeSense.lemma_44
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-13T19:19:40.178273+00:00
-- url     : https://prove2.me/submissions/454d176d-308f-48c2-bc65-4fbc40ce2a77

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic

/-! Lemma 44. Split at r = 60z. In the large-r regime we allow the geometric
term 5/6 of the target bound, leaving 1/6 for the Gaussian tail. -/

private lemma l44_small (z t : ℝ) (hz : 1 ≤ z) (ht : t ≤ 60 * z) :
    Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * t / 30) := by
  have h12 : 12 ≤ Real.exp (5 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (x := 5 / 2) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hz' : z ≤ Real.exp (5 * (z ^ 2 - 1) / 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  have he : t ≤ 5 * Real.exp (5 * z ^ 2 / 2) := by
    rw [show 5 * z ^ 2 / 2 = 5 / 2 + 5 * (z ^ 2 - 1) / 2 by ring, Real.exp_add]
    linarith [mul_le_mul h12 hz' (by linarith) (Real.exp_pos _).le]
  have h := mul_le_mul_of_nonneg_left he (Real.exp_pos (-25 * z ^ 2)).le
  rw [mul_left_comm _ (5 : ℝ), ← Real.exp_add,
    show -25 * z ^ 2 + 5 * z ^ 2 / 2 = -45 * z ^ 2 / 2 by ring] at h
  exact Real.exp_le_exp.mpr (by linarith)

/-- For t ≥ 60, the quadratic prefactor is dominated by the exponential even
at the left endpoint. The square of the tangent line controls the rest. -/
private lemma l44_prefactor (z t : ℝ) (hz : 1 ≤ z) (ht : 60 * z ≤ t) :
    3 * z * t ≤ 5 / 6 * Real.exp (0.09 * t) := by
  have ht' : 60 ≤ t := by linarith
  have h6 : 6 ≤ Real.exp (1.8) := by
    have h := Real.sum_le_exp_of_nonneg (x := 1.8) (by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h216 : 216 ≤ Real.exp (5.4) := by
    rw [show (5.4 : ℝ) = ((3 : ℕ) : ℝ) * 1.8 by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h6 3)
  have hu : t / 60 ≤ Real.exp (0.045 * (t - 60)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hu2 := pow_le_pow_left₀ (by linarith : 0 ≤ t / 60) hu 2
  have hh := mul_le_mul h216 hu2 (sq_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    show 5.4 + ((2 : ℕ) : ℝ) * (0.045 * (t - 60)) = 0.09 * t by push_cast; ring] at hh
  nlinarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t by linarith)]

private lemma l44_geometric (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (hr : 60 * z ≤ r) :
    3 * z * r * (0.91 : ℝ) ^ r ≤ 5 / 6 * Real.exp (-0.002 * r) := by
  have h : 0.91 ≤ Real.exp (-0.092) := by
    rw [show (-0.092 : ℝ) = -0.046 + -0.046 by norm_num, Real.exp_add, ← sq]
    have h' := Real.add_one_le_exp (-0.046)
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h' 2)
  have he := mul_le_mul (l44_prefactor z r hz hr)
    (pow_le_pow_left₀ (by norm_num) h r) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul, mul_assoc (5 / 6 : ℝ), ← Real.exp_add,
    show 0.09 * (r : ℝ) + r * -0.092 = -0.002 * r by ring] at he
  exact he

private lemma l44_tail (t : ℝ) (ht : 60 ≤ t) :
    Real.exp (-t ^ 2 / 2) ≤ 1 / 6 * Real.exp (-0.002 * t) := by
  rw [← div_le_iff₀ (Real.exp_pos _), ← Real.exp_sub]
  refine (Real.exp_le_exp.mpr (show -t ^ 2 / 2 - -0.002 * t ≤ -5 by nlinarith)).trans ?_
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp 5]

theorem solution (z : ℝ) (hz : 1 ≤ z) (r : ℕ) (hr : 2 ≤ r) :
    min (Real.exp (-(1 / 6) * Real.exp (-45 * z ^ 2 / 2)))
      (3 * z * r * (0.91 : ℝ) ^ r + Real.exp (-(r : ℝ) ^ 2 / 2)) ≤
      Real.exp (-(Real.exp (-25 * z ^ 2)) * r / 30) := by
  rcases le_total (r : ℝ) (60 * z) with h | h
  · exact min_le_of_left_le (l44_small z r hz h)
  apply min_le_of_right_le
  have he : Real.exp (-25 * z ^ 2) ≤ 0.06 := by
    rw [neg_mul, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [Real.add_one_le_exp (25 * z ^ 2)]
  have hb := add_le_add (l44_geometric z hz r h) (l44_tail r (by linarith))
  refine hb.trans (le_trans (b := Real.exp (-0.002 * r)) (by linarith) ?_)
  apply Real.exp_le_exp.mpr
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  linarith [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ r by linarith)]
