-- Prove2me | solution 1 for XerothNullConeClock.jt_capped_clock_strictMonoOn
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:27:27.300405+00:00
-- url     : https://prove2.me/submissions/d00efd81-363d-409e-9958-09ad297c4a66

import Mathlib

theorem solution (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε) (hε1 : ε < 1) :
    StrictMonoOn (fun w : ℝ =>
      let x := w / (2 * L)
      L * ((Real.sinh x - Real.sinh (ε * x)) / Real.cosh (ε * x)))
      (Set.Ici 0) := by
  have expand (x : ℝ) :
      (Real.sinh x - Real.sinh (ε*x)) / Real.cosh (ε*x) =
      Real.sinh ((1-ε)*x) +
      (Real.cosh ((1-ε)*x)-1) * (Real.sinh (ε*x)/Real.cosh (ε*x)) := by
    have h : x = (1-ε)*x + ε*x := by ring
    conv_lhs => arg 1; arg 1; arg 1; rw [h]
    rw [Real.sinh_add]
    field_simp [ne_of_gt (Real.cosh_pos (ε*x))]
    <;> ring
  have monoRatio {u v : ℝ} (huv : u ≤ v) :
      Real.sinh u / Real.cosh u ≤ Real.sinh v / Real.cosh v := by
    apply (div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)).2
    have h := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr huv)
    rw [Real.sinh_sub] at h
    linarith
  intro a ha b hb hab
  let x := a / (2 * L)
  let y := b / (2 * L)
  have hx : 0 ≤ x := div_nonneg ha (by positivity)
  have hxy : x < y := div_lt_div_of_pos_right hab (by positivity)
  have hd : (1-ε)*x < (1-ε)*y := mul_lt_mul_of_pos_left hxy (by linarith)
  have hcos : Real.cosh ((1-ε)*x) ≤ Real.cosh ((1-ε)*y) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg (by linarith) hx),
      abs_of_nonneg (mul_nonneg (by linarith) (hx.trans hxy.le))]
    exact hd.le
  change L * ((Real.sinh x - Real.sinh (ε*x)) / Real.cosh (ε*x)) <
    L * ((Real.sinh y - Real.sinh (ε*y)) / Real.cosh (ε*y))
  rw [expand x, expand y]
  apply mul_lt_mul_of_pos_left _ hL
  apply add_lt_add_of_lt_of_le (Real.sinh_lt_sinh.mpr hd)
  exact mul_le_mul (sub_le_sub_right hcos 1)
    (monoRatio (mul_le_mul_of_nonneg_left hxy.le hε.le))
    (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hε.le hx)) (Real.cosh_pos _).le)
    (sub_nonneg.mpr (Real.one_le_cosh _))

#print axioms solution
