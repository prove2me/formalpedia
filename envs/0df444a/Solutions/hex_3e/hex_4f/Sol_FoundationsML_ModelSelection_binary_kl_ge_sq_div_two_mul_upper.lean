-- Prove2me | solution 1 for FoundationsML.ModelSelection.binary_kl_ge_sq_div_two_mul_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:40:34.953695+00:00
-- url     : https://prove2.me/submissions/8658a8d4-375f-4c20-b64c-7e810afb4d08

import Mathlib

open Real

theorem solution (p q : ℝ) (hp : 0 < p) (hpq : p ≤ q) (hq1 : q < 1) :
    (q - p) ^ 2 / (2 * q) ≤
      q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set f : ℝ → ℝ := fun x => x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) -
    (x - p) ^ 2 / (2 * x) with hf
  have hderiv : ∀ x, 0 < x → x < 1 →
      HasDerivAt f (Real.log (x / p) - Real.log ((1 - x) / (1 - p)) -
        (x - p) * (x + p) / (2 * x ^ 2)) x := by
    intro x hx0 hx1
    have h1x : (1 - x) ≠ 0 := by linarith
    have hl1 : HasDerivAt (fun y : ℝ => Real.log (y / p)) ((1 / p) / (x / p)) x :=
      ((hasDerivAt_id x).div_const p).log (by positivity)
    have hl2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - p)))
        ((-1 / (1 - p)) / ((1 - x) / (1 - p))) x := by
      have := ((hasDerivAt_id x).const_sub 1).div_const (1 - p)
      have h' : (1 - x) / (1 - p) ≠ 0 := div_ne_zero h1x (by linarith)
      exact (this.log h').congr_deriv (by simp)
    have hA := (hasDerivAt_id x).mul hl1
    have hB := ((hasDerivAt_id x).const_sub 1).mul hl2
    have hC := (((hasDerivAt_id x).sub_const p).pow 2).div ((hasDerivAt_id x).const_mul 2)
      (by positivity)
    have := (hA.add hB).sub hC
    refine this.congr_deriv ?_
    have hp1' : (1 - p) ≠ 0 := by
      intro h0; have : p = 1 := by linarith
      linarith
    simp only [id, Pi.pow_apply]
    norm_num
    field_simp
    ring
  have hp1 : p < 1 := lt_of_le_of_lt hpq hq1
  have hmono : MonotoneOn f (Set.Icc p q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p q)
    · intro x hx
      exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hx1 : x < 1 := by linarith [hx.2]
      rw [(hderiv x hx0 hx1).deriv]
      have e1 : 1 - p / x ≤ Real.log (x / p) := by
        have := Real.log_le_sub_one_of_pos (show 0 < p / x by positivity)
        rw [Real.log_div hp.ne' hx0.ne'] at this
        rw [Real.log_div hx0.ne' hp.ne']
        linarith
      have e2 : Real.log ((1 - x) / (1 - p)) ≤ 0 := by
        apply Real.log_nonpos (by apply div_nonneg <;> linarith)
        rw [div_le_one (by linarith)]
        linarith [hx.1]
      have e3 : 1 - p / x - (x - p) * (x + p) / (2 * x ^ 2) = (x - p) ^ 2 / (2 * x ^ 2) := by
        field_simp; ring
      have e4 : 0 ≤ (x - p) ^ 2 / (2 * x ^ 2) := by positivity
      linarith
  have := hmono (Set.left_mem_Icc.2 hpq) (Set.right_mem_Icc.2 hpq) hpq
  have hfp : f p = 0 := by
    simp only [hf]
    rw [div_self hp.ne', div_self (by linarith : (1 - p) ≠ 0)]
    simp
  rw [hfp] at this
  simp only [hf] at this
  linarith
