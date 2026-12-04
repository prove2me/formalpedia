-- Prove2me | solution 2 for LefebvreLemmas.alg_int_poly_odd_values_no_int_root
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:27.402336+00:00
-- url     : https://prove2.me/submissions/e278045c-e48c-4a1b-bb3b-0e575e5c31f5

import Mathlib

set_option autoImplicit false

theorem solution (p : Polynomial ℤ) (h0 : Odd (p.eval 0)) (h1 : Odd (p.eval 1)) (n : ℤ) :
    p.eval n ≠ 0 := by
  intro hn
  rcases Int.even_or_odd n with he | ho
  · have hd : n - 0 ∣ p.eval n - p.eval 0 := Polynomial.sub_dvd_eval_sub n 0 p
    have h2 : (2 : ℤ) ∣ p.eval n - p.eval 0 :=
      (even_iff_two_dvd.mp he).trans (by simpa using hd)
    rw [hn, zero_sub, dvd_neg] at h2
    exact (Int.not_even_iff_odd.mpr h0) (even_iff_two_dvd.mpr h2)
  · have hd : n - 1 ∣ p.eval n - p.eval 1 := Polynomial.sub_dvd_eval_sub n 1 p
    have he : Even (n - 1) := by
      rcases ho with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have h2 : (2 : ℤ) ∣ p.eval n - p.eval 1 := (even_iff_two_dvd.mp he).trans hd
    rw [hn, zero_sub, dvd_neg] at h2
    exact (Int.not_even_iff_odd.mpr h1) (even_iff_two_dvd.mpr h2)
