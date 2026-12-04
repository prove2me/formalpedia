-- Prove2me | solution 1 for LefebvreLemmas.alg_int_poly_no_three_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:26.740647+00:00
-- url     : https://prove2.me/submissions/65f3d57a-c1d9-4333-aa3c-28aa7140eeff

import Mathlib

set_option autoImplicit false

theorem solution (p : Polynomial ℤ) (a b c : ℤ) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : p.eval a = b) (h2 : p.eval b = c) : p.eval c ≠ a := by
  intro h3
  have d1 : a - b ∣ b - c := by
    have h := Polynomial.sub_dvd_eval_sub a b p; rwa [h1, h2] at h
  have d2 : b - c ∣ c - a := by
    have h := Polynomial.sub_dvd_eval_sub b c p; rwa [h2, h3] at h
  have d3 : c - a ∣ a - b := by
    have h := Polynomial.sub_dvd_eval_sub c a p; rwa [h3, h1] at h
  have n1 := Int.natAbs_le_of_dvd_ne_zero d1 (sub_ne_zero.mpr hbc)
  have n2 := Int.natAbs_le_of_dvd_ne_zero d2 (sub_ne_zero.mpr hca)
  have n3 := Int.natAbs_le_of_dvd_ne_zero d3 (sub_ne_zero.mpr hab)
  rcases Int.natAbs_eq (a - b) with e1 | e1 <;> rcases Int.natAbs_eq (b - c) with e2 | e2 <;>
    rcases Int.natAbs_eq (c - a) with e3 | e3 <;> omega
