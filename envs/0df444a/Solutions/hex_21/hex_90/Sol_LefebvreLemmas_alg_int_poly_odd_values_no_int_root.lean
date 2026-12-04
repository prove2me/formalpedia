-- Prove2me | solution 1 for LefebvreLemmas.alg_int_poly_odd_values_no_int_root
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:13.767459+00:00
-- url     : https://prove2.me/submissions/db5b31e4-1e3a-4ec4-ac50-771e456ddf04

import Mathlib

set_option autoImplicit false
theorem solution (p : Polynomial ℤ) (h0 : Odd (p.eval 0)) (h1 : Odd (p.eval 1)) (n : ℤ) :
    p.eval n ≠ 0 := by
  intro hz
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  by_cases he : 2 ∣ n
  · have hd := Polynomial.sub_dvd_eval_sub n 0 p
    rw [sub_zero, hz] at hd
    have := he.trans hd
    omega
  · have he' : 2 ∣ n - 1 := by omega
    have hd := he'.trans (Polynomial.sub_dvd_eval_sub n 1 p)
    rw [hz] at hd
    omega
