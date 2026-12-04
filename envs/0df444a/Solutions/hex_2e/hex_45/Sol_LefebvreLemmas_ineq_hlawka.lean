-- Prove2me | solution 1 for LefebvreLemmas.ineq_hlawka
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:55:11.710634+00:00
-- url     : https://prove2.me/submissions/4a572ec5-3748-4548-a3ad-f69625bbcf04

import Mathlib
set_option autoImplicit false
universe u
theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  have scalar (a b c d p q r : ℝ) (hd : 0 ≤ d)
      (hp : p ≤ a + b) (hp' : p ≤ d + c)
      (hq : q ≤ b + c) (hq' : q ≤ d + a)
      (hr : r ≤ c + a) (hr' : r ≤ d + b)
      (hs : p^2 + q^2 + r^2 = a^2 + b^2 + c^2 + d^2) :
      p + q + r ≤ a + b + c + d := by
    have hprod : 0 ≤ (a + b + c + d) * ((a + b + c + d) - (p + q + r)) := calc
      0 ≤ (a + b - p) * (d + c - p) + (b + c - q) * (d + a - q) +
          (c + a - r) * (d + b - r) :=
        add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp'))
          (mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')))
          (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'))
      _ = _ := by linear_combination hs
    by_contra hbad
    push_neg at hbad
    have hpos : 0 < a + b + c + d := by linarith only [hp, hq, hr, hd, hbad]
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hpos (sub_neg.mpr hbad))
  have back (u v : E) : ‖u‖ ≤ ‖u + v‖ + ‖v‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (u + v) v
  exact scalar ‖x‖ ‖y‖ ‖z‖ ‖x+y+z‖ ‖x+y‖ ‖y+z‖ ‖z+x‖ (norm_nonneg (x+y+z))
    (norm_add_le x y) (back (x+y) z) (norm_add_le y z)
    (by simpa only [add_comm, add_left_comm, add_assoc] using back (y+z) x) (norm_add_le z x)
    (by simpa only [add_comm, add_left_comm, add_assoc] using back (z+x) y)
    (by simp only [norm_add_sq_real, inner_add_left, real_inner_comm x z] <;> ring)
