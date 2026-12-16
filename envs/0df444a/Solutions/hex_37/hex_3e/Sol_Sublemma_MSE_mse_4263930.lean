-- Prove2me | solution 1 for Sublemma.MSE.mse_4263930
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:00.342489+00:00
-- url     : https://prove2.me/submissions/4ee04e52-21dc-45be-a12f-413f354b8427

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ (m t : ℤ) (r : ℕ) (ht : 0 < t) (hm : min ((2 : ℤ)^r) t < m ∧ m < max ((2 : ℤ)^r) t),
    m^2 - 2^r*t ≤ m*|2^r-t| - (m + min (2^r) t) := by
  intro m t r ht hm
  let a : ℤ := 2 ^ r
  have ha : 0 < a := by dsimp [a]; positivity
  rcases le_total a t with h | h
  · have hlo : a < m := by
      have hh := hm.1
      simpa [a, min_eq_left h] using hh
    have hhi : m < t := by
      have hh := hm.2
      simpa [a, max_eq_right h] using hh
    have hgap : 0 ≤ t - m - 1 := by omega
    have hsum : 0 ≤ m + a := by omega
    have hprod := mul_nonneg hsum hgap
    have hle : m ^ 2 - a * t ≤ m * (t - a) - (m + a) := by
      nlinarith
    simpa [a, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)] using hle
  · have hlo : t < m := by
      have hh := hm.1
      simpa [a, min_eq_right h] using hh
    have hhi : m < a := by
      have hh := hm.2
      simpa [a, max_eq_left h] using hh
    have hgap : 0 ≤ a - m - 1 := by omega
    have hsum : 0 ≤ m + t := by omega
    have hprod := mul_nonneg hsum hgap
    have hle : m ^ 2 - a * t ≤ m * (a - t) - (m + t) := by
      nlinarith
    simpa [a, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)] using hle
