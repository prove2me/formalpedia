-- Prove2me | solution 1 for XYSort.rounding
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:59.56011+00:00
-- url     : https://prove2.me/submissions/b422398a-7481-4a1e-aea0-7b536b6c3088

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

namespace XYSort
theorem _root_.solution {m q : ℕ} (F : Fin m → Fin q → ℝ) (z : Fin q → ℝ)
    (u : Fin q → ℤ) (R : ℝ) (hR : 2 ≤ R) (hq : (q : ℝ) ≤ R)
    (hF : ∀ i j, |F i j| ≤ R) (hu : ∀ j, |(u j : ℝ) - R^10 * z j| ≤ 1)
    (i : Fin m) (hi : 1 / (2*R^6) ≤ ∑ j, F i j * z j) :
    1 ≤ ∑ j, F i j * (u j : ℝ) := by
  have hpos : 0 < R := by linarith
  have hh : 4 ≤ R^2 := by nlinarith
  have he (j : Fin q) : R^10 * (F i j * z j) - F i j * (u j : ℝ) ≤ R := by
    have hn := (abs_le.mp (show |F i j * ((u j : ℝ) - R^10 * z j)| ≤ R from by
      rw [abs_mul]
      exact (mul_le_mul (hF i j) (hu j) (abs_nonneg _) hpos.le).trans (by simp))).1
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hl : R^4 / 2 ≤ R^10 * ∑ j, F i j * z j := by
    calc
      _ = R^10 * (1 / (2*R^6)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hqr := mul_le_mul_of_nonneg_right hq hpos.le
  nlinarith [sq_nonneg (R^2 - 2)]
end XYSort
