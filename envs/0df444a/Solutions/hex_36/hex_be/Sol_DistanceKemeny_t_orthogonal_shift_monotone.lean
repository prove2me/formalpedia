-- Prove2me | solution 1 for DistanceKemeny.t_orthogonal_shift_monotone
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T03:10:42.723927+00:00
-- url     : https://prove2.me/submissions/a2b9329b-525c-4eef-991d-dd57c5cf343a

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny
theorem solution (c : Int) (xs : List (Int × Int))
    (horth : sumTY xs = 0) (ht : 0 ≤ sumT xs) :
    sumTY2 xs ≤ sumTShift2 c xs := by
  have key : ∀ ys : List (Int × Int), sumTShift2 c ys = sumTY2 ys - 2 * c * sumTY ys + (c * c) * sumT ys := by
    intro ys
    induction ys with
    | nil => simp [sumTShift2, sumTY2, sumTY, sumT]
    | cons p rest ih =>
      obtain ⟨t, y⟩ := p
      simp only [sumTShift2, sumTY2, sumTY, sumT]
      rw [ih]; grind
  have hc : 0 ≤ c * c * sumT xs := by
    rcases Int.le_total 0 c with h | h
    · exact Int.mul_nonneg (Int.mul_nonneg h h) ht
    · exact Int.mul_nonneg (Int.mul_nonneg_of_nonpos_of_nonpos h h) ht
  rw [key, horth]; omega
#print axioms solution
