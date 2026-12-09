-- Prove2me | solution 2 for DistanceKemeny.t_orthogonal_shift_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:10:54.972829+00:00
-- url     : https://prove2.me/submissions/6aa4ee05-25e7-44d1-af77-cb9147982bd2

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX
import Theorems.hex_9c.hex_7b.Thm_DistanceKemeny_sq_nonneg_int
import Theorems.hex_6f.hex_19.Thm_DistanceKemeny_t_weighted_shift_identity

open DistanceKemeny

theorem solution (c : Int) (xs : List (Int × Int))
    (horth : sumTY xs = 0) (ht : 0 ≤ sumT xs) :
    sumTY2 xs ≤ sumTShift2 c xs := by
  rw [t_weighted_shift_identity c xs, horth]
  have h0 : 2 * c * 0 = 0 := Int.mul_zero (2 * c)
  have hnn : 0 ≤ (c * c) * sumT xs := Int.mul_nonneg (sq_nonneg_int c) ht
  rw [h0]
  omega
