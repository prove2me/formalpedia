-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_newton_12_e4_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:49:26.919692+00:00
-- url     : https://prove2.me/submissions/af709325-fac3-4ead-a8fd-c4e76d7c9f9f

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_44.hex_d8.Thm_SphericalTomaszewskiAll24_sum_list_nonneg
import Theorems.hex_c2.hex_3f.Thm_SphericalTomaszewskiAll24_thm1_newton_e3_bound
import Theorems.hex_45.hex_e8.Thm_SphericalTomaszewskiAll24_thm1_newton_e4_bound

open SphericalTomaszewskiAll24

theorem solution (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    12 * elemSym4 xs ≤ xs.sum * xs.sum * elemSym2 xs := by
  have h4 := thm1_newton_e4_bound xs h
  have h3 := thm1_newton_e3_bound xs h
  have hsum := sum_list_nonneg xs h
  have hmul : xs.sum * (3 * elemSym3 xs) ≤ xs.sum * (xs.sum * elemSym2 xs) :=
    Int.mul_le_mul_of_nonneg_left h3 hsum
  have ha1 : xs.sum * (3 * elemSym3 xs) = 3 * (xs.sum * elemSym3 xs) := by
    rw [← Int.mul_assoc, Int.mul_comm xs.sum 3, Int.mul_assoc]
  have ha2 : xs.sum * (xs.sum * elemSym2 xs) = xs.sum * xs.sum * elemSym2 xs :=
    (Int.mul_assoc _ _ _).symm
  omega
