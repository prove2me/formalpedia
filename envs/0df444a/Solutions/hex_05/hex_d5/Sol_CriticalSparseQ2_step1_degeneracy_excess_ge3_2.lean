-- Prove2me | solution 2 for CriticalSparseQ2.step1_degeneracy_excess_ge3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:08:15.49156+00:00
-- url     : https://prove2.me/submissions/29935c07-7b2d-4133-8b9d-808aa52d263b

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (delta t : Nat) (hd : 3 ≤ delta)
    (heuler : (delta - 2) * (delta + 1) + 4 ≤ 2 * t) :
    delta + 1 ≤ t := by
  have hquad : 2 * (delta + 1) ≤ (delta - 2) * (delta + 1) + 4 := by
    by_cases h3 : delta = 3
    · subst h3; decide
    · have h4 : 2 ≤ delta - 2 := by omega
      have hmul : 2 * (delta + 1) ≤ (delta - 2) * (delta + 1) := Nat.mul_le_mul_right (delta + 1) h4
      omega
  omega
