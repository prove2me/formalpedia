-- Prove2me | solution 2 for CovariantQECGeometry.int_mul_abs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:53:00.516117+00:00
-- url     : https://prove2.me/submissions/32ed186f-bc2f-46fa-9333-bfef469795b2

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution (M a b : Int) (ha1 : -M ≤ a) (ha2 : a ≤ M) :
    -(M * intAbs b) ≤ a * b ∧ a * b ≤ M * intAbs b := by
  unfold intAbs
  by_cases hb : 0 ≤ b
  · simp [hb]
    constructor
    · have h1 : 0 ≤ (a + M) * b := Int.mul_nonneg (by omega) hb
      grind
    · have h2 : 0 ≤ (M - a) * b := Int.mul_nonneg (by omega) hb
      grind
  · simp [hb]
    have hnb : 0 ≤ -b := by omega
    constructor
    · have h1 : 0 ≤ (M - a) * (-b) := Int.mul_nonneg (by omega) hnb
      grind
    · have h2 : 0 ≤ (a + M) * (-b) := Int.mul_nonneg (by omega) hnb
      grind
