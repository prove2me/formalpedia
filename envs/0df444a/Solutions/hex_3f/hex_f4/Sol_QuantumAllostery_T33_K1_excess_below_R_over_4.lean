-- Prove2me | solution 1 for QuantumAllostery.T33_K1_excess_below_R_over_4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T03:15:41.799211+00:00
-- url     : https://prove2.me/submissions/570e035e-8947-4371-86ee-0b98a0880147


theorem solution (s1 s2 : Int) (h1 : 2 ≤ s1) (h2 : 2 ≤ s2) :
    4 < (s1 + s2) * (s1 + s2) := by
  have := Int.mul_le_mul (show (4:Int) ≤ s1 + s2 by omega) (show (4:Int) ≤ s1 + s2 by omega) (by decide) (by omega)
  omega
