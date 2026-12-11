-- Prove2me | solution 2 for QuantumAllostery.T33_K1_excess_below_R_over_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:21:10.548343+00:00
-- url     : https://prove2.me/submissions/426234da-6c4b-40fa-ae51-a19e30dc11db

theorem solution (s1 s2 : Int) (h1 : 2 ≤ s1) (h2 : 2 ≤ s2) :
    4 < (s1 + s2) * (s1 + s2) := by
  have hs : 4 ≤ s1 + s2 := by omega
  have hmul := Int.mul_le_mul hs hs (by omega) (by omega)
  omega
