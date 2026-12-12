-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.int_pow2_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:06:11.897604+00:00
-- url     : https://prove2.me/submissions/1f4d48df-1bbe-492c-bfdb-008a5f0554ae

theorem solution (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
