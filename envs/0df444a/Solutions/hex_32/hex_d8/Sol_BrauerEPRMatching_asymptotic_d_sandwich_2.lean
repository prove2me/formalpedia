-- Prove2me | solution 2 for BrauerEPRMatching.asymptotic_d_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:56:48.034644+00:00
-- url     : https://prove2.me/submissions/6f648943-7d4f-4ea9-83cf-2283451c543d

theorem solution (d W nu : Int) (hd : 1 ≤ d) (hW : nu ≤ W) :
    d * d * nu + (W - nu) ≤ d * (d * nu + (W - nu)) := by
  have hd1 : 0 ≤ d - 1 := by omega
  have hdiff : 0 ≤ W - nu := by omega
  have hmul : 0 ≤ (d - 1) * (W - nu) := Int.mul_nonneg hd1 hdiff
  rw [Int.sub_mul, Int.one_mul] at hmul
  rw [Int.mul_add, ← Int.mul_assoc d d nu]
  omega
