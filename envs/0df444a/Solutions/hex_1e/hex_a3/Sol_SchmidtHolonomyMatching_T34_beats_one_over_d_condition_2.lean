-- Prove2me | solution 2 for SchmidtHolonomyMatching.T34_beats_one_over_d_condition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:40:26.073921+00:00
-- url     : https://prove2.me/submissions/a6cd7358-6304-4bbb-a919-3ec3397d127b

theorem solution (p q d Delta : Int)
    (hcond : p * Delta < q * (d - 1)) :
    q + p * Delta < q * d := by
  rw [Int.mul_sub, Int.mul_one] at hcond
  omega
