-- Prove2me | solution 1 for SchmidtHolonomyMatching.T17_odd_dim_non_minus_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:36:24.675905+00:00
-- url     : https://prove2.me/submissions/ae6a0e26-5ce1-434b-8842-21c6ade13fc1

theorem solution (k m : Int) (hm : 2 * m ≤ 2 * k + 1) :
    2 * m < 2 * k + 1 := by
  omega
