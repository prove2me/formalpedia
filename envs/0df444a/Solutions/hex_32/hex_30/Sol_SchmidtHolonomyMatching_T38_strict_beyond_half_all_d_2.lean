-- Prove2me | solution 2 for SchmidtHolonomyMatching.T38_strict_beyond_half_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:41:11.44262+00:00
-- url     : https://prove2.me/submissions/e852c712-7a09-4f64-aa95-d43f31239756

theorem solution (d : Int) (_hd : 2 ≤ d) :
    2 * d > 2 * d - 1 := by
  omega
