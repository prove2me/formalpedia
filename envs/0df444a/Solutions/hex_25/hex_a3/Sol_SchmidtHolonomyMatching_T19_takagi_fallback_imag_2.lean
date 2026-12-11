-- Prove2me | solution 2 for SchmidtHolonomyMatching.T19_takagi_fallback_imag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:36:47.193426+00:00
-- url     : https://prove2.me/submissions/61b16786-0c56-4120-b681-4f14f5322b23

theorem solution (a v : Int) (hav : a * v = -v) :
    -(a * v) = v := by
  rw [hav, Int.neg_neg]
