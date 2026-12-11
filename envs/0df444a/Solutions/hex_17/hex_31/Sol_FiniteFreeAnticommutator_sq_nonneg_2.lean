-- Prove2me | solution 2 for FiniteFreeAnticommutator.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:37:27.842855+00:00
-- url     : https://prove2.me/submissions/67af1a49-896a-4c58-9763-af69683cf2bd

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : x * x = (-x) * (-x) := by grind
    rw [heq]
    exact Int.mul_nonneg h' h'
