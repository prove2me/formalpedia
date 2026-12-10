-- Prove2me | solution 1 for MitoUscDressedThermoCert.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:34:55.679669+00:00
-- url     : https://prove2.me/submissions/1c26cb3b-e18b-4088-a4fe-c761c19ab40a

theorem solution (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -x := by omega
    have hm := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hm
    exact hm
