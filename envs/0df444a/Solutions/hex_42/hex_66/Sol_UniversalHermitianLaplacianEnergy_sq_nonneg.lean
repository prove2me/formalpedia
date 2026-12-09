-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:49:43.630429+00:00
-- url     : https://prove2.me/submissions/6f3efbf2-561f-4394-99f1-16cfff8bd099

theorem solution (z : Int) : 0 <= z * z := by
  cases Int.le_total 0 z with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 <= -z := by omega
    have hp : 0 <= (-z) * (-z) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hp
    exact hp
