-- Prove2me | solution 1 for FiniteFreeOttoVillani.strong_convexity_talagrand_equality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:58:04.766061+00:00
-- url     : https://prove2.me/submissions/b794d2f0-b930-4b8b-96e3-e7d65e6ae456

theorem solution (kappa w : Int) (hk : 0 < kappa)
    (hz : kappa * (w * w) = 0) : w = 0 := by
  rcases Int.mul_eq_zero.mp hz with h | h
  · omega
  · rcases Int.mul_eq_zero.mp h with hw | hw <;> exact hw
