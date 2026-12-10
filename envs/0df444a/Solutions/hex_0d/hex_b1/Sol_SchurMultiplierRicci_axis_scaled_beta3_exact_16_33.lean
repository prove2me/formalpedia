-- Prove2me | solution 1 for SchurMultiplierRicci.axis_scaled_beta3_exact_16_33
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:07:29.952997+00:00
-- url     : https://prove2.me/submissions/7c04cbf9-ab39-41ad-b000-a852b6a26655

theorem solution :
    (1 : Nat) + 16 + 16 = 33 ∧
    33 * 4 > 16 * 1 ∧
    16 * 2 < 33 * 1 := by
  decide
