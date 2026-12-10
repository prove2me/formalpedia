-- Prove2me | solution 1 for SchurMultiplierRicci.triangle_equilateral_exact_5_6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:04:46.885193+00:00
-- url     : https://prove2.me/submissions/15ee6d47-a3ca-48f0-ae0b-5eeab4115da2

theorem solution :
    (2 * 2 + 1 * 1 : Int) * 6 = 5 * (2 * (2 + 1)) ∧
    5 * 2 < 3 * 6 := by
  decide
