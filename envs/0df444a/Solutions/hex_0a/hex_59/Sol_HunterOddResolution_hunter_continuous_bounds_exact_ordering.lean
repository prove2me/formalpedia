-- Prove2me | solution 1 for HunterOddResolution.hunter_continuous_bounds_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:53:40.359647+00:00
-- url     : https://prove2.me/submissions/af5495b3-6d2f-4105-a17f-4e80b3d4a028

theorem solution :
    (5 : Int) * 4 < 1 * 24 ∧
    3 * 24 < 5 * 16 ∧
    7 * 16 < 3 * 40 ∧
    1 * 40 < 7 * 6 ∧
    9 * 6 < 1 * 56 ∧
    5 * 56 < 9 * 32 := by
  decide
