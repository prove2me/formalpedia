-- Prove2me | solution 1 for CartanSymmetricSpaceSync.chss_exceptional_dim_budgets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:38:24.640529+00:00
-- url     : https://prove2.me/submissions/3c1f9caa-5c5b-40aa-a518-cdf833d225e6

theorem solution :
    (2 + 6 * 2 * 1 / 2 + 4 * 2 = 16 ∧ 78 - 46 = 2 * 16 ∧ 46 - (2 + 12 + 16) = 16) ∧
    (3 + 8 * 3 * 2 / 2 + 0 * 3 = 27 ∧ 133 - 79 = 2 * 27 ∧ 79 - (3 + 48 + 0) = 28) := by
  decide
