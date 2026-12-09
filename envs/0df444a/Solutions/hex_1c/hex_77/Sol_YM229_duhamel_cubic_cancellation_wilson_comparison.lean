-- Prove2me | solution 1 for YM229.duhamel_cubic_cancellation_wilson_comparison
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:17:55.262344+00:00
-- url     : https://prove2.me/submissions/9f92012a-8d0a-4583-a331-a42cb456ab4f

theorem solution :
    (3 * 2 * 6 = 36) ∧
    (2 * 1 * 8 = 16) ∧
    (16 * 3 = 48) ∧
    (24 * 24 * 2 = 1152) ∧
    (36 * 36 = 1296) ∧
    (1152 < 1296) := by
  decide
