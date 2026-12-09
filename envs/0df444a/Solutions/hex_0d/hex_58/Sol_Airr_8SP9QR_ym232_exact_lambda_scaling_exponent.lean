-- Prove2me | solution 1 for Airr_8SP9QR.ym232_exact_lambda_scaling_exponent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:53:26.715061+00:00
-- url     : https://prove2.me/submissions/29da684c-d8b9-4341-9bf7-7e7a95e7f180

theorem solution :
    (24 * 3 = 72 ∧ 11 * 64 = 704 ∧ 72 = 8 * 9 ∧ 704 = 8 * 88) ∧
    (88 * 4 = 352 ∧ 88 * 9 = 792 ∧ 88 * 16 = 1408 ∧ 88 * 36 = 3168) ∧
    (9 * 9 - 9 * 4 = 45 ∧ 5 * 9 = 45) := by
  decide
