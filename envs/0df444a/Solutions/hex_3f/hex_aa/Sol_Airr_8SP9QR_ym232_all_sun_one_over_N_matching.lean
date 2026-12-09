-- Prove2me | solution 1 for Airr_8SP9QR.ym232_all_sun_one_over_N_matching
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:53:15.134402+00:00
-- url     : https://prove2.me/submissions/9a5e4879-5792-41f8-b86b-a9ca841c2480

theorem solution :
    (11 - 8 = 3 ∧ 11 - 8 * 1 = 3 ∧ 2 * 64 = 128) ∧
    (8 * 2 = 16 ∧ 64 * 2 = 128 ∧ 11 * 1 - 8 * 1 = 3) ∧
    (8 * 3 = 24 ∧ 64 * 3 = 192 ∧ 11 * 3 - 8 * 3 = 9) ∧
    (8 * 4 = 32 ∧ 64 * 4 = 256 ∧ 11 * 4 - 8 * 4 = 12) ∧
    (8 * 6 = 48 ∧ 64 * 6 = 384 ∧ 11 * 6 - 8 * 6 = 18) := by
  decide
