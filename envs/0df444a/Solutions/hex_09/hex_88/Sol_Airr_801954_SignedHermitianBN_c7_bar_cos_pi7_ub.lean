-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.c7_bar_cos_pi7_ub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:07:14.720249+00:00
-- url     : https://prove2.me/submissions/f5fc006c-7113-4c30-9a58-a82f875a9524

theorem solution :
    0 < 8 * (9010 : Int) ^ 3 - 4 * 9010 ^ 2 * 10000 - 4 * 9010 * 10000 ^ 2 + 10000 ^ 3 := by decide
