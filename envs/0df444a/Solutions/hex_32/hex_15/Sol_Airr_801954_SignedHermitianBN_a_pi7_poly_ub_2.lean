-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.a_pi7_poly_ub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:08:50.679343+00:00
-- url     : https://prove2.me/submissions/d45befe3-0b0d-4143-bbcf-63caa076024d

theorem solution :
    0 < (18020 : Int) ^ 3 - 18020 ^ 2 * 10000 - 2 * 18020 * 10000 ^ 2 + 10000 ^ 3 := by decide
