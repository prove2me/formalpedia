-- Prove2me | solution 2 for F140GrassmannPolarSNF.w3_q43_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:49:51.363228+00:00
-- url     : https://prove2.me/submissions/2d03cb10-1526-4daf-b7ec-bd0b7a066f44

theorem solution :
    (3 + 1) * (3 * 3 + 1) = 40 ∧
    (3 * (3 - 1) * (3 - 1) : Int) / 2 = 6 ∧
    (3 * 3 + 1) * (3 + 1) * (3 + 1) = 160 := by decide
