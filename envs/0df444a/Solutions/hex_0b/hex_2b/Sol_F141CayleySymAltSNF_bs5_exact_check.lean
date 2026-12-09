-- Prove2me | solution 1 for F141CayleySymAltSNF.bs5_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:20:17.305767+00:00
-- url     : https://prove2.me/submissions/a34f19d2-be0d-4a6b-876d-fae8a2a521e1

theorem solution :
    (5 * (5 - 1) : Int) / 2 = 10 ∧
    (2 + 8 + 1 + 109 : Int) = 120 ∧
    (5 * 4 : Int) = 20 := by decide
