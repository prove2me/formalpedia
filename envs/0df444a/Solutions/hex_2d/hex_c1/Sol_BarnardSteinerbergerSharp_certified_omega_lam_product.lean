-- Prove2me | solution 1 for BarnardSteinerbergerSharp.certified_omega_lam_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:53:31.907964+00:00
-- url     : https://prove2.me/submissions/664eca75-c19d-4fd4-b784-45e22071bd65

theorem solution :
    (26520190685 : Int) * 3770711952 < 10000000000 * 10000000000 ∧
    (10000000000 : Int) * 10000000000 < 26520190686 * 3770711953 := by decide
