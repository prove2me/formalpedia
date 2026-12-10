-- Prove2me | solution 1 for F138AffinePlaneBIBDSNF.distance_det_q3_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:32:00.448697+00:00
-- url     : https://prove2.me/submissions/4f439049-c467-47b3-8a60-d9aa2763fa7f

theorem solution :
    -(3 + 1 : Int) * (5 * 27 - 16 * 9 + 20 * 3 - 8) * (2 ^ 19) * ((3 - 2 : Int) ^ 11)
    = -90177536 := by decide
