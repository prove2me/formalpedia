-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm26_n3_global_mlsi_rational_saturation_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:42:05.232079+00:00
-- url     : https://prove2.me/submissions/38bc09b1-4c97-4d81-a7ad-2d05056c538f

theorem solution :
    (2 + 3 + 1 = (6 : Int)) /\ (3 * 2 = (6 : Int)) /\ ((3 : Int) > 2) /\ ((2 : Int) > 1) /\ ((1 : Int) > 0) := by
  decide
