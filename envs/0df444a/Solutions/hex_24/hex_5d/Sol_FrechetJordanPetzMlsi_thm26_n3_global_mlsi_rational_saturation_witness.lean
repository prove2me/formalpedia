-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm26_n3_global_mlsi_rational_saturation_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:39:02.046138+00:00
-- url     : https://prove2.me/submissions/e8e26956-1e07-4486-afab-03e548df4186

import Mathlib

theorem solution :
    (2 + 3 + 1 = (6 : Int)) /\ (3 * 2 = (6 : Int)) /\ ((3 : Int) > 2) /\ ((2 : Int) > 1) /\ ((1 : Int) > 0)  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
