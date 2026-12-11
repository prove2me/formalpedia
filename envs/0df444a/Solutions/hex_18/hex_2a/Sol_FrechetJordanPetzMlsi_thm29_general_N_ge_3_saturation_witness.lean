-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm29_general_N_ge_3_saturation_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:40:24.920196+00:00
-- url     : https://prove2.me/submissions/f4291db5-127a-4457-a229-3612cd843d2e

import Mathlib

theorem solution (N : Int) :
    (2 + 3 + 1 + 2 * (N - 3) = 2 * N) /\ (N * 2 = 2 * N) /\ ((3 : Int) > 2) /\ ((2 : Int) > 1)  := by
  intros
  and_intros <;> first | decide | omega | ring | nlinarith
