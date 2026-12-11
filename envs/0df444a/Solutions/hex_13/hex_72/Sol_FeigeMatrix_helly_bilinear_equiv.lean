-- Prove2me | solution 1 for FeigeMatrix.helly_bilinear_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:26:54.015506+00:00
-- url     : https://prove2.me/submissions/79b382fb-8248-44f9-b665-caa64beaeaf2

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem solution (A B C D : Int) :
    D * (A + B) < B * (D + C) ↔ A * D < B * C := by
  rw [Int.mul_add D A B, Int.mul_add B D C]
  have hc1 : D * A = A * D := Int.mul_comm D A
  have hc2 : D * B = B * D := Int.mul_comm D B
  omega
