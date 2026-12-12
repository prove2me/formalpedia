-- Prove2me | solution 1 for NonTracialAsymmetricBsm.int_mul_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:17:33.850561+00:00
-- url     : https://prove2.me/submissions/ca88dbf4-2d4d-4207-9172-5c3e1b0cb9a5

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Int.mul_pos hx hy
