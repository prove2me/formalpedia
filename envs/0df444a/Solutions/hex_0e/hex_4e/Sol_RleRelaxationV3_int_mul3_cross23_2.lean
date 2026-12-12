-- Prove2me | solution 2 for RleRelaxationV3.int_mul3_cross23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:03:52.168455+00:00
-- url     : https://prove2.me/submissions/4491d044-e3d0-4648-a32f-b1323991ea2d

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a2 a3 d1 d2 d3 : Int) :
    (a2 * d1 * d3) * (a3 * d1 * d2) = a2 * a3 * d2 * d3 * (d1 * d1) := by grind
