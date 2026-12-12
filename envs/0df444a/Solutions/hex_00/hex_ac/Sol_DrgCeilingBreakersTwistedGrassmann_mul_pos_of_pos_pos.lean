-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.mul_pos_of_pos_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:24:29.598959+00:00
-- url     : https://prove2.me/submissions/afbeb2d3-9ba0-4593-b3f8-bf349571bcfd

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := Int.mul_pos ha hb
