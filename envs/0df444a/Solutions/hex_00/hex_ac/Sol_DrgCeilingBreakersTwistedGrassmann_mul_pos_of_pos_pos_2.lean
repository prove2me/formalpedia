-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.mul_pos_of_pos_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:26:42.263889+00:00
-- url     : https://prove2.me/submissions/31d70934-2099-4a51-b4f7-19f54dac83f7

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 :=
  Int.mul_pos ha hb
