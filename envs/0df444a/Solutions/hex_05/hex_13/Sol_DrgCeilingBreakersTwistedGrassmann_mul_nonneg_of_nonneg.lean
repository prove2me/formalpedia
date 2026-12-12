-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.mul_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:25:43.647305+00:00
-- url     : https://prove2.me/submissions/688e2452-1803-4b40-81f7-f0a46194741b

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 := by
  exact Int.mul_nonneg ha hb
