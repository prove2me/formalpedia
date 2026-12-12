-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.mul_nonneg_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:26:58.78885+00:00
-- url     : https://prove2.me/submissions/d5120e88-acf6-419f-95f8-e07c195ed464

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution {a b : Int} (ha : a ≥ 0) (hb : b ≥ 0) : a * b ≥ 0 :=
  Int.mul_nonneg ha hb
