-- Prove2me | solution 1 for KilledVonMisesBridge.rat_add_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:05:36.430714+00:00
-- url     : https://prove2.me/submissions/41e49ced-fc7f-4885-9ac9-5800cda9c63e

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  grind
