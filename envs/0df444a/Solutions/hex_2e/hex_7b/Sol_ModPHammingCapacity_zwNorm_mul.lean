-- Prove2me | solution 1 for ModPHammingCapacity.zwNorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:17:36.002353+00:00
-- url     : https://prove2.me/submissions/8aa8836b-4304-4a18-8db1-853635e549f4

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (u v : Int × Int) :
    zwNorm (zwMul u v) = zwNorm u * zwNorm v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  simp only [zwNorm, zwMul]; ring
