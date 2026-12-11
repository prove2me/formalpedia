-- Prove2me | solution 1 for ModPHammingCapacity.zwMul_scalar_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:21:46.435604+00:00
-- url     : https://prove2.me/submissions/ae04be37-82b4-4342-b4cd-22f0f5e58368

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (c : Int) (u v : Int × Int) :
    zwMul (c * u.1, c * u.2) v = (c * (zwMul u v).1, c * (zwMul u v).2) := by
  simp only [zwMul, Prod.mk.injEq]
  constructor <;> ring
