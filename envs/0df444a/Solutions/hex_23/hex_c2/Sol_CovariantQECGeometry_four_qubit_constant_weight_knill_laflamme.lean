-- Prove2me | solution 1 for CovariantQECGeometry.four_qubit_constant_weight_knill_laflamme
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:56:15.249736+00:00
-- url     : https://prove2.me/submissions/525fa767-dfb0-4cdb-817b-1121446cc9be

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem solution :
    ∀ (x y : Fin 2) (site : Fin 4) (b1 b2 : Fin 2),
      reducedEntry4 x y site b1 b2 = if (x == y && b1 == b2) then 1 else 0 := by
  decide
