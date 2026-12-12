-- Prove2me | solution 2 for CovariantQECGeometry.four_qubit_constant_weight_knill_laflamme
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:59:58.084067+00:00
-- url     : https://prove2.me/submissions/7752154c-cab8-4400-946a-78005fe22fb6

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem solution :
    ∀ (x y : Fin 2) (site : Fin 4) (b1 b2 : Fin 2),
      reducedEntry4 x y site b1 b2 = if (x == y && b1 == b2) then 1 else 0 := by
  decide
