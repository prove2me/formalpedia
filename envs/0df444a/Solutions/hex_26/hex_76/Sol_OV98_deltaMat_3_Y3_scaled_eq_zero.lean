-- Prove2me | solution 1 for OV98.deltaMat_3_Y3_scaled_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:54:15.641097+00:00
-- url     : https://prove2.me/submissions/567494da-07bc-44b8-a572-67faeb4e3e49

import Definitions.hex_4e.hex_a8.Def_OV98KostkaObstructionNonAsymptoticFock_86CB15

open OV98

theorem solution :
    detMat 3 (sym3 2 2 2 (-1) (-1) (-1)) = 0 ∧
    permMat 3 (sym3 2 2 2 (-1) (-1) (-1)) = 12 ∧
    deltaMat 3 (sym3 2 2 2 (-1) (-1) (-1)) = 0 := by
  decide
