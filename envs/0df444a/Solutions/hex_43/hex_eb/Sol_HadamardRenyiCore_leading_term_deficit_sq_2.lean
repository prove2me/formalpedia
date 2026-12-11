-- Prove2me | solution 2 for HadamardRenyiCore.leading_term_deficit_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:00:56.023576+00:00
-- url     : https://prove2.me/submissions/ed6c3248-40ee-49e2-b5a6-866779ec4694

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    ((s * s) * (x * x) - 2 * (s * x * y) + 1) - (s * s) * (1 - y * y) * (x * x) =
      (s * x * y - 1) * (s * x * y - 1) := by grind
