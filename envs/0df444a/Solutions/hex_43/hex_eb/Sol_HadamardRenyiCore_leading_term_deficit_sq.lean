-- Prove2me | solution 1 for HadamardRenyiCore.leading_term_deficit_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:53:42.001086+00:00
-- url     : https://prove2.me/submissions/6950b816-1d1a-44fe-85f9-43a22c10f273

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    ((s * s) * (x * x) - 2 * (s * x * y) + 1) - (s * s) * (1 - y * y) * (x * x) =
      (s * x * y - 1) * (s * x * y - 1) := by ring
