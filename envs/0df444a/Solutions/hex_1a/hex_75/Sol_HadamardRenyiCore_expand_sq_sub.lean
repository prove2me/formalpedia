-- Prove2me | solution 1 for HadamardRenyiCore.expand_sq_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:59:01.45555+00:00
-- url     : https://prove2.me/submissions/a07c1c62-5f40-4f72-b633-084caaacf3f0

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by ring
