-- Prove2me | solution 3 for HadamardRenyiCore.leading_term_deficit_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:55.2531+00:00
-- url     : https://prove2.me/submissions/7611b76b-bfac-4c9c-9051-4ef672013c3a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s x y : Int) :
    ((s * s) * (x * x) - 2 * (s * x * y) + 1) - (s * s) * (1 - y * y) * (x * x) =
      (s * x * y - 1) * (s * x * y - 1) := by ring
