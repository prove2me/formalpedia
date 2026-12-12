-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.int_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:03:21.096512+00:00
-- url     : https://prove2.me/submissions/eebc1871-1083-4218-a4fd-226203969f4a

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  ring
