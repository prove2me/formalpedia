-- Prove2me | solution 1 for CriticalSparseQ2.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:28:28.44277+00:00
-- url     : https://prove2.me/submissions/30484f04-b87c-48f7-b73f-ca39e1f70973

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open CriticalSparseQ2

theorem solution (a : Int) : 0 ≤ a * a := by
  exact mul_self_nonneg a
