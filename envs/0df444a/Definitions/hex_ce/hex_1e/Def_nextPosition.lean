-- Prove2me | Definitions.hex_ce.hex_1e.Def_nextPosition
-- name    : nextPosition
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-19T14:01:48.002495+00:00
-- url     : https://prove2.me/theorems/ce1e2bc8-77b7-55d5-8848-838266a3209d
-- title:
--   nextPosition
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

def nextPosition (x y : ℤ) : ℤ × ℤ :=
  if 0 < x ∧ -x < y ∧ y < x then (x, y - 1)
  else if y < 0 ∧ y < x ∧ x ≤ -y then (x - 1, y)
  else if x < 0 ∧ x ≤ y ∧ y < -x then (x, y + 1)
  else (x + 1, y)


