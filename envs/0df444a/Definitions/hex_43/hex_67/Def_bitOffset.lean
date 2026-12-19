-- Prove2me | Definitions.hex_43.hex_67.Def_bitOffset
-- name    : bitOffset
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-19T14:03:07.11693+00:00
-- url     : https://prove2.me/theorems/43679274-f48e-54e8-bc87-a56ced641322
-- title:
--   bitOffset
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Definitions.hex_ce.hex_1e.Def_nextPosition
import Definitions.hex_02.hex_7f.Def_position
import Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
import Definitions.hex_a1.hex_5a.Def_bitLength
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

def bitOffset (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bitOffset a n + bitLength (a n)


