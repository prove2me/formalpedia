-- Prove2me | Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
-- name    : DiagonallyAdjacent
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-19T14:02:21.22571+00:00
-- url     : https://prove2.me/theorems/ff712af5-c1f3-5a52-894b-af994351e48c
-- title:
--   DiagonallyAdjacent
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Definitions.hex_ce.hex_1e.Def_nextPosition
import Definitions.hex_02.hex_7f.Def_position
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

def DiagonallyAdjacent (u v : ℤ × ℤ) : Prop :=
  let dx := (u.1 - v.1).natAbs
  let dy := (u.2 - v.2).natAbs
  dx = 1 ∧ dy = 1


