-- Prove2me | Definitions.hex_c0.hex_73.Def_OneAt
-- name    : OneAt
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-19T14:03:31.386144+00:00
-- url     : https://prove2.me/theorems/c073cdcc-8034-578a-ba5d-217052e5a292
-- title:
--   OneAt
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Definitions.hex_ce.hex_1e.Def_nextPosition
import Definitions.hex_02.hex_7f.Def_position
import Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
import Definitions.hex_a1.hex_5a.Def_bitLength
import Definitions.hex_43.hex_67.Def_bitOffset
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

def OneAt (s v i : ℕ) : Prop :=
  ∃ k : ℕ, k < bitLength v ∧ i = s + k ∧
    v.testBit (bitLength v - 1 - k) = true


