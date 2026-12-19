-- Prove2me | Definitions.hex_6f.hex_f6.Def_Eligible
-- name    : Eligible
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-19T14:03:50.579601+00:00
-- url     : https://prove2.me/theorems/6ff6b091-c0ec-58a9-8bdc-05f5ea12a882
-- title:
--   Eligible
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Definitions.hex_ce.hex_1e.Def_nextPosition
import Definitions.hex_02.hex_7f.Def_position
import Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
import Definitions.hex_a1.hex_5a.Def_bitLength
import Definitions.hex_43.hex_67.Def_bitOffset
import Definitions.hex_c0.hex_73.Def_OneAt
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

def Eligible (a : ℕ → ℕ) (n v : ℕ) : Prop :=
  let start := bitOffset a n
  let ones : Set ℕ := {i |
    (∃ j : ℕ, j < n ∧ OneAt (bitOffset a j) (a j) i) ∨
      OneAt start v i}
  0 < v ∧ (∀ j < n, a j ≠ v) ∧
    ∀ i ∈ ones, ∀ j ∈ ones, ¬ DiagonallyAdjacent (position i) (position j)


