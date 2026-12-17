-- Prove2me | Definitions.hex_ee.hex_42.Def_Sublemma_Rem_mo_234111
-- name    : Sublemma_Rem_mo_234111
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:01.135087+00:00
-- url     : https://prove2.me/theorems/ee426304-821d-5e22-a709-fa83a4e90fb9
-- title:
--   Helpers for mo:234111
-- statement:
--   Lean definitions for Eliminating a variable from a two-variable linear recurrence.
--
--   Source: https://mathoverflow.net/questions/234111
-- source:
--   https://mathoverflow.net/questions/234111

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Row n of the table, computed from row n - 1 (given as `p`) by the source recurrence. -/
def row (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 1
  | 1 => 2 * p 1 + 2 * p 2 - p 1 + p 0
  | k + 2 => 2 * row p (k + 1) + ((k : ℤ) + 3) * p (k + 3) - ((k : ℤ) + 2) * p (k + 2)
      - row p k + p (k + 1)

/-- The table a(n,k) of the source. -/
def a : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => row (a n) k

end Problem


