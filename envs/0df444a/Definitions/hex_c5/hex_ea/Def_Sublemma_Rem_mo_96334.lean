-- Prove2me | Definitions.hex_c5.hex_ea.Def_Sublemma_Rem_mo_96334
-- name    : Sublemma_Rem_mo_96334
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:34.629916+00:00
-- url     : https://prove2.me/theorems/c5ea9263-7587-56df-9d4c-213a54ea3713
-- title:
--   Helpers for mo:96334
-- statement:
--   Lean definitions for Counting Egyptian fractions with bounded denominators (OEIS A020473).
--
--   Source: https://mathoverflow.net/questions/96334
-- source:
--   https://mathoverflow.net/questions/96334

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Number of partitions of `1` into reciprocals of positive integers `≤ n`. -/
def egyptCount (n : ℕ) : ℕ :=
  ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
    (fun b : Fin n → ℕ => ∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1) = 1)).card

end Problem


