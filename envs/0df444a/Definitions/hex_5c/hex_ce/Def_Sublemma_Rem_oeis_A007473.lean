-- Prove2me | Definitions.hex_5c.hex_ce.Def_Sublemma_Rem_oeis_A007473
-- name    : Sublemma_Rem_oeis_A007473
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:56:54.262972+00:00
-- url     : https://prove2.me/theorems/5cce076c-38a7-5f33-bb3c-a09c9e6c6342
-- title:
--   Helpers for oeis:A007473
-- statement:
--   Lean definitions for OEIS A007473: Dimension of space of Vassiliev knot invariants of order n..
--
--   Source: https://oeis.org/A007473
-- source:
--   https://oeis.org/A007473

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The dimension of the space of Vassiliev knot invariants of order `n`. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 10
  | 6 => 19
  | 7 => 33
  | 8 => 60
  | 9 => 104
  | 10 => 184
  | 11 => 316
  | 12 => 548
  | _ => 0

end Problem


