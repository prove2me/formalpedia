-- Prove2me | Definitions.hex_8e.hex_f4.Def_Sublemma_Rem_oeis_a032908
-- name    : Sublemma_Rem_oeis_a032908
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:58:00.731503+00:00
-- url     : https://prove2.me/theorems/8ef4e90f-27c3-5722-98e1-5903ca1db700
-- title:
--   Helpers for oeis:a032908
-- statement:
--   Lean definitions for A032908 and A101265: all positive solutions of (a+b)*(a+b+1) == 0 (mod a*b).
--
--   Source: https://oeis.org/A032908
-- source:
--   https://oeis.org/A032908

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A101265 (offset 1): a(1) = 1, a(2) = 2, a(3) = 6, a(n) = 5*a(n-1) - 5*a(n-2) + a(n-3). -/
def A101265 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 6
  | (n + 4) => 5 * A101265 (n + 3) - 5 * A101265 (n + 2) + A101265 (n + 1)

/-- A032908 (offset 0): 2, 2, 3, 6, 14, 35, ..., a(n) = 4*a(n-1) - 4*a(n-2) + a(n-3). -/
def A032908 : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | (n + 3) => 4 * A032908 (n + 2) - 4 * A032908 (n + 1) + A032908 n

end Problem


