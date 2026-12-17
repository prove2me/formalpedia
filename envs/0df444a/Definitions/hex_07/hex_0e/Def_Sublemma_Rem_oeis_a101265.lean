-- Prove2me | Definitions.hex_07.hex_0e.Def_Sublemma_Rem_oeis_a101265
-- name    : Sublemma_Rem_oeis_a101265
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:30.326187+00:00
-- url     : https://prove2.me/theorems/070ede2d-5520-55fb-ba00-f8b48ae88d91
-- title:
--   Helpers for oeis:a101265
-- statement:
--   Lean definitions for A101265 and A032908: all positive solutions of (a+b)*(a+b+1) == 0 (mod a*b).
--
--   Source: https://oeis.org/A101265
-- source:
--   https://oeis.org/A101265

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


