-- Prove2me | Definitions.hex_6f.hex_8b.Def_Sublemma_Rem_oeis_a055837
-- name    : Sublemma_Rem_oeis_a055837
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:16.625512+00:00
-- url     : https://prove2.me/theorems/6f8bdc0d-d456-520b-a68c-c343b9e03349
-- title:
--   Helpers for oeis:a055837
-- statement:
--   Lean definitions for A055837: T(2n+3, n), T given by A055830 (Mathar's recurrence).
--
--   Source: https://oeis.org/A055837 (triangle: https://oeis.org/A055830)
-- source:
--   https://oeis.org/A055837 (triangle: https://oeis.org/A055830)

import Mathlib

set_option autoImplicit false

namespace Problem

/-- Kimberling's triangle A055830. -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k = 0 then 1 else 0
  | n + 2, k => (if 1 ≤ k then T (n + 1) (k - 1) else 0) + T (n + 1) k + T n k

/-- A055837: `a(n) = T(2n+3, n)`. -/
def a (n : ℕ) : ℤ := (T (2 * n + 3) n : ℤ)

end Problem


