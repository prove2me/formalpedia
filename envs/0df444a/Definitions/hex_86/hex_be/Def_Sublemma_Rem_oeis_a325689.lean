-- Prove2me | Definitions.hex_86.hex_be.Def_Sublemma_Rem_oeis_a325689
-- name    : Sublemma_Rem_oeis_a325689
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:41.233478+00:00
-- url     : https://prove2.me/theorems/86be4bdb-0b42-53b0-b8b9-4f54b98662a9
-- title:
--   Helpers for oeis:a325689
-- statement:
--   Lean definitions for A325689: Number of length-3 compositions of n such that no part is the sum of the other two..
--
--   Source: https://oeis.org/A325689
-- source:
--   https://oeis.org/A325689

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a n` is the number of length-3 compositions `(x, y, z)` of `n` in which no part is the sum
of the other two. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun t : ℕ × ℕ × ℕ =>
    t.1 + t.2.1 + t.2.2 = n ∧ t.1 ≠ t.2.1 + t.2.2 ∧ t.2.1 ≠ t.1 + t.2.2 ∧
      t.2.2 ≠ t.1 + t.2.1).card

end Problem


