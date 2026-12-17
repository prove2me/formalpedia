-- Prove2me | Definitions.hex_fe.hex_d5.Def_Sublemma_Rem_oeis_a292782
-- name    : Sublemma_Rem_oeis_a292782
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:14.152072+00:00
-- url     : https://prove2.me/theorems/fed53639-071a-593c-b940-bbc738638c52
-- title:
--   Helpers for oeis:a292782
-- statement:
--   Lean definitions for Two divisibilities for A292782.
--
--   Source: https://oeis.org/A292782 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A292782 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity

set_option autoImplicit false

namespace Problem

def a (n : ℕ) : ℤ :=
  (-1) ^ (n + 1) * ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (k : ℤ) ^ (2 * n)

end Problem


