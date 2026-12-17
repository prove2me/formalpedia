-- Prove2me | Definitions.hex_cc.hex_ed.Def_Sublemma_Rem_oeis_a265310
-- name    : Sublemma_Rem_oeis_a265310
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:19:45.513535+00:00
-- url     : https://prove2.me/theorems/cced8a0f-4eb2-5ebe-8db7-037ce7edba76
-- title:
--   Helpers for oeis:a265310
-- statement:
--   Lean definitions for Fixed points of the factorial divisibility sequence A265310.
--
--   Source: https://oeis.org/A265310 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A265310 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorial.Basic

set_option autoImplicit false

namespace Problem

def divisorProduct (n : ℕ) : ℕ := ∏ d ∈ n.divisors, d

end Problem


