-- Prove2me | Definitions.hex_70.hex_a2.Def_Sublemma_Rem_oeis_a060014
-- name    : Sublemma_Rem_oeis_a060014
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:39.828918+00:00
-- url     : https://prove2.me/theorems/70a29786-c44e-54b5-b080-043458bcecae
-- title:
--   Helpers for oeis:a060014
-- statement:
--   Lean definitions for A060014: Sum of orders of all permutations of n letters.
--
--   Source: https://oeis.org/A060014
-- source:
--   https://oeis.org/A060014

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `a n`: the sum of the orders of all permutations of `n` letters. -/
noncomputable def a (n : ℕ) : ℕ := ∑ σ : Equiv.Perm (Fin n), orderOf σ

end Problem


