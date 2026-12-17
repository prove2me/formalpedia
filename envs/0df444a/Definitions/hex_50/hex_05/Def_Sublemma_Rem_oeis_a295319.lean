-- Prove2me | Definitions.hex_50.hex_05.Def_Sublemma_Rem_oeis_a295319
-- name    : Sublemma_Rem_oeis_a295319
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:19.898538+00:00
-- url     : https://prove2.me/theorems/50052571-bbad-543c-82ea-4e270d04e4f5
-- title:
--   Helpers for oeis:a295319
-- statement:
--   Lean definitions for A295319: a(n) is the sum of all n-digit palindromes..
--
--   Source: https://oeis.org/A295319
-- source:
--   https://oeis.org/A295319

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `m` is a decimal palindrome. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

instance : DecidablePred IsPal := fun _ => inferInstanceAs (Decidable (_ = _))

/-- A295319: the sum of all `n`-digit palindromes. -/
def a (n : ℕ) : ℕ := ∑ m ∈ (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter IsPal, m

end Problem


