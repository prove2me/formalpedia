-- Prove2me | Definitions.hex_9a.hex_52.Def_Sublemma_Rem_mo_336383
-- name    : Sublemma_Rem_mo_336383
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:06.243543+00:00
-- url     : https://prove2.me/theorems/9a527061-b91b-57fb-9633-9c9be3d5cbd7
-- title:
--   Helpers for mo:336383
-- statement:
--   Lean definitions for Longest run of consecutive integers as contiguous sums of a short sequence.
--
--   Source: https://mathoverflow.net/questions/336383
-- source:
--   https://mathoverflow.net/questions/336383

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `A` is `n`-good: every `m` with `1 ≤ m ≤ n` is the sum of a nonempty contiguous block of `A`. -/
def Good (n : ℕ) (A : List ℕ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ n → ∃ i j, i < j ∧ j ≤ A.length ∧ ((A.drop i).take (j - i)).sum = m

/-- An `n`-good sequence of length `k` with positive entries exists. -/
def Achievable (k n : ℕ) : Prop :=
  ∃ A : List ℕ, A.length = k ∧ (∀ a ∈ A, 0 < a) ∧ Good n A

end Problem


