-- Prove2me | Definitions.hex_8d.hex_96.Def_Sublemma_NumberTheory_IsSmooth
-- name    : Sublemma_NumberTheory_IsSmooth
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T15:48:30.550203+00:00
-- url     : https://prove2.me/theorems/8d964dad-d95e-580a-99dc-7e0367864981
-- title:
--   y-smooth natural numbers
-- statement:
--   A natural number $m$ is $y$-smooth if every prime factor $p$ of $m$ satisfies $p \le y$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/NumberTheory/SmoothNumbers.lean

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic

namespace Sublemma.NumberTheory
/-- Every prime factor of `m` is at most `y`. This holds vacuously for `0` and `1`. -/
def IsSmooth (y : ℝ) (m : ℕ) : Prop :=
  ∀ p ∈ m.primeFactors, (p : ℝ) ≤ y
end Sublemma.NumberTheory


