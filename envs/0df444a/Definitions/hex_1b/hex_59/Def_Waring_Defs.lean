-- Prove2me | Definitions.hex_1b.hex_59.Def_Waring_Defs
-- name    : Waring_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-18T02:10:05.220008+00:00
-- url     : https://prove2.me/theorems/1b598c6f-9da6-5f84-8fc1-9dd8d31a59b2
-- title:
--   Waring's problem: G(k) definitions
-- statement:
--   Definitions for Waring's problem (G(k) form): IsSumOfKthPowers k s n (n is a sum of s k-th powers of positive integers), WaringProperty k s (every sufficiently large n is a sum of s k-th powers), and G k = sInf {s | WaringProperty k s} (the least number of k-th powers needed for all sufficiently large integers).
-- source:
--   https://en.wikipedia.org/wiki/Waring%27s_problem

import Mathlib

namespace Waring

open BigOperators

/-- `n` is a sum of `s` `k`-th powers of positive integers. -/
def IsSumOfKthPowers (k s n : ℕ) : Prop :=
  ∃ (a : Fin s → ℕ), (∀ i, 0 < a i) ∧ n = ∑ i : Fin s, (a i) ^ k

/-- Every sufficiently large integer is a sum of `s` `k`-th powers of positive integers. -/
def WaringProperty (k s : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfKthPowers k s n

/-- `G(k)`: the smallest `s` such that every sufficiently large integer is a sum of `s`
`k`-th powers of positive integers (the infimum of the valid `s`). -/
noncomputable def G (k : ℕ) : ℕ := sInf {s : ℕ | WaringProperty k s}

end Waring


