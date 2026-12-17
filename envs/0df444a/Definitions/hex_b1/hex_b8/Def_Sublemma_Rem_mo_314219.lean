-- Prove2me | Definitions.hex_b1.hex_b8.Def_Sublemma_Rem_mo_314219
-- name    : Sublemma_Rem_mo_314219
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:24:03.410902+00:00
-- url     : https://prove2.me/theorems/b1b83d94-16dc-50c5-aee4-1fcfd4dbfdef
-- title:
--   Helpers for mo:314219
-- statement:
--   Lean definitions for A binomial identity with Euler numbers.
--
--   Source: https://mathoverflow.net/questions/314219
-- source:
--   https://mathoverflow.net/questions/314219

import Mathlib

set_option autoImplicit false

namespace Problem

/-- `eulList n = [E_0, E_2, ..., E_{2n}]`, built from the recurrence
`E_{2n} = - ∑_{k<n} binom(2n, 2k) E_{2k}`. -/
def eulList : ℕ → List ℤ
  | 0 => [1]
  | n + 1 =>
    eulList n ++ [-(∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * (n + 1)) (2 * k) : ℕ) : ℤ) * (eulList n).getD k 0)]

/-- The Euler number `E_{2j}`. -/
def euler2 (j : ℕ) : ℤ := (eulList j).getD j 0

/-- Sanity controls: `E_0, E_2, E_4, E_6 = 1, -1, 5, -61`. -/
example : (euler2 0, euler2 1, euler2 2, euler2 3) = (1, -1, 5, -61) := by decide +kernel

/-- The identity (1) of the question for given `m` and `n`. -/
abbrev Ident (m n : ℕ) : Prop :=
  ∑ j ∈ Finset.range n, (2 : ℤ) ^ (2 * m * (n - j)) * euler2 j * ((Nat.choose (2 * n) (2 * j) : ℕ) : ℤ) =
    2 * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ (m - 1)), (-1 : ℤ) ^ j * ((2 * (j : ℤ) - 1) ^ (2 * n))

end Problem


