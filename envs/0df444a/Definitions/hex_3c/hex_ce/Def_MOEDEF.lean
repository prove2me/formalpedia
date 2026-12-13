-- Prove2me | Definitions.hex_3c.hex_ce.Def_MOEDEF
-- name    : MOEDEF
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T06:13:16.370493+00:00
-- url     : https://prove2.me/theorems/3cce3e16-944b-5b1e-8a26-ba18a439aae6
-- title:
--   RSBounds mobius003 port MOEDEF
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming.
-- source:
--   Garald1/RSBounds @ 82d7a55f ::

import Mathlib

/-! Statement-side definitions of the two Möbius inputs (M) and (m) of the
Ramaré-Möbius reduction (`mobius003.tex`): a Mertens square-root bound and a
small-range logarithmic bound for the Möbius quotient sum. -/

namespace TernaryGoldbach.RSBounds.MoebiusInputs

/-- (M): `10^6 · (∑_{k≤n} μ(k))^2 ≤ 326041 · n` for `33 ≤ n ≤ 10^9`. -/
def MertensSqrt : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
    10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)

/-- (m): `|m(n)| log(n + 1) ≤ 0.03` for `11815 ≤ n ≤ 6·10⁵`. -/
def SmallMoebiusSum : Prop :=
  ∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03

end TernaryGoldbach.RSBounds.MoebiusInputs


