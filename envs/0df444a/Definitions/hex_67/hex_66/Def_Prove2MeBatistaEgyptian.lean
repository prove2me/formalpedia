-- Prove2me | Definitions.hex_67.hex_66.Def_Prove2MeBatistaEgyptian
-- name    : Prove2MeBatistaEgyptian
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:01:10.626029+00:00
-- url     : https://prove2.me/theorems/6766bf37-5ba1-56af-b8e8-1e9477bfeb0c
-- title:
--   Batista’s congruence for three Egyptian fractions of numerator five — definitions
-- statement:
--   Solutions are ordered triples of positive denominators in strictly increasing order, with the exact equality over the rationals. Lexicographic comparison uses the first unequal denominator.
-- source:
--   David Batista, conjecture recorded in OEIS A398581, https://oeis.org/A398581

import Mathlib

namespace Prove2MeBatistaEgyptian

def Solution (k : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
    (5 : ℚ)/k = 1/(t.1 : ℚ) + 1/(t.2.1 : ℚ) + 1/(t.2.2 : ℚ)

def LexLess (t u : ℕ × ℕ × ℕ) : Prop :=
  t.1 < u.1 ∨ (t.1 = u.1 ∧
    (t.2.1 < u.2.1 ∨ (t.2.1 = u.2.1 ∧ t.2.2 < u.2.2)))

end Prove2MeBatistaEgyptian


