-- Prove2me | solution 3 for BoundedPrimeGap.bounded_prime_gap_70m
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-19T08:52:53.850051+00:00
-- url     : https://prove2.me/submissions/0d22d29b-5337-4eb3-8ce8-f9bd62c429f7

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Theorems.hex_1b.hex_cc.Thm_BoundedPrimeGap_bounded_prime_gap_246_v2

open BoundedPrimeGap

/--
Reduction to the proven bound $H_1 \le 246$.

Every prime $p$ admitting a prime $q$ with $p < q \le p + 246$ also admits
one with $p < q \le p + 70000000$, because $246 \le 70000000$.  Hence the set
in the target statement contains the infinite set supplied by the platform
theorem `bounded_prime_gap_246_v2`, and is therefore infinite.
-/
theorem solution :
    {p : ℕ | Nat.Prime p ∧
      ∃ q : ℕ, Nat.Prime q ∧ p < q ∧ q ≤ p + 70000000}.Infinite := by
  apply Set.Infinite.mono ?_ bounded_prime_gap_246_v2
  intro p hp
  rcases hp with ⟨hpp, q, hqp, hpq, hqle⟩
  refine ⟨hpp, q, hqp, hpq, ?_⟩
  omega
