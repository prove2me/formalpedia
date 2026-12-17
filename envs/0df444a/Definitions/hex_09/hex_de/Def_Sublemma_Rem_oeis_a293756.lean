-- Prove2me | Definitions.hex_09.hex_de.Def_Sublemma_Rem_oeis_a293756
-- name    : Sublemma_Rem_oeis_a293756
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:22:30.280246+00:00
-- url     : https://prove2.me/theorems/09de51ef-ebf7-51df-9506-36232b25e7b7
-- title:
--   Helpers for oeis:a293756
-- statement:
--   Lean definitions for OEIS A293756: under the prime k-tuple conjecture, A293756 is infinite.
--
--   Source: https://oeis.org/A293756
-- source:
--   https://oeis.org/A293756

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The prime k-tuple conjecture (Dickson's conjecture) for linear forms. -/
def KTuple : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i)) →
      Set.Infinite {m : ℕ | ∀ i, 0 < c i * m + b i ∧ (c i * m + b i).natAbs.Prime}

/-- `k` has the property of A293756: `d + k/d` is prime for every divisor `d` of `k`. -/
def Good (k : ℕ) : Prop := ∀ d ∈ k.divisors, (d + k / d).Prime

end Problem


