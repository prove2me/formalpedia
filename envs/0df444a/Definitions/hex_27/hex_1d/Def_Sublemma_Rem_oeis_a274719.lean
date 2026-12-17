-- Prove2me | Definitions.hex_27.hex_1d.Def_Sublemma_Rem_oeis_a274719
-- name    : Sublemma_Rem_oeis_a274719
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:20:15.879831+00:00
-- url     : https://prove2.me/theorems/271dc850-dcdb-539b-bce4-5ce503cd2d8b
-- title:
--   Helpers for oeis:a274719
-- statement:
--   Lean definitions for A274719: Expansion of Product_{k >= 1} (1-q^(2*k))..
--
--   Source: https://oeis.org/A274719
-- source:
--   https://oeis.org/A274719

import Mathlib

set_option autoImplicit false

namespace Problem

/-- A274719: the coefficient of q^n in Product_{k = 1..n} (1 - q^(2k)). -/
noncomputable def a (n : ℕ) : ℤ :=
  PowerSeries.coeff n (∏ k ∈ Finset.range n, (1 - PowerSeries.X ^ (2 * (k + 1)) : PowerSeries ℤ))

/-- The multiplicative function with b(3^e) = 0^e and b(p^e) = (1+(-1)^e)/2 for primes p ≠ 3. -/
noncomputable def b (m : ℕ) : ℤ :=
  ∏ p ∈ m.primeFactors,
    (if p = 3 then 0 ^ (m.factorization p) else (1 + (-1) ^ (m.factorization p)) / 2)

/-- A089806(n) = b(12n+1). -/
noncomputable def A089806 (n : ℕ) : ℤ := b (12 * n + 1)

end Problem


