-- Prove2me | Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
-- name    : TP_ThreePrimes_CircleMethod
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:12:44.911611+00:00
-- url     : https://prove2.me/theorems/be445917-0c70-53d0-9588-4fd66e895a53
-- title:
--   Exponential sums over primes for the circle method
-- statement:
--   - `e x` is $e(x) = e^{2\pi i x}$.
--   - `S N α` is the exponential sum $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$.
--   - `R N` is the weighted number of representations $R(N) = \sum_{a + b + c = N,\ a, b, c \ge 1} \Lambda(a)\Lambda(b)\Lambda(c)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleMethod.lean

import Mathlib

open Finset Complex ArithmeticFunction

namespace ThreePrimes

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * x)

/-- `S(N, α) = ∑_{1 ≤ n ≤ N} Λ(n) e(nα)`. -/
noncomputable def S (N : ℕ) (α : ℝ) : ℂ := ∑ n ∈ Icc 1 N, (Λ n : ℂ) * e (n * α)

/-- `R(N) = ∑_{a + b + c = N} Λ(a) Λ(b) Λ(c)`. -/
noncomputable def R (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
    if a + b + c = N then Λ a * Λ b * Λ c else 0

end ThreePrimes


