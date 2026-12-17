-- Prove2me | Definitions.hex_65.hex_e5.Def_Sublemma_Rem_oeis_a346485
-- name    : Sublemma_Rem_oeis_a346485
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T03:23:57.217762+00:00
-- url     : https://prove2.me/theorems/65e502a4-231a-575c-980d-02a8a04c5879
-- title:
--   Helpers for oeis:a346485
-- statement:
--   Lean definitions for OEIS A346485: zeros after the first are exactly A036785, and there are no negative terms.
--
--   Source: https://oeis.org/A346485 (OEIS Foundation, CC BY-SA 4.0).
-- source:
--   https://oeis.org/A346485 (OEIS Foundation, CC BY-SA 4.0).

import Mathlib

set_option autoImplicit false

namespace Problem

/-- n' = A003415(n), the arithmetic derivative n * Sum_{p | n} v_p(n) / p, written as
Sum_{p | n} v_p(n) * (n / p) (each division is exact). -/
def deriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- A007947(n), the largest squarefree divisor of n: the product of the primes dividing n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A003557(n): n divided by the largest squarefree divisor of n. -/
def a003557 (n : ℕ) : ℕ := n / rad n

/-- A342001(n) = A003415(n) / A003557(n). -/
def a342001 (n : ℕ) : ℚ := (deriv n : ℚ) / (a003557 n : ℚ)

/-- A346485(n), the Moebius transform of A342001: Sum_{d | n} mu(n/d) * A342001(d). -/
def a (n : ℕ) : ℚ := ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * a342001 d

/-- A036785: the numbers divisible by the squares of two distinct primes. -/
def A036785 : Set ℕ :=
  {n | 0 < n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 ∣ n ∧ q ^ 2 ∣ n}

end Problem


