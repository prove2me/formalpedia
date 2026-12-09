-- Prove2me | Definitions.hex_72.hex_93.Def_BlumeMayle2026_Defs
-- name    : BlumeMayle2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:27:06.368389+00:00
-- url     : https://prove2.me/theorems/7293cf3b-febe-5ac1-a59b-2954e0dde7cd
-- title:
--   Jump conditions, composite, squarefree semiprime, product of three distinct primes, number of odd prime factors
-- statement:
--   $\mathrm{Jump}(n,h)$ means the jump conditions (1): $\varphi(n+h)=\varphi(n)+h$ and $\sigma(n+h)=\sigma(n)+h$, with $\varphi$ Euler's totient and $\sigma=\sigma_1$ the sum of divisors. $n$ is composite if $n>1$ and $n$ is not prime; a squarefree semiprime is $pq$ with $p\ne q$ primes; a product of three distinct primes is $pqr$ with $p,q,r$ distinct primes; $\omega_{\mathrm{odd}}(n)$ is the number of distinct odd primes dividing $n$.
-- source:
--   O. Blume and J. Mayle, Simultaneous jumps of the totient and sum-of-divisors functions at squarefree integers, arXiv:2612.11267v1 (2026), (1) and Section 2

import Mathlib

/-!
# Definitions for Blume and Mayle (2026), *Simultaneous jumps of the totient and sum-of-divisors
# functions at squarefree integers*

Source: Owen Blume and Jacob Mayle, arXiv:2612.11267v1 (2026).

`Jump n h` is the pair of jump conditions (1): `φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`,
with `φ = Nat.totient` and `σ = ArithmeticFunction.sigma 1` (sum of divisors). A composite number
is a natural number greater than `1` that is not prime. A squarefree semiprime is a product of two
distinct primes; `IsProdThreeDistinctPrimes n` says that `n` is a product of three distinct primes.
-/

namespace BlumeMayle2026

/-- The jump conditions (1): `φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`. -/
def Jump (n h : ℕ) : Prop :=
  Nat.totient (n + h) = Nat.totient n + h ∧
    ArithmeticFunction.sigma 1 (n + h) = ArithmeticFunction.sigma 1 n + h

/-- `n` is composite: `n > 1` and `n` is not prime. -/
def IsComposite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

/-- `n` is a squarefree semiprime: a product of two distinct primes. -/
def IsSqfreeSemiprime (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q

/-- `n` is a product of three distinct primes. -/
def IsProdThreeDistinctPrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ n = p * q * r

/-- The number of odd prime factors of `n`. -/
def numOddPrimeFactors (n : ℕ) : ℕ := (n.primeFactors.filter fun p => p ≠ 2).card

end BlumeMayle2026


