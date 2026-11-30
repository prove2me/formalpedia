-- Prove2me | Definitions.hex_5e.hex_45.Def_IsGapSemiprime
-- name    : IsGapSemiprime
-- status  : Definition
-- author  : @mwm
-- created : 2026-11-27T15:28:36.032844+00:00
-- url     : https://prove2.me/theorems/5e45733a-37f9-4d88-a910-f86eb53d17aa
-- title:
--   Gap semiprime: product of two primes with a given gap
-- statement:
--   A **gap semiprime** with gap $k$ is a natural number $n$ that factors as the
--   product of two primes differing by exactly $k$:
--
--   $$\mathrm{IsGapSemiprime}(k, n) \;\iff\; \exists\, p,\quad p \text{ prime},\;\; p + k \text{ prime},\;\; n = p\,(p + k).$$
--
--   This is the umbrella predicate that unifies the classical prime-pair product
--   families: $\mathrm{IsGapSemiprime}(2, n)$ is exactly the Edenic semiprime (product of a twin
--   prime pair) and $\mathrm{IsGapSemiprime}(4, n)$ exactly the cousin semiprime (product of a cousin
--   prime pair), so every structural lemma proved for gap semiprimes specializes to both.
--
--   The side condition $k \ne 0$ appearing in most lemmas excludes the degenerate
--   square case $n = p^2$, where the two prime factors coincide. Parity of the gap
--   controls the shape of the family: for even $k > 0$ both primes are odd, so $n$ is
--   odd, is congruent to $1$ modulo $4$ precisely when $k \equiv 0 \pmod 4$, and admits
--   no primitive root modulo $n$; for odd $k$ one of the two primes must be $2$ and
--   $n = 2(2 + k)$ is forced.
-- source:
--   New definition (no external source). Cf. Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs and the sieve), and OEIS A001358 (semiprimes).

import Mathlib

/-- A **gap semiprime** with gap `k` is a natural number that factors as the product of
two primes differing by exactly `k`:

`IsGapSemiprime k n ↔ ∃ p, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k)`.

This is the gap-generalized umbrella predicate: `IsEdenicSemiprime n` is
`IsGapSemiprime 2 n` (twin primes), and `IsCousinSemiprime n` is `IsGapSemiprime 4 n`
(cousin primes). Most lemmas carry the side condition `k ≠ 0`, which excludes the square
case `n = p²` where the two prime factors coincide; parity of `k` decides the shape of
the family — for even `k > 0` both primes are odd (so `n` is odd, has no primitive
root modulo `n`, and `n ≡ 1 (mod 4)` iff `k ≡ 0 (mod 4)`), while for odd `k` one prime
must be `2` and `n = 2(2+k)`. -/
def IsGapSemiprime (k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + k).Prime ∧ n = p * (p + k)


