-- Prove2me | Definitions.hex_12.hex_24.Def_IsCousinSemiprime
-- name    : IsCousinSemiprime
-- status  : Definition
-- author  : @mwm
-- created : 2026-11-27T15:28:35.1783+00:00
-- url     : https://prove2.me/theorems/1224c496-71d7-46e1-a82f-5c41e086603d
-- title:
--   Cousin semiprime: product of a cousin prime pair
-- statement:
--   A **cousin semiprime** is a natural number that factors as the product of a
--   *cousin prime pair* — two primes differing by $4$:
--
--   $$\mathrm{IsCousinSemiprime}(n) \;\iff\; \exists\, p,\quad p \text{ prime},\;\; p + 4 \text{ prime},\;\; n = p\,(p + 4).$$
--
--   The smallest examples are $21 = 3 \cdot 7$ and $77 = 7 \cdot 11$, which share the hinge
--   prime $7$ — the only prime belonging to two cousin pairs, since a prime $r$ in two
--   cousin pairs would make $r - 4, r, r + 4$ an arithmetic progression of three primes,
--   and modulo $3$ the only such progression is $(3, 7, 11)$. Every cousin semiprime is
--   $\equiv 5 \pmod 8$ (indeed $\equiv 5 \pmod{12}$ except for $21$), is $4$ less than a
--   perfect square, $n + 4 = (p+2)^2$, and is a sum of two squares exactly when the lower
--   prime satisfies $p \equiv 1 \pmod 4$.
--
--   This is $\mathrm{IsGapSemiprime}(4, n)$, the gap-$4$ sibling of the Edenic (twin-gap)
--   family, and inherits its entire lemma suite from the gap-generalized umbrella.
-- source:
--   New definition (no external source). Cf. Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 6 (prime pairs and the sieve), and OEIS A006512 (cousin primes).

import Mathlib

/-- A **cousin semiprime** is a natural number that factors as the product of a
*cousin prime pair* — two primes differing by `4`:

`IsCousinSemiprime n ↔ ∃ p, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4)`.

The smallest examples are `21 = 3 · 7` and `77 = 7 · 11`, which share the hinge prime
`7` — the only prime belonging to two cousin pairs, since a prime `r` in two cousin
pairs would make `r - 4, r, r + 4` an arithmetic progression of three primes, and
modulo `3` the only such progression is `(3, 7, 11)`. Every cousin semiprime is
`5 (mod 8)` (indeed `≡ 5 (mod 12)` except for `21`), is `4` less than a perfect square
`n + 4 = (p + 2)²`, and is a sum of two squares exactly when the lower prime is
`≡ 1 (mod 4)`. This is `IsGapSemiprime 4 n`, the gap-4 sibling of the Edenic
(twin-gap) family. -/
def IsCousinSemiprime (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p + 4).Prime ∧ n = p * (p + 4)


