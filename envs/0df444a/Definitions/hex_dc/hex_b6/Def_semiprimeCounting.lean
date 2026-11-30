-- Prove2me | Definitions.hex_dc.hex_b6.Def_semiprimeCounting
-- name    : semiprimeCounting
-- status  : Definition
-- author  : @mwm
-- created : 2026-11-27T15:28:34.657822+00:00
-- url     : https://prove2.me/theorems/dcb6d3c2-b71f-44a8-b2f4-2d59515f359a
-- title:
--   The semiprime counting function
-- statement:
--   The **semiprime counting function** $\pi_2(n)$ counts the semiprimes — natural
--   numbers $m$ with $\Omega(m) = 2$, i.e. products of two primes counted with
--   multiplicity — at most $n$:
--
--   $$\pi_2(n) \;=\; \#\{\, m \le n \;:\; \Omega(m) = 2 \,\}.$$
--
--   It mirrors the ordinary prime counting function $\pi(n) = $ `Nat.primeCounting`
--   term for term, and its first values are $\pi_2(10) = 4$ ($4, 6, 9, 10$),
--   $\pi_2(100) = 34$, and $\pi_2(1000) = 299$ (OEIS A066263).
--
--   Even semiprimes at most $n$ are exactly the numbers $2p$ with $p$ prime and
--   $2p \le n$, so their number is precisely $\pi(n/2)$; this pins the lower bound
--   $\pi(n/2) \le \pi_2(n)$ and makes $\pi_2$ a robust counting function for the
--   family. The function is monotone and unbounded (there are infinitely many
--   semiprimes), so it tends to infinity along `atTop`. Its asymptotics
--   $\pi_2(n) \sim n \log\log n / \log n$ require the prime number theorem and are
--   deliberately out of scope here.
-- source:
--   New definition (no external source). Mirrors `Nat.primeCounting`; cf. Hardy--Wright, An Introduction to the Theory of Numbers, 6th ed., Chapter 22 (the distribution of prime factors), and OEIS A066263 (semiprimes <= n).

import Mathlib

/-- `Nat.IsSemiprime` is an `abbrev` over the opaque `Nat.IsAlmostPrime`, so instance
search cannot find a decidability instance for it on its own; this provides the missing
`DecidablePred` (the underlying check `n ≠ 0 ∧ Ω n = 2` is decidable, since
`Ω n = n.primeFactorsList.length` computes). -/
instance semiprimeCounting.decidableIsSemiprime : DecidablePred
    (fun n : ℕ => Nat.IsSemiprime n) := fun n => by
  show Decidable (n ≠ 0 ∧ ArithmeticFunction.cardFactors n = 2)
  infer_instance

/-- The **semiprime counting function** `semiprimeCounting n` (π₂(n)) counts the
semiprimes — natural numbers `m` with `Nat.IsSemiprime m`, i.e. `Ω m = 2` — at most
`n`, mirroring `Nat.primeCounting`:

`semiprimeCounting n = card { m ∈ range (n+1) | Nat.IsSemiprime m }`.

Even semiprimes at most `n` are exactly the numbers `2p` with `p` prime and
`2p ≤ n`, so their number is precisely `Nat.primeCounting (n / 2)`; this gives the
lower bound `Nat.primeCounting (n / 2) ≤ semiprimeCounting n`. The function is
monotone and unbounded (there are infinitely many semiprimes), so it tends to `atTop`
along `atTop`. Asymptotics (π₂(n) ~ n log log n / log n) require the prime number
theorem and are deliberately out of scope. -/
def semiprimeCounting (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter Nat.IsSemiprime).card


