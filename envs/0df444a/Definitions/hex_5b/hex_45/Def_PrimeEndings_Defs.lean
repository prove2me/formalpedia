-- Prove2me | Definitions.hex_5b.hex_45.Def_PrimeEndings_Defs
-- name    : PrimeEndings_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:12:48.14882+00:00
-- url     : https://prove2.me/theorems/5b45e642-f857-562b-9df4-6036c958f3f5
-- title:
--   The last-digit sieve: survival, window crossing-out, and standing numbers
-- statement:
--   1. $\texttt{Survives}\,n$: $n>5$, $n\bmod10\in\{1,3,7,9\}$, and no prime $p$ with $p^2\le n$ divides $n$.
--   2. $\texttt{CrossedOut}\,a\,b\,n$: $n=pk$ with $p$ prime, $3\le p$, $p\ne5$, $p^2\le b$, $\gcd(k,10)=1$, $\max(p,\lceil a/p\rceil)\le k\le\lfloor b/p\rfloor$.
--   3. $\texttt{Alive}\,P\,n$: $n>5$, $\gcd(n,10)=1$, and $n\ne qk$ for every prime $q\in[3,P]\setminus\{5\}$ and $k\ge q$ with $\gcd(k,10)=1$.
-- source:
--   mfala22ss, A window form of the sieve of Eratosthenes on the residues prime to ten, with a machine-checked proof (2026), https://github.com/mfala22ss/prime-endings, Lean file lean/Solution.lean (definitions Survives, CrossedOut, Alive)

import Mathlib

/-!
# Definitions for the last-digit sieve on the 40% (primes ending in 1, 3, 7, 9)

The sieve keeps only numbers above 5 ending in 1, 3, 7 or 9 (40% of all numbers) and crosses out
multiples of primes. Source: mfala22ss, *prime-endings*, https://github.com/mfala22ss/prime-endings
(Lean file `lean/Solution.lean`, 2026).
-/

namespace PrimeEndings

/-- The survival rule of the sieve on the 40%: `n > 5` ends in 1, 3, 7 or 9, and no prime `p`
with `p * p ≤ n` divides it. -/
def Survives (n : ℕ) : Prop :=
  5 < n ∧ (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) ∧
    ∀ p < n + 1, p * p ≤ n → p ∣ n → ¬ p.Prime

instance (n : ℕ) : Decidable (Survives n) := by unfold Survives; infer_instance

/-- `n` is crossed out when sieving the window `[a, b]`: `n = p * k` for a sieving prime
`p ∉ {2, 5}` with `p * p ≤ b` and a multiplier `k` coprime to 10 with
`max p ⌈a / p⌉ ≤ k ≤ ⌊b / p⌋`. -/
def CrossedOut (a b n : ℕ) : Prop :=
  ∃ p k, p.Prime ∧ 3 ≤ p ∧ p ≠ 5 ∧ p * p ≤ b ∧ Nat.Coprime k 10 ∧
    max p ((a + p - 1) / p) ≤ k ∧ k ≤ b / p ∧ p * k = n

/-- `n` is still standing after the primes up to `P` were picked up: `n > 5`, `n` is coprime to
10, and `n` is not `q * k` for a picked-up prime `q ∉ {2, 5}` and a multiplier `k ≥ q` coprime
to 10. -/
def Alive (P n : ℕ) : Prop :=
  5 < n ∧ Nat.Coprime n 10 ∧
    ∀ q k, q.Prime → 3 ≤ q → q ≠ 5 → q ≤ P → Nat.Coprime k 10 → q ≤ k → q * k ≠ n

end PrimeEndings


