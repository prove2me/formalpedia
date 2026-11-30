-- Prove2me | Definitions.hex_00.hex_e3.Def_QED_E102
-- name    : QED_E102
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:51:32.14686+00:00
-- url     : https://prove2.me/theorems/00e3adb1-bebe-4156-91a3-121fc7c943bc
-- title:
--   QED-E102 statement definitions
-- statement:
--   Definitions for the QED problem QED-E102, ending with the proposition `Claim`.
--
--   Let $\mathcal M=\{m\ge1:\exists\,x,y\in\mathbb Z_{>0},\ x^2+y^2+m^2=3xym\}$ and let $P(m)$ denote the largest prime factor of $m$ (with $P(1)=1$). Prove that $P(m)\to\infty$ as $m\to\infty$ in $\mathcal M$; equivalently, for every finite set $S$ of primes, only finitely many $m\in\mathcal M$ are $S$-units.
-- source:
--   QED open problem QED-E102, https://floration.github.io/QED/#QED-E102

import Mathlib
/-! QED-E102: Largest prime factor of Markov numbers
Markov numbers are the numbers appearing in positive integer solutions of x² + y² + z² = 3xyz.
Show that the largest prime factor of a Markov number tends to infinity; equivalently, for any
finite set of primes only finitely many Markov numbers are built from those primes alone.
Informal statement: Let 𝓜 = {m ≥ 1 : ∃ x, y ∈ ℤ_{>0}, x² + y² + m² = 3xym} and P(m) the largest
prime factor of m (P(1) = 1). Prove that P(m) → ∞ as m → ∞ in 𝓜; equivalently, for every
finite set S of primes, only finitely many m ∈ 𝓜 are S-units.
Formalization notes: The Claim is the S-unit form: for every finite set S ⊆ ℕ, the set of
Markov numbers all of whose prime divisors lie in S is finite. (Non-primes in S are harmless.)
This is equivalent to P(m) → ∞ along 𝓜. Everything is in ℕ with no subtraction. Proving
`Claim` = the conjecture; `¬Claim` = a finite set of primes supporting infinitely many Markov
numbers.
-/
namespace OpenProblems.QEDE102

/-- `m` is a Markov number. -/
def IsMarkov (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

def Claim : Prop :=
  ∀ S : Finset ℕ,
    Set.Finite {m : ℕ | IsMarkov m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ∈ S}

end OpenProblems.QEDE102


