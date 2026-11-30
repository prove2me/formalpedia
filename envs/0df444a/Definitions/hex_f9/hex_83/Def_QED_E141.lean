-- Prove2me | Definitions.hex_f9.hex_83.Def_QED_E141
-- name    : QED_E141
-- status  : Definition
-- author  : @floration
-- created : 2026-11-28T10:48:46.684942+00:00
-- url     : https://prove2.me/theorems/f983a088-6e9d-4d22-b95b-a85c4bd7f76a
-- title:
--   QED-E141 statement definitions
-- statement:
--   Definitions for the QED problem QED-E141, ending with the proposition `Claim`.
--
--   Decide whether there exists an odd $n\in\mathbb N$ with $\sigma(n)>2n$ such that no subset $S$ of the proper divisors of $n$ satisfies $\sum_{d\in S}d=n$.
-- source:
--   QED open problem QED-E141, https://floration.github.io/QED/#QED-E141

import Mathlib
/-! QED-E141: An odd weird number
A number is abundant if its proper divisors add up to more than the number itself, and weird if it is abundant but no selection of its distinct proper divisors adds up to exactly the number (70 is the smallest). Weird numbers have positive density, but every known one is even. Does an odd weird number exist?
Informal statement: Decide whether there exists an odd $n\in\mathbb N$ with $\sigma(n)>2n$ such that no subset $S$ of the proper divisors of $n$ satisfies $\sum_{d\in S}d=n$.
Formalization notes:
* σ(n) is `∑ d ∈ n.divisors, d`; abundance is 2n < σ(n) (equivalently the proper divisors
  sum to more than n).
* Not semiperfect: no `S ⊆ n.properDivisors` (a Finset, so a set of distinct proper divisors)
  has sum n.
* `Odd n` excludes n = 0 (where `divisors` is the junk value ∅).
* `Claim` asserts an odd weird number exists; `¬Claim` says none exists.
  Sanity check: with `Odd n` dropped, n = 70 witnesses the body.
-/
namespace OpenProblems.QEDE141
noncomputable section

/-- `n` is weird: abundant but not a sum of distinct proper divisors. -/
def Weird (n : ℕ) : Prop :=
  2 * n < ∑ d ∈ n.divisors, d ∧
    ¬ ∃ S : Finset ℕ, S ⊆ n.properDivisors ∧ ∑ d ∈ S, d = n

def Claim : Prop :=
  ∃ n : ℕ, Odd n ∧ Weird n

end
end OpenProblems.QEDE141


