-- Prove2me | Definitions.hex_4a.hex_55.Def_SG
-- name    : SG
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T19:52:36.593248+00:00
-- url     : https://prove2.me/theorems/4a551de6-bb65-4f05-b1af-83eb930b31ec
-- title:
--   The safe and Sophie Germain prime duality p ↦ 2p+1, the first Sophie Germain primes, the congruence and Mersenne restrictions, and the counting function of the infinitude question
-- statement:
--   Safe and Sophie Germain primes - the bookkeeping of the infinitude question.  SophieGermainPrime p = Nat.Prime p and Nat.Prime (2p + 1): 'A prime number p is a Sophie Germain prime if 2p + 1 is also prime.'  SafePrime q = Nat.Prime q and Nat.Prime ((q - 1) / 2): 'The number 2p + 1 associated with a Sophie Germain prime is called a safe prime.'  sgFirst is the head of the article's list of examples: 2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191.  chainElem p i = 2^i * (p + 1) - 1 and IsCunninghamChain p k capture the Cunningham-chain data ('every term except the last one of a Cunningham chain of the first kind is a Sophie Germain prime, so every term except the first of such a chain is a safe prime').  sgCount n counts the Sophie Germain primes up to n - the function whose unboundedness is the open problem.
-- source:
--   ProofAtlas open problem #473, Infinitude of Sophie Germain Primes, https://www.proofatlas.ai/open-problems/ (statement: 'Determine whether there are infinitely many Sophie Germain primes, that is, primes p such that 2p + 1 is also prime.'); Wikipedia, List of unsolved problems in mathematics, https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics (source of the quoted question 'Are there infinitely many safe and Sophie Germain primes?'); Wikipedia, Sophie Germain prime, https://en.wikipedia.org/wiki/Sophie_Germain_prime (source of the other quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
Safe and Sophie Germain primes — the bookkeeping of the infinitude question, formalized
as concrete predicates, their duality, the initial segment of examples, and the
restrictions that shape the pairs.

Source: ProofAtlas open problem #473, "Infinitude of Sophie Germain Primes",
https://www.proofatlas.ai/open-problems/ ; Wikipedia, *List of unsolved problems in
mathematics* (number theory section), https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics ;
Wikipedia, *Sophie Germain prime*, https://en.wikipedia.org/wiki/Sophie_Germain_prime .
Exact source statements:

The open problem, verbatim from the list: "Are there infinitely many safe and Sophie
Germain primes?"  ProofAtlas #473 statement: "Determine whether there are infinitely
many Sophie Germain primes, that is, primes p such that 2p + 1 is also prime."  Why it
matters (ProofAtlas): "A resolution would decide whether this linked prime pattern
occurs at arbitrarily large scales."

"A prime number p is a Sophie Germain prime if 2p + 1 is also prime.  The number 2p + 1
associated with a Sophie Germain prime is called a safe prime."  "For example, 11 is a
Sophie Germain prime and 2 × 11 + 1 = 23 is its associated safe prime."
"Sophie Germain primes and safe primes have applications in public key cryptography and
primality testing.  It has been conjectured that there are infinitely many Sophie
Germain primes, but this remains unproven."

"The first few Sophie Germain primes (those less than 1000) are 2, 3, 5, 11, 23, 29, 41,
53, 83, 89, 113, 131, 173, 179, 191, 233, 239, 251, 281, 293, 359, 419, 431, 443, 491,
509, 593, 641, 653, 659, 683, 719, 743, 761, 809, 911, ...".

Congruence restriction: "If p is a Sophie Germain prime greater than 3, then p must be
congruent to 2 mod 3.  For, if not, it would be congruent to 1 mod 3 and 2p + 1 would
be congruent to 3 mod 3, impossible for a prime number."  "Similar restrictions hold for
larger prime moduli, and are the basis for the choice of the 'correction factor' 2C in
the Hardy–Littlewood estimate on the density of the Sophie Germain primes."

Mersenne criterion: "If a Sophie Germain prime p is congruent to 3 (mod 4) (Lucasian
primes), then its matching safe prime 2p + 1 (congruent to 7 modulo 8) will be a divisor
of the Mersenne number 2p − 1.  Historically, this result of Leonhard Euler was the first
known criterion for a Mersenne number with a prime index to be composite."

Cunningham chains: "Just as every term except the last one of a Cunningham chain of the
first kind is a Sophie Germain prime, so every term except the first of such a chain is
a safe prime."

History: "Sophie Germain primes are named after the French mathematician Sophie Germain,
who used them in her investigations of Fermat's Last Theorem."  She "proved a result now
known as Sophie Germain's theorem, which states that if p is an odd prime and 2p + 1 is
also prime, then p must divide x, y, or z.  Otherwise, x^n+y^n≠z^n.  This case where p
does not divide x, y, or z is called the first case."

Scope (disclosed): the framework formalizes the predicates (SophieGermainPrime,
SafePrime), their duality under the doubling map p ↦ 2p+1, the initial segment of
examples, the congruence and Mersenne restrictions, and the counting function that the
infinitude question is about.  Out of scope: the infinitude itself of Sophie Germain
primes and of safe primes (which is the open problem the mission is named after), the
Hardy–Littlewood density estimate with its correction factor 2C, Sophie Germain's
theorem on the first case of Fermat's Last Theorem, the primality-testing and
public-key-cryptography applications, the distribution of Cunningham chains, and the
arithmetic of quadratic residues and primitive roots modulo safe primes.
-/

namespace SG

/-- A Sophie Germain prime: "A prime number p is a Sophie Germain prime if 2p + 1 is
also prime." -/
abbrev SophieGermainPrime (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (2 * p + 1)

/-- A safe prime: "The number 2p + 1 associated with a Sophie Germain prime is called a
safe prime" — a prime q with (q − 1)/2 again prime. -/
abbrev SafePrime (q : ℕ) : Prop := Nat.Prime q ∧ Nat.Prime ((q - 1) / 2)

/-- The first few Sophie Germain primes: "The first few Sophie Germain primes (those
less than 1000) are 2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, ...". -/
def sgFirst : List ℕ := [2, 3, 5, 11, 23, 29, 41, 53, 83, 89, 113, 131, 173, 179, 191]

/-- The i-th term of the Cunningham chain of the first kind started at p: the chain
p, 2p+1, 4p+3, 8p+7, ... of "a Cunningham chain of the first kind", whose terms
"except the last one ... are Sophie Germain primes" and "except the first ... are safe
primes". -/
def chainElem (p i : ℕ) : ℕ := 2 ^ i * (p + 1) - 1

/-- p starts a Cunningham chain of the first kind of length k+1: "every term except the
last one of a Cunningham chain of the first kind is a Sophie Germain prime, so every
term except the first of such a chain is a safe prime". -/
def IsCunninghamChain (p k : ℕ) : Prop := ∀ i ≤ k, Nat.Prime (chainElem p i)

/-- The counting function the infinitude question is about: the number of Sophie Germain
primes up to n.  "It has been conjectured that there are infinitely many Sophie Germain
primes, but this remains unproven." -/
def sgCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => SophieGermainPrime p)).card

end SG


