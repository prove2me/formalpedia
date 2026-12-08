-- Prove2me | Definitions.hex_70.hex_d1.Def_Prove2MeDivisorSumPreimages
-- name    : Prove2MeDivisorSumPreimages
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:29:59.803802+00:00
-- url     : https://prove2.me/theorems/70d1d5d6-637c-5348-afdf-13e787110ddf
-- title:
--   Density-zero divisor-sum preimages on three substantial input families — definitions
-- statement:
--   The aliquot sum is the sum of positive divisors minus the integer itself. The two-largest-prime predicate permits equality when the largest prime occurs with multiplicity. All prime-factor and cofactor ranges are stated explicitly. Natural density uses the initial intervals of the positive integers.
-- source:
--   Erdős–Granville–Pomerance–Spiro, Conjecture 4, and Erdős Problem 955, https://math.dartmouth.edu/~carlp/iterate.pdf

import Mathlib

namespace Prove2MeDivisorSumPreimages

def aliquot (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d)-n

def Density (A : Set ℕ) (a : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (Set.ncard (A ∩ Set.Icc 1 N) : ℝ)/(N : ℝ))
    Filter.atTop (nhds a)

def TwoLargest (n p q l : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ q ≤ p ∧ 1 ≤ l ∧ n=p*q*l ∧
    ∀ r : ℕ, r.Prime → r ∣ l → r ≤ q

def Dominant (n : ℕ) : Prop :=
  ∃ p q l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ l ∧ n=p*q*l ∧ q*l < p ∧ l < q

def BelowRootPower (n : ℕ) : Prop :=
  ∃ p q l : ℕ, TwoLargest n p q l ∧ p^2 ≤ n ∧ n^6 ≤ (p*q)^7

def SmallCofactor (n : ℕ) : Prop :=
  ∃ p q l : ℕ, TwoLargest n p q l ∧ p^2 ≤ n ∧
    let u := Real.log l/Real.log n
    let v := Real.log q/Real.log n
    0 ≤ u ∧ 1/2-u ≤ v ∧ v ≤ (1-u)/2 ∧ 5*u+3*v ≤ 2 ∧ 9*u+v ≤ 2

def ThirdPrimeGeneral (n : ℕ) : Prop :=
  ∃ p q r w : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
    1 ≤ w ∧ n=p*q*r*w ∧ n < p^2 ∧ w^3 < r

def ThirdPrime (n : ℕ) : Prop :=
  ∃ p q r w : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ r < q ∧ q < p ∧
    1 ≤ w ∧ n=p*q*r*w ∧ n < p^2 ∧ w^3 < r ∧ q ≤ r*w

end Prove2MeDivisorSumPreimages


