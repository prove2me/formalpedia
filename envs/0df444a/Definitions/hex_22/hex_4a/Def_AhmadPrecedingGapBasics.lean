-- Prove2me | Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
-- name    : AhmadPrecedingGapBasics
-- status  : Definition
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:45:35.981885+00:00
-- url     : https://prove2.me/theorems/224a8818-fc12-5105-8514-c2733ef3e16c
-- title:
--   Definitions for admissible subsets and recurrent preceding prime gaps
-- statement:
--   Core predicates and finite witnesses for the preceding-gap paper: admissibility, congruence screening, consecutive primes, unbounded preceding gaps, difference-set intersection, interval counts and lower densities, plausible relations, the common-leading-coefficient sieve hypothesis, and Chen-pair isolation and counting hypotheses. The analytic input statements are definitions of propositions; they are used as explicit hypotheses.
-- source:
--   https://hexagonmath.org/2612.03963v1 — Adnan Ahmad, manuscript definitions and analytic hypotheses

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false
section
/-! Common definitions. A finite set of integers has no repeated entries.
Residues are represented by natural numbers from 0 to p - 1. -/
namespace PrimeGaps
open Finset

def res (p : ℕ) (x : ℤ) : ℕ := (x % (p : ℤ)).toNat



def Miss (s : Finset ℤ) (p : ℕ) : Prop :=
  ∃ r < p, ∀ x ∈ s, res p x ≠ r

def Admissible (s : Finset ℤ) : Prop := ∀ p : ℕ, p.Prime → Miss s p



def dilate (q : ℕ) (s : Finset ℤ) : Finset ℤ := s.image (fun x => (q : ℤ) * x)



end PrimeGaps
end

section
/-! A simultaneous residue deletion saves one element. We mark every point
when a class is strictly cheaper than budget. Otherwise we mark exactly
the points lying in a class of minimum allowed size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {p a : ℕ}

def bucket (s : Finset ℤ) (p r : ℕ) := s.filter (fun x => res p x = r)







open scoped Classical in
noncomputable def marked (s : Finset ℤ) (p a : ℕ) : Finset ℤ :=
  s.filter fun x => ∃ r < p, (bucket s p r).card ≤ a ∧
                   ((bucket s p r).card < a ∨ x ∈ bucket s p r)





def Joint (s : Finset ℤ) (p q n : ℕ) : Prop :=
  ∃ t ⊆ s, t.card = n ∧ Miss t p ∧ Miss t q







end PrimeGaps
end

section
/-! Extracting 50 admissible offsets from arbitrary integer sets.
The continuation in each step handles every subset of the new size. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {m n p q : ℕ} {ps : List ℕ}

def Select (s : Finset ℤ) (ps : List ℕ) : Prop :=
  ∃ t ⊆ s, t.card = 50 ∧ ∀ p ∈ ps, Miss t p













def tailPrimes : List ℕ := [5,17,7,23,13,11,37,41,19,29,43,31,47]





def primes50 := 2 :: 3 :: tailPrimes











def Threshold (q r : ℕ) : Prop :=
  (q = 1 ∧ r = 295) ∨ (q = 2 ∧ r = 148) ∨ (q = 6 ∧ r = 99)







end PrimeGaps
end

section
/-! Difference-set transfer and quantitative lower density.
The uniform inequality with a fixed error D implies the stated lower
Banach density without any interchange of limits. -/
namespace PrimeGaps
open Finset
variable {E T : ℕ → Prop} {r q : ℕ}

def Hits (T : ℕ → Prop) (s : Finset ℤ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, x < y ∧ T (y - x).toNat

def Meets (k : ℕ) (T : ℕ → Prop) : Prop :=
  ∀ s : Finset ℤ, s.card = k → Admissible s → Hits T s

def DeltaStar (r : ℕ) (E : ℕ → Prop) : Prop :=
  ∀ s : Finset ℤ, s.card = r → Hits E s

def scaled (T : ℕ → Prop) (q : ℕ) (m : ℕ) : Prop := T (q * m)





def CoversAt (E : ℕ → Prop) (F : Finset ℕ) (n : ℕ) : Prop :=
  ∃ f ∈ F, f ≤ n ∧ (f = n ∨ E (n-f))

def Independent (E : ℕ → Prop) (F : Finset ℕ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → ¬ E (y-x)



open scoped Classical in
noncomputable def window (E : ℕ → Prop) (b L : ℕ) : Finset ℕ :=
  (Ioc b (b+L)).filter E







/-- A finite form of the lower Banach density estimate, uniform in b and L. -/
def UniformBound (E : ℕ → Prop) (k : ℕ) : Prop :=
  ∃ D : ℕ, ∀ b L : ℕ, L ≤ k * (window E b L).card + D




end PrimeGaps
end

section
/-! Congruence construction. Each new exclusion refines an arithmetic
progression by a fresh prime. Bézout's identity supplies the refinement.
No primality-distribution hypothesis is used in this file. -/
namespace PrimeGaps
open Finset

def ZPrime (x : ℤ) := 0 ≤ x ∧ x.toNat.Prime









def Clear (s : Finset ℤ) (q : ℕ) (b : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℤ, ∀ h ∈ s, ¬ (p:ℤ) ∣ (q:ℤ)*t + b + h






end PrimeGaps
end

section
/-! Plausible pairs. Counting each row to the left and right gives an
explicit O(N) error without summing a triangular array of floors. -/
namespace PrimeGaps
open Finset

structure Plausible (A : ℤ → ℤ → Prop) : Prop where
  shift : ∀ x y t : ℤ, A x y → A (x+t) (y+t)
  swap : ∀ x y : ℤ, A x y → A y x
  hit : ∀ s : Finset ℤ, s.card = 50 → Admissible s →
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ A x y

variable {A : ℤ → ℤ → Prop}





noncomputable def box (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
open scoped Classical in
noncomputable def row (A : ℤ → ℤ → Prop) (N : ℕ) (x : ℤ) := (box N).filter (A x)
noncomputable def square (A : ℤ → ℤ → Prop) (N : ℕ) :=
  ∑ x ∈ box N, (row A N x).card







def congr210 (x y : ℤ) : Prop := (210:ℤ) ∣ x-y








end PrimeGaps
end

section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}

def DHL (k : ℕ) : Prop :=
  ∀ (s : Finset ℤ) (q : ℕ) (b : ℤ), s.card = k → 0 < q → Clear s q b →
    ∀ L : ℤ, ∃ t : ℤ, L ≤ t ∧
      ∃ u ∈ s, ∃ v ∈ s, u < v ∧ ZPrime ((q:ℤ)*t+b+u) ∧ ZPrime ((q:ℤ)*t+b+v)

def NextPrime (p q : ℤ) : Prop :=
  ZPrime p ∧ ZPrime q ∧ p < q ∧ ∀ z : ℤ, p < z → z < q → ¬ ZPrime z

def PreGap (d : ℕ) : Prop :=
  ∀ M : ℕ, ∃ a b c : ℤ, NextPrime a b ∧ NextPrime b c ∧
    (M:ℤ) < b-a ∧ c-b = (d:ℤ)







def Block (B : Finset ℤ) (lo hi x : ℤ) (n : ℕ) : Prop :=
  ∀ e : ℤ, lo-n ≤ e → e ≤ hi+n → (ZPrime (x+e) ↔ e ∈ B)









end PrimeGaps
end

section
/-! Explicit witness tuples. The numerical certificates below use kernel
reduction, not a native decision oracle. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {q a k L : ℕ}



structure Tuple (s : Finset ℤ) (q k L : ℕ) : Prop where
  size : s.card = k
  scale : 0 < q
  bound : ∀ x ∈ s, 0 ≤ x ∧ x ≤ (L:ℤ)
  adm : Admissible (dilate q s)





set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def K246 : Finset ℤ :=
  ([0, 2, 3, 8, 15, 17, 18, 23, 24, 29,
    30, 32, 35, 39, 42, 44, 45, 47, 50, 53,
    54, 57, 59, 63, 65, 68, 72, 74, 75, 78,
    80, 84, 87, 89, 92, 95, 98, 99, 102, 105,
    107, 108, 110, 113, 114, 117, 119, 120, 122, 123] : List ℤ).toFinset

 def omit246 : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 2
  | 7 => 5
  | 11 => 10
  | 13 => 11
  | 17 => 1
  | 19 => 9
  | 23 => 5
  | 29 => 9
  | 31 => 14
  | 37 => 1
  | 41 => 1
  | 43 => 9
  | 47 => 18
  | _ => 0





def K510 : Finset ℤ :=
  ([0, 1, 2, 5, 7, 9, 10, 11, 12, 14,
    16, 19, 22, 24, 25, 26, 29, 30, 31, 32,
    35, 36, 37, 40, 42, 44, 45, 46, 49, 51,
    52, 54, 56, 57, 59, 64, 65, 66, 67, 70,
    71, 74, 75, 77, 79, 80, 81, 82, 84, 85] : List ℤ).toFinset

 def omit510 : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 5 => 3
  | 7 => 1
  | 11 => 3
  | 13 => 9
  | 17 => 7
  | 19 => 14
  | 23 => 1
  | 29 => 21
  | 31 => 7
  | 37 => 4
  | 41 => 3
  | 43 => 4
  | 47 => 1
  | _ => 0





def K348 : Finset ℤ :=
  ([0, 1, 2, 3, 5, 6, 7, 8, 10, 12,
    13, 16, 17, 20, 21, 22, 23, 27, 28, 30,
    31, 33, 35, 36, 38, 40, 41, 42, 43, 45,
    47, 51, 52, 55, 56, 57, 58] : List ℤ).toFinset

 def omit348 : ℕ → ℕ
  | 2 => 1
  | 3 => 1
  | 5 => 4
  | 7 => 3
  | 11 => 2
  | 13 => 1
  | 17 => 5
  | 19 => 14
  | 23 => 15
  | 29 => 3
  | 31 => 15
  | 37 => 2
  | 41 => 10
  | 43 => 2
  | 47 => 3
  | _ => 0









end PrimeGaps
end

section
/-! The density results as real limit inferiors. -/
namespace PrimeGaps
open Finset Filter Topology
noncomputable section

def windowRatio (E : ℕ → Prop) (L b : ℕ) : ℝ := ((window E b L).card : ℝ) / L

def lowerBanach (E : ℕ → Prop) : ℝ :=
  liminf (fun L : ℕ => ⨅ b : ℕ, windowRatio E L b) atTop

def boxRatio (A : ℤ → ℤ → Prop) (N : ℕ) : ℝ :=
  (square A N : ℝ) / (2 * (N:ℝ))^2

def pairDensity (A : ℤ → ℤ → Prop) : ℝ := liminf (boxRatio A) atTop

def delta250 : ℝ := ⨅ A : {A : ℤ → ℤ → Prop // Plausible A}, pairDensity A.val














end
end PrimeGaps
end

section
/-! A direct Ramsey argument gives the progression corollary with
the additional restriction that the first term equals the step. -/
namespace PrimeGaps
open Finset

def AllDiff (E : ℕ → Prop) (s : Finset ℤ) :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → E (y-x).toNat















end PrimeGaps
end

section
/-! Quantitative Chen isolation. The two analytic inputs are named propositions.
All counting is at natural cutoffs. The prime factors list counts multiplicity. -/
namespace PrimeGaps
open Finset Filter Real
noncomputable section

def Chen (p : ℕ) := p.Prime ∧ (p+2).primeFactorsList.length ≤ 2
def Composite (n : ℕ) := 1 < n ∧ ¬ n.Prime
def Isolated (p M : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ M →
    Composite (p-j) ∧ Composite (p+2+j)





open scoped Classical in
def chenAP (x Q : ℕ) := (range (x+1)).filter (fun p => Chen p ∧ Q ∣ p+1)
open scoped Classical in
def isolatedChen (x M : ℕ) := (range (x+1)).filter (fun p => Chen p ∧ Isolated p M)



/-- Only the residue -1 is needed from Lewulis, Corollary 1.4.
Using Q in the denominator weakens the bound with phi_2(Q). -/
def LewulisAP : Prop := ∀ A : ℝ, 0 < A → ∃ K : ℝ, 0 < K ∧
  ∀ᶠ n : ℕ in atTop, ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ (log n)^A →
    K * n ≤ ((chenAP n Q).card : ℝ) * Q * (log n)^2

/-- Upper half of the usual PNT asymptotic for the Chebyshev theta function. -/
def PrimorialPNT : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
    log (primorial m) ≤ (1+δ)*(m:ℝ)

def ChenLower (M : ℕ → ℕ) (B : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
    K * n / (log n)^B ≤ ((isolatedChen n (M n)).card : ℝ)







def margin (c : ℝ) (n : ℕ) := ⌊c * log (log n)⌋₊




end
end PrimeGaps
end

section
/-! Progressions, congruence restrictions, and recurrence. -/
namespace PrimeGaps
open Finset

/-- Finite Szemerédi theorem, only for positive reciprocal integer densities. -/
def Szemeredi : Prop :=
  ∀ k r : ℕ, 0 < r → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s : Finset ℕ,
    s ⊆ Ioc 0 N → N ≤ r * s.card →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ s







def Allowed (d u : ℕ) : Prop :=
  (d%6 = 0 ∧ (u=0 ∨ u=2 ∨ u=4)) ∨
  (d%6 = 2 ∧ (u=0 ∨ u=4)) ∨
  (d%6 = 4 ∧ (u=0 ∨ u=2))




end PrimeGaps
end


