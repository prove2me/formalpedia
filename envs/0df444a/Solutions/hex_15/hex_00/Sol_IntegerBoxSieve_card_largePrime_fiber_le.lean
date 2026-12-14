-- Prove2me | solution 1 for IntegerBoxSieve.card_largePrime_fiber_le
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:19:12.798677+00:00
-- url     : https://prove2.me/submissions/8dc996a0-4f8a-41ad-bc7a-f4e6f88634fa

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Theorems.hex_be.hex_c1.Thm_IntegerBoxSieve_card_dvd_eval_le_of_large_prime

set_option autoImplicit false


section



namespace IntegerBoxSieve

open scoped Classical

/-- The number of distinct prime factors at least `b` is bounded by
any exponent `d` for which the integer is at most `b^d`. -/
private theorem card_large_primeFactors_le {a b d : ℕ} (ha : 0 < a) (hb : 1 < b) (h : a ≤ b^d) :
    (a.primeFactors.filter fun p => b ≤ p).card ≤ d := by
  let P := a.primeFactors.filter fun p => b ≤ p
  have hprod : ∏ p ∈ P, p ∣ a :=
    (Finset.prod_dvd_prod_of_subset P a.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd a)
  apply (Nat.pow_le_pow_iff_right hb).mp
  calc
    b ^ P.card = ∏ _ ∈ P, b := by simp
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
    _ ≤ a := Nat.le_of_dvd ha hprod
    _ ≤ b^d := h





/-- A sufficiently large prime divisor of the eliminant at a fixed
base point is one of a bounded number of primes. Each such prime
contributes at most the univariate degree to the fiber. -/
theorem _root_.solution (A : Polynomial ℤ) (E : ℤ) (N k : ℕ)
    (hN : 0 < N) (hE : E ≠ 0) (hgrowth : E.natAbs ≤ (N+1)^k)
    (hcoeff : A.leadingCoeff.natAbs ≤ 2*N) (hA : A.leadingCoeff ≠ 0) :
    (((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t =>
      ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E ∧ (p : ℤ) ∣ A.eval t).card) ≤
      k * A.natDegree := by
  classical
  let P := E.natAbs.primeFactors.filter fun p => 2*N < p
  let S (p : ℕ) := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t => (p : ℤ) ∣ A.eval t
  have hsub : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun t =>
      ∃ p : ℕ, 2*N < p ∧ p.Prime ∧ (p : ℤ) ∣ E ∧ (p : ℤ) ∣ A.eval t) ⊆ P.biUnion S := by
    intro t ht
    obtain ⟨ht, p,hp,hprime,hdE,hdA⟩ := Finset.mem_filter.mp ht
    have hp' := Nat.mem_primeFactors.mpr
      ⟨hprime,Int.natCast_dvd.mp hdE,Int.natAbs_ne_zero.mpr hE⟩
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨hp',hp⟩,Finset.mem_filter.mpr ⟨ht,hdA⟩⟩
  have hP : P.card ≤ k := by
    refine (Finset.card_le_card (t := E.natAbs.primeFactors.filter (fun p => N+1 ≤ p)) ?_).trans
      (card_large_primeFactors_le (Int.natAbs_pos.mpr hE) (by omega) hgrowth)
    intro p hp
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,by omega⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul P S A.natDegree
    (fun p hp => ?_)).trans (Nat.mul_le_mul_right _ hP))
  obtain ⟨hprime,hp⟩ := Finset.mem_filter.mp hp
  refine card_dvd_eval_le_of_large_prime A p N (Nat.prime_of_mem_primeFactors hprime) hp ?_
  intro hd
  have h := Int.natAbs_le_of_dvd_ne_zero hd hA
  simp only [Int.natAbs_natCast] at h
  omega



end IntegerBoxSieve

end
