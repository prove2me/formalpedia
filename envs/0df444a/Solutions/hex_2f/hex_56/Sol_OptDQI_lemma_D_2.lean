-- Prove2me | solution 1 for OptDQI.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:12:22.922217+00:00
-- url     : https://prove2.me/submissions/a67fc964-7a46-4e0c-8a84-305cdb1a3409

import Mathlib
import Definitions.hex_81.hex_b7.Def_OptDQI_PEEA

open OptDQI
open Polynomial

namespace PEEAAux

variable {F : Type*} [Field F]

lemma degZ_of_ne {p : F[X]} (h : p ≠ 0) : degZ p = (p.natDegree : ℤ) := by
  unfold degZ; rw [if_neg h]

lemma degZ_zero : degZ (0 : F[X]) = -1 := by
  unfold degZ; rw [if_pos rfl]

lemma neg_one_le_degZ (p : F[X]) : -1 ≤ degZ p := by
  unfold degZ
  split_ifs
  · exact le_rfl
  · have : (0 : ℤ) ≤ (p.natDegree : ℤ) := Int.natCast_nonneg _
    omega

lemma ne_zero_of_degZ_lt {p q : F[X]} (h : degZ q < degZ p) : p ≠ 0 := by
  intro hp
  rw [hp, degZ_zero] at h
  have := neg_one_le_degZ q
  omega

/-- The remainder has smaller degree than the divisor. -/
lemma degZ_mod_lt (p : F[X]) {q : F[X]} (hq : q ≠ 0) : degZ (p % q) < degZ q := by
  rw [degZ_of_ne hq]
  by_cases hm : p % q = 0
  · rw [hm, degZ_zero]
    have : (0 : ℤ) ≤ (q.natDegree : ℤ) := Int.natCast_nonneg _
    omega
  · rw [degZ_of_ne hm]
    have := Polynomial.natDegree_lt_natDegree hm (Polynomial.degree_mod_lt p hq)
    exact_mod_cast this

/-- Degree of the quotient. -/
lemma degZ_div {p q : F[X]} (hq : q ≠ 0) (h : degZ q < degZ p) :
    degZ (p / q) = degZ p - degZ q := by
  have hp : p ≠ 0 := ne_zero_of_degZ_lt h
  rw [degZ_of_ne hq, degZ_of_ne hp] at h ⊢
  have hlt : q.natDegree < p.natDegree := by exact_mod_cast h
  have hdeg : q.degree ≤ p.degree := by
    rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hp]
    exact_mod_cast hlt.le
  have hdiv : p / q ≠ 0 := by
    rw [Ne, Polynomial.div_eq_zero_iff hq]
    exact not_lt.mpr hdeg
  have hadd := Polynomial.degree_add_div hq hdeg
  rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hdiv,
    Polynomial.degree_eq_natDegree hp] at hadd
  have hnat : q.natDegree + (p / q).natDegree = p.natDegree := by exact_mod_cast hadd
  rw [degZ_of_ne hdiv]
  omega

lemma sum_Icc_telescope (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (g (i - 1) - g i) = g 0 - g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_Icc_telescope' (g : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (g i - g (i + 1)) = g 1 - g (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

lemma le_sum_Icc (c : ℕ → ℤ) (k : ℕ) (hc : ∀ i ∈ Finset.Icc 1 k, 1 ≤ c i) :
    (k : ℤ) ≤ ∑ i ∈ Finset.Icc 1 k, c i := by
  have h := Finset.sum_le_sum hc
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h
  exact h

/-- One Euclidean step preserves coprimality. -/
lemma isCoprime_mod {a b : F[X]} (h : IsCoprime a b) : IsCoprime b (a % b) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u * (a / b) + v, u, ?_⟩
  have hdm := EuclideanDomain.div_add_mod a b
  linear_combination huv + u * hdm

lemma isCoprime_peeaSeq (A B : F[X]) (h : IsCoprime A B) :
    ∀ j, IsCoprime (peeaSeq A B j) (peeaSeq A B (j + 1)) := by
  intro j
  induction j with
  | zero => simpa [peeaSeq] using h
  | succ j ih =>
    have := isCoprime_mod ih
    simpa [peeaSeq] using this

end PEEAAux

open PEEAAux in
theorem solution {F : Type*} [Field F] [Fintype F] (A B : F[X]) (n : ℕ)
    (hA : degZ A = n) (hB : degZ B < n) (k : ℕ) (hrun : ∀ i < k, peeaSeq A B (i + 1) ≠ 0) :
    ((k : ℤ) ≤ Dsum A B k ∧ (k : ℤ) ≤ Ssum A B k ∧
      Dsum A B k = n - degZ (peeaSeq A B k) ∧
      Ssum A B k = degZ B - degZ (peeaSeq A B (k + 1))) ∧
    (IsCoprime A B → IsFullRun A B k → Dsum A B k = n ∧ Ssum A B k ≤ n) := by
  -- strict decrease of the remainder degrees along the run
  have hdec : ∀ j ≤ k, degZ (peeaSeq A B (j + 1)) < degZ (peeaSeq A B j) := by
    intro j hj
    cases j with
    | zero =>
      show degZ B < degZ A
      rw [hA]; exact hB
    | succ m =>
      have hne : peeaSeq A B (m + 1) ≠ 0 := hrun m (by omega)
      show degZ (peeaSeq A B m % peeaSeq A B (m + 1)) < degZ (peeaSeq A B (m + 1))
      exact degZ_mod_lt _ hne
  -- quotient degrees
  have hquot : ∀ i ∈ Finset.Icc 1 k,
      quotDeg A B i = degZ (peeaSeq A B (i - 1)) - degZ (peeaSeq A B i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have hne : peeaSeq A B (m + 1) ≠ 0 := hrun m (by omega)
    have hlt := hdec m (by omega)
    show degZ (peeaSeq A B m / peeaSeq A B (m + 1)) = _
    rw [degZ_div hne hlt, Nat.add_sub_cancel]
  have hred : ∀ i ∈ Finset.Icc 1 k,
      degRed A B i = degZ (peeaSeq A B i) - degZ (peeaSeq A B (i + 1)) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rfl
  have hD : Dsum A B k = n - degZ (peeaSeq A B k) := by
    unfold Dsum
    rw [Finset.sum_congr rfl hquot, sum_Icc_telescope (fun j => degZ (peeaSeq A B j)) k]
    show degZ A - _ = _
    rw [hA]
  have hS : Ssum A B k = degZ B - degZ (peeaSeq A B (k + 1)) := by
    unfold Ssum
    rw [Finset.sum_congr rfl hred, sum_Icc_telescope' (fun j => degZ (peeaSeq A B j)) k]
    rfl
  have hDk : (k : ℤ) ≤ Dsum A B k := by
    unfold Dsum
    apply le_sum_Icc
    intro i hi
    rw [hquot i hi]
    have hi' := Finset.mem_Icc.mp hi
    have := hdec (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    omega
  have hSk : (k : ℤ) ≤ Ssum A B k := by
    unfold Ssum
    apply le_sum_Icc
    intro i hi
    rw [hred i hi]
    have hi' := Finset.mem_Icc.mp hi
    have := hdec i hi'.2
    omega
  refine ⟨⟨hDk, hSk, hD, hS⟩, ?_⟩
  intro hcop hfull
  have hzero : peeaSeq A B (k + 1) = 0 := hfull.1
  have hc := isCoprime_peeaSeq A B hcop k
  rw [hzero] at hc
  have hunit : IsUnit (peeaSeq A B k) := isCoprime_zero_right.mp hc
  have hne : peeaSeq A B k ≠ 0 := hunit.ne_zero
  have hdeg0 : degZ (peeaSeq A B k) = 0 := by
    rw [degZ_of_ne hne, Polynomial.natDegree_eq_zero_of_isUnit hunit]
    rfl
  refine ⟨by rw [hD, hdeg0, sub_zero], ?_⟩
  rw [hS, hzero, degZ_zero]
  omega
