-- Prove2me | solution 1 for ScatCaps.LinearSets.line_example
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T12:19:00.585044+00:00
-- url     : https://prove2.me/submissions/1411bfdd-0313-4723-b811-c3974c816778

import Mathlib
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model

set_option autoImplicit false

namespace SCLine
open ScatCaps.LinearSets

theorem main (K : Type*) [Field K] [Fintype K]
    (Fq : Subfield K) (q t r : ℕ)
    (hq : Nat.card Fq = q) (hK : Fintype.card K = q ^ t)
    (ht : 0 < t) (hr : 2 ≤ r) (heven : Even r) :
    ∃ U : Set (Fin r → K), IsFqSubspace Fq U ∧
      HasRank Fq U (r * t / 2) ∧ IsScattered Fq (⊤ : Subfield K) U := by
  classical
  obtain ⟨m, rfl⟩ := heven
  -- q ≥ 2
  have hq2 : 1 < q := by
    rw [← hq]
    have : Finite Fq := inferInstance
    haveI : Fintype Fq := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  -- Frobenius facts
  set p := ringChar K with hpdef
  haveI : CharP K p := ringChar.charP K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K p
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, -, hqk⟩ : ∃ k ≤ (n : ℕ), q = p ^ k := by
    rw [← Nat.dvd_prime_pow hp, ← hcard, hK]
    exact dvd_pow_self q (by omega)
  have hadd : ∀ a b : K, (a + b) ^ q = a ^ q + b ^ q := by
    intro a b; rw [hqk]; exact add_pow_char_pow a b p k
  have hfix : ∀ a : Fq, (a : K) ^ q = a := by
    intro a
    haveI : Fintype Fq := Fintype.ofFinite _
    have h1 : a ^ Fintype.card Fq = a := FiniteField.pow_card a
    rw [← Nat.card_eq_fintype_card, hq] at h1
    simpa using congrArg (fun z : Fq => (z : K)) h1
  have hfixed : ∀ c : K, c ^ q = c → c ∈ Fq := by
    intro c hc
    by_contra hcF
    let Z : Finset K := insert c (Finset.univ.filter (· ∈ Fq))
    have hZcard : Z.card = q + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hcF]), ← hq, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have hP := FiniteField.X_pow_card_sub_X_ne_zero K hq2
    have hsub : Z.val ⊆ (Polynomial.X ^ q - Polynomial.X : Polynomial K).roots := by
      intro a ha
      rw [Polynomial.mem_roots hP, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
      have ha' : a ∈ Z := ha
      rcases Finset.mem_insert.1 ha' with rfl | ha''
      · exact hc
      · have : a ∈ Fq := (Finset.mem_filter.1 ha'').2
        exact hfix ⟨a, this⟩
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq K hq2, hZcard] at this
    omega
  -- the map
  let φ : (Fin m → K) → (Fin (m + m) → K) := fun x j =>
    if h : (j : ℕ) < m then x ⟨j, h⟩ else (x ⟨(j : ℕ) - m, by omega⟩) ^ q
  have hφlo : ∀ x (j : Fin m), φ x ⟨j, by omega⟩ = x j := by
    intro x j
    simp only [φ, dif_pos j.2]
  have hφhi : ∀ x (j : Fin m), φ x ⟨m + j, by omega⟩ = (x j) ^ q := by
    intro x j
    simp only [φ]
    rw [dif_neg (by simp)]
    congr 3
    simp
  have hinj : Function.Injective φ := by
    intro x y h
    funext j
    rw [← hφlo x j, ← hφlo y j, h]
  refine ⟨Set.range φ, ⟨⟨0, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · funext j
    simp only [φ, Pi.zero_apply]
    split_ifs
    · rfl
    · exact zero_pow (by omega)
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    funext j
    simp only [φ, Pi.add_apply]
    split_ifs
    · rfl
    · exact hadd _ _
  · rintro a _ ⟨x, rfl⟩
    refine ⟨(a : K) • x, ?_⟩
    funext j
    simp only [φ, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · rfl
    · rw [mul_pow, hfix]
  · unfold HasRank
    rw [Nat.card_range_of_injective hinj, Nat.card_fun, Nat.card_eq_fintype_card, hK, hq,
      Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_mul]
    congr 1
    have : (m + m) * t = 2 * (m * t) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  · rintro _ ⟨x, rfl⟩ hu c ⟨y, hy⟩
    obtain ⟨j0, hj0⟩ : ∃ j0, x j0 ≠ 0 := by
      by_contra hc
      push_neg at hc
      apply hu
      have : x = 0 := funext hc
      rw [this]
      funext j
      simp only [φ, Pi.zero_apply]
      split_ifs
      · rfl
      · exact zero_pow (by omega)
    have h1 := congrFun hy ⟨j0, by omega⟩
    have h2 := congrFun hy ⟨m + j0, by omega⟩
    rw [hφlo] at h1
    rw [hφhi] at h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [hφlo] at h1
    rw [hφhi, h1, mul_pow] at h2
    have hxq : (x j0) ^ q ≠ 0 := pow_ne_zero _ hj0
    have hcc : (c : K) ^ q = c := mul_right_cancel₀ hxq h2
    exact hfixed _ hcc

end SCLine

open ScatCaps.LinearSets in
theorem solution (K : Type*) [Field K] [Fintype K]
    (Fq : Subfield K) (q t r : ℕ)
    (hq : Nat.card Fq = q) (hK : Fintype.card K = q ^ t)
    (ht : 0 < t) (hr : 2 ≤ r) (heven : Even r) :
    ∃ U : Set (Fin r → K), IsFqSubspace Fq U ∧
      HasRank Fq U (r * t / 2) ∧ IsScattered Fq (⊤ : Subfield K) U :=
  SCLine.main K Fq q t r hq hK ht hr heven

#print axioms solution
