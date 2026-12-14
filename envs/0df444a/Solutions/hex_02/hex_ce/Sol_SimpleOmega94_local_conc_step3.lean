-- Prove2me | solution 1 for SimpleOmega94.local_conc_step3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T16:25:14.291845+00:00
-- url     : https://prove2.me/submissions/88672224-0de8-4ec2-9311-97138872d483

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Theorems.hex_1b.hex_b9.Thm_SimpleOmega94_local_conc_step1
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep3

/-! ## Section 1: Part (3a) — Schur-nonvanishing constant-size finite field `k₁` -/

private def schurDenom (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ} :
    List (Fin ν) → Polynomial (ZMod p)
  | [] => 1
  | a :: rest =>
    (∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1)) *
      schurDenom p rest

private def schurPoly (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ} :
    List (Fin ν) → Polynomial (ZMod p)
  | [] => 1
  | [_] => 0
  | a :: rest =>
    ∑ k : Fin rest.length,
      Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) *
      (∏ j : Fin rest.length,
        if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) *
      (∏ j : Fin rest.length,
        if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
      (∏ j : Fin rest.length,
        if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1) *
      schurPoly p (rest.eraseIdx k.1)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons, List.length_eraseIdx_of_lt k.2]
  omega

private lemma natDegree_sum_lt_of_forall_lt {R : Type} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) (hd : 0 < d)
    (h : ∀ i ∈ s, (f i).natDegree < d) :
    (∑ i ∈ s, f i).natDegree < d := by
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort s (· ≤ ·)
  have hne := Finset.sort_nodup s (· ≤ ·)
  exact (hle.and hne).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma finset_sum_eq_sort_sum {α M : Type*} [LinearOrder α] [AddCommMonoid M]
    (s : Finset α) (f : α → M) :
    ∑ x ∈ s, f x = ((s.sort (· ≤ ·)).map f).sum := by
  change (Multiset.map f s.val).sum = (List.map f (s.sort (· ≤ ·))).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]

private lemma finset_prod_eq_sort_prod {α M : Type*} [LinearOrder α] [CommMonoid M]
    (s : Finset α) (f : α → M) :
    ∏ x ∈ s, f x = ((s.sort (· ≤ ·)).map f).prod := by
  change (Multiset.map f s.val).prod = (List.map f (s.sort (· ≤ ·))).prod
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]

private lemma list_sum_eq_fin_sum {M : Type*} [AddCommMonoid M] :
    ∀ (l : List M), l.sum = ∑ i : Fin l.length, l.get i
  | [] => by simp
  | a :: rest => by
    rw [List.sum_cons]
    change a + rest.sum = ∑ i : Fin (rest.length + 1), (a :: rest).get i
    rw [Fin.sum_univ_succ]
    congr 1
    exact list_sum_eq_fin_sum rest

private lemma list_prod_eq_fin_prod {M : Type*} [CommMonoid M] :
    ∀ (l : List M), l.prod = ∏ i : Fin l.length, l.get i
  | [] => by simp
  | a :: rest => by
    rw [List.prod_cons]
    change a * rest.prod = ∏ i : Fin (rest.length + 1), (a :: rest).get i
    rw [Fin.prod_univ_succ]
    congr 1
    exact list_prod_eq_fin_prod rest

private def oddPosSum {ν : ℕ} (l : List (Fin ν)) : ℕ :=
  ∑ r : Fin (l.length / 2), (l.get ⟨2 * r.1 + 1, by omega⟩).1

private lemma monic_X_pow_sub_X_pow {R : Type} [CommRing R] [Nontrivial R]
    {a b : ℕ} (hab : a < b) :
    (Polynomial.X ^ b - Polynomial.X ^ a : Polynomial R).Monic ∧
      (Polynomial.X ^ b - Polynomial.X ^ a : Polynomial R).natDegree = b := by
  have hlt : (Polynomial.X ^ a : Polynomial R).degree < (Polynomial.X ^ b : Polynomial R).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact_mod_cast hab
  have hmon : (Polynomial.X ^ b - Polynomial.X ^ a : Polynomial R).Monic :=
    (Polynomial.monic_X_pow b).sub_of_left hlt
  have hdeg : (Polynomial.X ^ b - Polynomial.X ^ a : Polynomial R).natDegree = b := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow b
    · rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow, Polynomial.natDegree_X_pow]
      exact hab
  exact ⟨hmon, hdeg⟩

private lemma schurDenom_monic_deg (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ} :
    ∀ (l : List (Fin ν)), l.Pairwise (· < ·) →
      (schurDenom p l).Monic ∧
      (schurDenom p l).natDegree ≤ l.length * l.length * ν := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨Polynomial.monic_one, by simp [schurDenom]⟩
  | cons a rest ih =>
    intro hpw
    rw [List.pairwise_cons] at hpw
    obtain ⟨ha, hrest⟩ := hpw
    obtain ⟨hmon_r, hdeg_r⟩ := ih hrest
    have hfac : ∀ j : Fin rest.length,
        (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p)).Monic ∧
        (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p)).natDegree =
          (rest.get j).1 := fun j =>
      monic_X_pow_sub_X_pow (ha (rest.get j) (List.get_mem _ _))
    have hmon_prod : (∏ j : Fin rest.length,
        (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => (hfac j).1
    have hdeg_prod : (∏ j : Fin rest.length,
        (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))).natDegree =
        ∑ j : Fin rest.length, (rest.get j).1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => (hfac j).1]
      exact Finset.sum_congr rfl fun j _ => (hfac j).2
    refine ⟨hmon_prod.mul hmon_r, ?_⟩
    show ((∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))) *
      schurDenom p rest).natDegree ≤ _
    rw [Polynomial.natDegree_mul hmon_prod.ne_zero hmon_r.ne_zero, hdeg_prod]
    have hsum_le : ∑ j : Fin rest.length, (rest.get j).1 ≤ rest.length * ν := by
      calc
        ∑ j : Fin rest.length, (rest.get j).1 ≤ ∑ _j : Fin rest.length, ν :=
          Finset.sum_le_sum fun j _ => le_of_lt (rest.get j).2
        _ = rest.length * ν := by simp
    simp only [List.length_cons]
    nlinarith

private lemma schurDenom_eraseIdx (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ} :
    ∀ (l : List (Fin ν)) (k : Fin l.length),
      schurDenom p l =
        (∏ j : Fin l.length,
          if j.1 < k.1 then (Polynomial.X ^ (l.get k).1 - Polynomial.X ^ (l.get j).1) else 1) *
        (∏ j : Fin l.length,
          if k.1 < j.1 then (Polynomial.X ^ (l.get j).1 - Polynomial.X ^ (l.get k).1) else 1) *
        schurDenom p (l.eraseIdx k.1) := by
  intro l
  induction l with
  | nil => intro k; exact Fin.elim0 k
  | cons a rest ih =>
    intro k
    cases k using Fin.cases with
    | zero =>
      simp only [schurDenom]
      have h1 : (∏ j : Fin (a :: rest).length,
          if j.1 < (0 : Fin (a :: rest).length).1 then
            (Polynomial.X ^ ((a :: rest).get 0).1 - Polynomial.X ^ ((a :: rest).get j).1 :
              Polynomial (ZMod p)) else 1) = 1 :=
        Finset.prod_eq_one fun j _ => by simp
      have h2 : (∏ j : Fin (a :: rest).length,
          if (0 : Fin (a :: rest).length).1 < j.1 then
            (Polynomial.X ^ ((a :: rest).get j).1 - Polynomial.X ^ ((a :: rest).get 0).1 :
              Polynomial (ZMod p)) else 1) =
          ∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) := by
        change (∏ j : Fin (rest.length + 1), _) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j _ => ?_
        simp
      rw [h1, one_mul, h2]
      simp
    | succ k' =>
      simp only [List.eraseIdx_cons_succ, schurDenom, Fin.val_succ]
      rw [ih k']
      have hlt_split :
          (∏ j : Fin (a :: rest).length,
            if j.1 < k'.1 + 1 then (Polynomial.X ^ ((a :: rest).get k'.succ).1 -
              Polynomial.X ^ ((a :: rest).get j).1 : Polynomial (ZMod p)) else 1) =
          (Polynomial.X ^ (rest.get k').1 - Polynomial.X ^ a.1) *
          (∏ j : Fin rest.length,
            if j.1 < k'.1 then (Polynomial.X ^ (rest.get k').1 - Polynomial.X ^ (rest.get j).1) else 1) := by
        change (∏ j : Fin (rest.length + 1), _) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ,
          add_lt_add_iff_right]
        rfl
      have hgt_split :
          (∏ j : Fin (a :: rest).length,
            if k'.1 + 1 < j.1 then (Polynomial.X ^ ((a :: rest).get j).1 -
              Polynomial.X ^ ((a :: rest).get k'.succ).1 : Polynomial (ZMod p)) else 1) =
          (∏ j : Fin rest.length,
            if k'.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k').1) else 1) := by
        change (∏ j : Fin (rest.length + 1), _) = _
        rw [Fin.prod_univ_succ]
        simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, one_mul, Fin.val_succ,
          add_lt_add_iff_right]
        rfl
      have hprod_erase :
          (∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))) =
          (Polynomial.X ^ (rest.get k').1 - Polynomial.X ^ a.1) *
          (∏ j : Fin (rest.eraseIdx k'.1).length,
            (Polynomial.X ^ ((rest.eraseIdx k'.1).get j).1 - Polynomial.X ^ a.1)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k')]
        congr 1
        have hlen : (rest.eraseIdx k'.1).length = rest.length - 1 :=
          List.length_eraseIdx_of_lt k'.2
        let e : Fin (rest.eraseIdx k'.1).length ≃ ↥(Finset.univ.erase k') :=
          { toFun := fun i =>
              if h : i.1 < k'.1 then
                ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, Finset.mem_univ _⟩⟩
              else
                ⟨⟨i.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, Finset.mem_univ _⟩⟩
            invFun := fun ⟨j, hj⟩ =>
              if h : j.1 < k'.1 then ⟨j.1, by omega⟩
              else ⟨j.1 - 1, by have : j.1 ≠ k'.1 := fun heq => (Finset.ne_of_mem_erase hj) (Fin.ext heq); omega⟩
            left_inv := fun i => by
              apply Fin.ext
              by_cases h : i.1 < k'.1
              · simp only [dif_pos h]
              · simp only [dif_neg h]
                have h2 : ¬ i.1 + 1 < k'.1 := by omega
                simp only [dif_neg h2]
                omega
            right_inv := fun ⟨j, hj⟩ => by
              have hne : j.1 ≠ k'.1 := fun heq => (Finset.ne_of_mem_erase hj) (Fin.ext heq)
              apply Subtype.ext; apply Fin.ext
              by_cases h : j.1 < k'.1
              · simp only [dif_pos h]
              · simp only [dif_neg h]
                have h2 : ¬ j.1 - 1 < k'.1 := by omega
                simp only [dif_neg h2]
                omega }
        rw [← Finset.prod_coe_sort (Finset.univ.erase k')]
        refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
        have hget : (rest.eraseIdx k'.1).get i =
            rest.get (if h : i.1 < k'.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩) := by
          simp only [List.get_eq_getElem, List.getElem_eraseIdx]
          split_ifs with h <;> rfl
        rw [hget]
        by_cases h : i.1 < k'.1 <;> simp [e, h]
      rw [hlt_split, hgt_split, hprod_erase]
      ring

private lemma oddPosSum_cons_cons {ν : ℕ} (a b : Fin ν) (rest : List (Fin ν)) :
    oddPosSum (a :: b :: rest) = b.1 + oddPosSum rest := by
  unfold oddPosSum
  have hlen : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by
    simp only [List.length_cons]; omega
  let e : Fin ((a :: b :: rest).length / 2) ≃ Fin (rest.length / 2 + 1) :=
    finCongr hlen
  rw [Fintype.sum_equiv e _ (fun r : Fin (rest.length / 2 + 1) =>
      ((a :: b :: rest).get ⟨2 * r.1 + 1, by simp only [List.length_cons]; omega⟩).1)
      (fun r => by simp [e, List.get_eq_getElem])]
  rw [Fin.sum_univ_succ]
  congr 1

private lemma oddPosSum_eraseIdx_gt {ν : ℕ} :
    ∀ (m : ℕ) (rest : List (Fin ν)) (hlen : rest.length = 2 * m + 1), rest.Pairwise (· < ·) →
      ∀ k : Fin rest.length, 0 < k.1 →
        (rest.get ⟨0, by omega⟩).1 + oddPosSum (rest.eraseIdx 0) <
          (rest.get k).1 + oddPosSum (rest.eraseIdx k.1) := by
  intro m
  induction m with
  | zero =>
    intro rest hlen _ k hk
    have := k.2
    omega
  | succ m ih =>
    intro rest hlen hpw k hk
    rcases rest with _ | ⟨b₀, _ | ⟨b₁, rest'⟩⟩
    · simp at hlen
    · simp at hlen
    · have hlen' : rest'.length = 2 * m + 1 := by simp at hlen; omega
      rw [List.pairwise_cons] at hpw
      obtain ⟨hb0, hpw1⟩ := hpw
      rw [List.pairwise_cons] at hpw1
      obtain ⟨hb1, hpw'⟩ := hpw1
      have hb01 : b₀.1 < b₁.1 := hb0 b₁ (List.mem_cons_self ..)
      have h0_eq : ((b₀ :: b₁ :: rest').get ⟨0, by omega⟩).1 +
          oddPosSum ((b₀ :: b₁ :: rest').eraseIdx 0) =
          b₀.1 + oddPosSum (b₁ :: rest') := rfl
      rw [h0_eq]
      by_cases hk1 : k.1 = 1
      · have hget1 : (b₀ :: b₁ :: rest').get k = b₁ := by
          simp only [List.get_eq_getElem, hk1]; rfl
        have her1 : (b₀ :: b₁ :: rest').eraseIdx k.1 = b₀ :: rest' := by
          rw [hk1]; rfl
        have hodd_eq : oddPosSum (b₀ :: rest') = oddPosSum (b₁ :: rest') := by
          unfold oddPosSum
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [List.get_eq_getElem]
        rw [hget1, her1, hodd_eq]
        omega
      · have hk_ge2 : 2 ≤ k.1 := by omega
        let k' : ℕ := k.1 - 2
        have hk_eq : k.1 = k' + 2 := by omega
        have hk'_lt : k' < rest'.length := by
          have := k.2; simp at this; omega
        have hgetk : (b₀ :: b₁ :: rest').get k = rest'.get ⟨k', hk'_lt⟩ := by
          simp only [List.get_eq_getElem, hk_eq]; rfl
        have herk : (b₀ :: b₁ :: rest').eraseIdx k.1 = b₀ :: b₁ :: (rest'.eraseIdx k') := by
          rw [hk_eq]; rfl
        rw [hgetk, herk, oddPosSum_cons_cons]
        have hrest_head : oddPosSum (b₁ :: rest') =
            (rest'.get ⟨0, by omega⟩).1 + oddPosSum (rest'.eraseIdx 0) := by
          rcases rest' with _ | ⟨c₀, rest''⟩
          · simp at hlen'
          · simp only [List.eraseIdx_zero, List.tail_cons, oddPosSum_cons_cons]; rfl
        rw [hrest_head]
        by_cases hk'0 : k' = 0
        · have heq0 : (⟨k', hk'_lt⟩ : Fin rest'.length) = ⟨0, by omega⟩ := Fin.ext hk'0
          rw [heq0, hk'0]
          omega
        · have hih := ih rest' hlen' hpw' ⟨k', hk'_lt⟩ (by simp; omega)
          simp only at hih
          omega

private lemma schurPoly_dom (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ} :
    ∀ (m : ℕ) (l : List (Fin ν)), l.length = 2 * m → l.Pairwise (· < ·) →
      schurPoly p l ≠ 0 ∧
      (schurPoly p l).natDegree + oddPosSum l = (schurDenom p l).natDegree ∧
      (schurPoly p l).leadingCoeff = (-1 : ZMod p) ^ m := by
  intro m
  induction m with
  | zero =>
    intro l hlen _
    cases l with
    | nil =>
      rw [schurPoly]
      refine ⟨one_ne_zero, ?_, by simp⟩
      simp [schurDenom, oddPosSum]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro l hlen hpw
    rcases l with _ | ⟨a, rest⟩
    · simp at hlen
    · have hlen_r : rest.length = 2 * m + 1 := by simp at hlen; omega
      have hpw_cons := List.pairwise_cons.mp hpw
      obtain ⟨ha, hpw_r⟩ := hpw_cons
      have hterm : ∀ k : Fin rest.length,
          let term : Polynomial (ZMod p) :=
            Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) *
            (∏ j : Fin rest.length,
              if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) *
            (∏ j : Fin rest.length,
              if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
            (∏ j : Fin rest.length,
              if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1) *
            schurPoly p (rest.eraseIdx k.1)
          term ≠ 0 ∧
          term.natDegree + (rest.get k).1 + oddPosSum (rest.eraseIdx k.1) =
            (schurDenom p (a :: rest)).natDegree ∧
          term.leadingCoeff = (-1 : ZMod p) ^ (k.1 + 1 + m) := by
        intro k term
        have her_len : (rest.eraseIdx k.1).length = 2 * m := by
          rw [List.length_eraseIdx_of_lt k.2]; omega
        have her_pw : (rest.eraseIdx k.1).Pairwise (· < ·) :=
          hpw_r.sublist (List.eraseIdx_sublist _ _)
        obtain ⟨hsp_ne, hsp_deg, hsp_lc⟩ := ih (rest.eraseIdx k.1) her_len her_pw
        have hc_ne : (-1 : ZMod p) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
        have hmon1 : (∏ j : Fin rest.length,
            if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))
            else 1).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => by
            split_ifs
            · exact (monic_X_pow_sub_X_pow (ha _ (List.get_mem _ _))).1
            · exact Polynomial.monic_one
        have hmon2 : (∏ j : Fin rest.length,
            if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1 :
              Polynomial (ZMod p)) else 1).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => by
            split_ifs with hlt
            · exact (monic_X_pow_sub_X_pow (List.pairwise_iff_get.mp hpw_r j k hlt)).1
            · exact Polynomial.monic_one
        have hmon3 : (∏ j : Fin rest.length,
            if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1 :
              Polynomial (ZMod p)) else 1).Monic :=
          Polynomial.monic_prod_of_monic _ _ fun j _ => by
            split_ifs with hlt
            · exact (monic_X_pow_sub_X_pow (List.pairwise_iff_get.mp hpw_r k j hlt)).1
            · exact Polynomial.monic_one
        have hmon123 : ((∏ j : Fin rest.length,
            if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))
            else 1) *
            (∏ j : Fin rest.length,
              if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
            (∏ j : Fin rest.length,
              if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1)).Monic :=
          (hmon1.mul hmon2).mul hmon3
        have hC_ne : (Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) : Polynomial (ZMod p)) ≠ 0 :=
          Polynomial.C_ne_zero.mpr hc_ne
        have hterm_eq : term =
            Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) *
            (((∏ j : Fin rest.length,
              if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))
              else 1) *
              (∏ j : Fin rest.length,
                if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
              (∏ j : Fin rest.length,
                if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1)) *
            schurPoly p (rest.eraseIdx k.1)) := by
          dsimp only [term]; ring
        have hne : term ≠ 0 := by
          rw [hterm_eq]
          exact mul_ne_zero hC_ne (mul_ne_zero hmon123.ne_zero hsp_ne)
        have hlc : term.leadingCoeff = (-1 : ZMod p) ^ (k.1 + 1 + m) := by
          rw [hterm_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              Polynomial.leadingCoeff_mul, hmon123.leadingCoeff, one_mul, hsp_lc, ← pow_add]
        have hdeg_denom_split :
            (schurDenom p (a :: rest)).natDegree =
              (rest.get k).1 +
              ((∏ j : Fin rest.length,
                if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))
                else 1) *
               (∏ j : Fin rest.length,
                if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
               (∏ j : Fin rest.length,
                if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1)).natDegree +
              (schurDenom p (rest.eraseIdx k.1)).natDegree := by
          have hden_eq : schurDenom p (a :: rest) =
              (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ a.1) *
              (((∏ j : Fin rest.length,
                if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))
                else 1) *
               (∏ j : Fin rest.length,
                if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
               (∏ j : Fin rest.length,
                if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1)) *
              schurDenom p (rest.eraseIdx k.1)) := by
            have h1 : schurDenom p (a :: rest) =
                (∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1)) *
                schurDenom p rest := rfl
            have h2 : (∏ j : Fin rest.length,
                (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))) =
                (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ a.1) *
                (∏ j : Fin rest.length,
                  if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
              congr 1
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              refine Finset.prod_congr ?_ fun _ _ => rfl
              ext j; simp [Finset.mem_erase]
            rw [h1, h2, schurDenom_eraseIdx p rest k]
            ring
          have hmon_k := monic_X_pow_sub_X_pow (R := ZMod p) (ha (rest.get k) (List.get_mem _ k))
          have hmon_er := (schurDenom_monic_deg p (rest.eraseIdx k.1) her_pw).1
          rw [hden_eq, Polynomial.natDegree_mul hmon_k.1.ne_zero (hmon123.mul hmon_er).ne_zero,
              Polynomial.natDegree_mul hmon123.ne_zero hmon_er.ne_zero, hmon_k.2]
          omega
        have hdeg_term : term.natDegree + (rest.get k).1 + oddPosSum (rest.eraseIdx k.1) =
            (schurDenom p (a :: rest)).natDegree := by
          rw [hterm_eq, Polynomial.natDegree_C_mul hc_ne,
              Polynomial.natDegree_mul hmon123.ne_zero hsp_ne, hdeg_denom_split]
          omega
        exact ⟨hne, hdeg_term, hlc⟩
      -- Split `schurPoly p (a :: rest)` into `k = 0` plus `k ≠ 0`
      let k0 : Fin rest.length := ⟨0, by omega⟩
      let fTerm : Fin rest.length → Polynomial (ZMod p) := fun k =>
        Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) *
        (∏ j : Fin rest.length,
          if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) *
        (∏ j : Fin rest.length,
          if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
        (∏ j : Fin rest.length,
          if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1) *
        schurPoly p (rest.eraseIdx k.1)
      have hsp_split : schurPoly p (a :: rest) =
          fTerm k0 + ∑ k ∈ Finset.univ.erase k0, fTerm k := by
        have hdef : schurPoly p (a :: rest) = ∑ k : Fin rest.length, fTerm k := by
          cases rest with
          | nil => simp at hlen_r
          | cons b rest' =>
            rw [schurPoly]
            exact List.cons_ne_nil b rest'
        rw [hdef, ← Finset.add_sum_erase Finset.univ fTerm (Finset.mem_univ k0)]
      obtain ⟨h0_ne, h0_deg, h0_lc⟩ := hterm k0
      have h0_deg' : (fTerm k0).natDegree + (rest.get ⟨0, by omega⟩).1 + oddPosSum (rest.eraseIdx 0) =
          (schurDenom p (a :: rest)).natDegree := by
        have hk0v : k0.1 = 0 := rfl
        rw [hk0v] at h0_deg
        exact h0_deg
      have hrest_lt : (∑ k ∈ Finset.univ.erase k0, fTerm k).natDegree < (fTerm k0).natDegree ∨
          (∑ k ∈ Finset.univ.erase k0, fTerm k) = 0 := by
        by_cases hsum0 : (∑ k ∈ Finset.univ.erase k0, fTerm k) = 0
        · exact Or.inr hsum0
        · left
          have hpos0 : 0 < (fTerm k0).natDegree := by
            have hne_er : (Finset.univ.erase k0).Nonempty := by
              by_contra hempty
              rw [Finset.not_nonempty_iff_eq_empty] at hempty
              exact hsum0 (by rw [hempty, Finset.sum_empty])
            obtain ⟨k1, hk1⟩ := hne_er
            have hk1_pos : 0 < k1.1 := by
              have hne := Finset.ne_of_mem_erase hk1
              exact Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
            have hgt := oddPosSum_eraseIdx_gt m rest hlen_r hpw_r k1 hk1_pos
            obtain ⟨_, hk1_deg, _⟩ := hterm k1
            change (fTerm k1).natDegree + (rest.get k1).1 + oddPosSum (rest.eraseIdx k1.1) =
              (schurDenom p (a :: rest)).natDegree at hk1_deg
            omega
          refine natDegree_sum_lt_of_forall_lt _ _ _ hpos0 fun k hk => ?_
          have hk_pos : 0 < k.1 := by
            have hne := Finset.ne_of_mem_erase hk
            exact Nat.pos_of_ne_zero fun hz => hne (Fin.ext hz)
          have hgt := oddPosSum_eraseIdx_gt m rest hlen_r hpw_r k hk_pos
          obtain ⟨_, hk_deg, _⟩ := hterm k
          change (fTerm k).natDegree + (rest.get k).1 + oddPosSum (rest.eraseIdx k.1) =
            (schurDenom p (a :: rest)).natDegree at hk_deg
          omega
      have hodd_a : oddPosSum (a :: rest) = (rest.get ⟨0, by omega⟩).1 + oddPosSum (rest.eraseIdx 0) := by
        rcases rest with _ | ⟨b₀, rest'⟩
        · simp at hlen_r
        · simp only [List.eraseIdx_zero, List.tail_cons, oddPosSum_cons_cons]; rfl
      rw [hsp_split]
      rcases hrest_lt with hlt | hzero
      · refine ⟨?_, ?_, ?_⟩
        · intro heq
          have hneg : fTerm k0 = -(∑ k ∈ Finset.univ.erase k0, fTerm k) := eq_neg_of_add_eq_zero_left heq
          have hdeg_eq : (fTerm k0).natDegree = (∑ k ∈ Finset.univ.erase k0, fTerm k).natDegree := by
            rw [hneg, Polynomial.natDegree_neg]
          omega
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hodd_a]
          omega
        · rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt), h0_lc]
          simp [k0, add_comm]
      · rw [hzero, add_zero]
        refine ⟨h0_ne, ?_, ?_⟩
        · rw [hodd_a]; omega
        · rw [h0_lc]; simp [k0, add_comm]

private lemma charP_of_algebra_zmod (p : ℕ) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K] : CharP K p := by
  refine ⟨fun n => ?_⟩
  have h1 : (n : K) = algebraMap (ZMod p) K (n : ZMod p) := by simp
  rw [h1, map_eq_zero_iff (algebraMap (ZMod p) K) (algebraMap (ZMod p) K).injective]
  exact ZMod.natCast_eq_zero_iff n p

private def frobPowHom (R : Type) [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] :
    ℕ → (R →+* R)
  | 0 => RingHom.id R
  | e + 1 => (frobenius R p).comp (frobPowHom R p e)

private lemma frobPowHom_apply {R : Type} [CommRing R] (p : ℕ) [Fact (Nat.Prime p)] [CharP R p] :
    ∀ (e : ℕ) (x : R), frobPowHom R p e x = x ^ (p ^ e)
  | 0, x => by simp [frobPowHom]
  | e + 1, x => by
    simp only [frobPowHom, RingHom.comp_apply, frobenius_def, frobPowHom_apply p e x, ← pow_mul,
      pow_succ]

private lemma cauchyPairEntry_map_ringHom {K L : Type} [Field K] [Field L] {k : ℕ}
    (φ : K →+* L) (z : Fin k → K) (a b : Fin k × ℕ) :
    φ (cauchyPairEntry z a b) = cauchyPairEntry (φ ∘ z) a b := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h : a.1 = b.1
  · simp [h]
  · simp only [h, ↓reduceIte]
    by_cases hz : z a.1 = z b.1
    · simp [hz]
    · have hz' : φ (z a.1) ≠ φ (z b.1) := fun heq => hz (φ.injective heq)
      simp only [Function.comp_apply, hz, hz', ↓reduceIte]
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_pow, map_inv₀, map_sub]

private lemma schurPoly_eval_eq (p : ℕ) [Fact (Nat.Prime p)] {ν : ℕ}
    {K : Type} [Field K] [Algebra (ZMod p) K] (t : K) :
    ∀ (n : ℕ) (l : List (Fin ν)), l.length = n →
      (∀ i j : Fin l.length, i ≠ j → t ^ (l.get i).1 ≠ t ^ (l.get j).1) →
      Polynomial.aeval t (schurPoly p l) =
        Polynomial.aeval t (schurDenom p l) *
          pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1)) (l.map fun κ => (κ, 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen hdist
    rcases l with _ | ⟨a, rest⟩
    · rw [schurPoly]; simp [schurDenom, pfaffianList]
    · rcases rest with _ | ⟨b, rest'⟩
      · rw [schurPoly]; simp [pfaffianList]
      · let rest := b :: rest'
        have hdef_sp : schurPoly p (a :: rest) =
            ∑ k : Fin rest.length,
              Polynomial.C ((-1 : ZMod p) ^ (k.1 + 1)) *
              (∏ j : Fin rest.length,
                if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) *
              (∏ j : Fin rest.length,
                if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
              (∏ j : Fin rest.length,
                if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1) *
              schurPoly p (rest.eraseIdx k.1) := by
          rw [schurPoly]
          exact List.cons_ne_nil b rest'
        have hdef_pf : pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
            ((a :: rest).map fun κ => (κ, 0)) =
            ∑ k : Fin rest.length,
              (-1 : K) ^ k.1 *
              cauchyPairEntry (fun κ : Fin ν => t ^ κ.1) (a, 0) (rest.get k, 0) *
              pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
                ((rest.eraseIdx k.1).map fun κ => (κ, 0)) := by
          change pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
            ((a, 0) :: (b, 0) :: rest'.map fun κ => (κ, 0)) = _
          conv_lhs => unfold pfaffianList
          have hlen_m : ((b, 0) :: rest'.map fun κ => (κ, 0)).length = rest.length := by
            simp [rest]
          let e : Fin ((b, 0) :: rest'.map fun κ => (κ, 0)).length ≃ Fin rest.length := finCongr hlen_m
          refine Fintype.sum_equiv e _ (fun k : Fin rest.length =>
            (-1 : K) ^ k.1 *
            cauchyPairEntry (fun κ : Fin ν => t ^ κ.1) (a, 0) (rest.get k, 0) *
            pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
              ((rest.eraseIdx k.1).map fun κ => (κ, 0))) fun k => ?_
          have hmap_eq : ((b, 0) :: rest'.map fun κ => (κ, 0)) = rest.map (fun κ => (κ, 0)) := rfl
          simp only [hmap_eq, e, finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map,
            List.eraseIdx_map]
        rw [hdef_sp, hdef_pf, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hne_ak : t ^ a.1 ≠ t ^ (rest.get k).1 := by
          have hk2 : k.1 + 1 < (a :: b :: rest').length := by
            have := k.2; simp only [rest, List.length_cons] at this ⊢; omega
          have := hdist ⟨0, by simp⟩ ⟨k.1 + 1, hk2⟩
            (fun h => by have := congrArg Fin.val h; simp at this)
          simpa [List.get_eq_getElem, rest] using this
        have hne_idx_ak : a ≠ rest.get k := fun heq => hne_ak (by rw [heq])
        have hM_val : cauchyPairEntry (fun κ : Fin ν => t ^ κ.1) (a, 0) (rest.get k, 0) =
            (-1 : K) * (t ^ (rest.get k).1 - t ^ a.1)⁻¹ := by
          unfold cauchyPairEntry cauchyKernel
          simp only [hne_idx_ak, ↓reduceIte, hne_ak, pow_zero, one_mul, Nat.choose_zero_right,
            Nat.cast_one, zero_add, pow_one]
          rw [← neg_sub (t ^ (rest.get k).1) (t ^ a.1), inv_neg, neg_one_mul]
        have hden_split : Polynomial.aeval t (schurDenom p (a :: rest)) =
            (t ^ (rest.get k).1 - t ^ a.1) *
            (∏ j : Fin rest.length,
              if j ≠ k then (t ^ (rest.get j).1 - t ^ a.1) else 1) *
            (∏ j : Fin rest.length,
              if j.1 < k.1 then (t ^ (rest.get k).1 - t ^ (rest.get j).1) else 1) *
            (∏ j : Fin rest.length,
              if k.1 < j.1 then (t ^ (rest.get j).1 - t ^ (rest.get k).1) else 1) *
            Polynomial.aeval t (schurDenom p (rest.eraseIdx k.1)) := by
          have h1 : schurDenom p (a :: rest) =
              (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ a.1) *
              (∏ j : Fin rest.length,
                if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) *
              (∏ j : Fin rest.length,
                if j.1 < k.1 then (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ (rest.get j).1) else 1) *
              (∏ j : Fin rest.length,
                if k.1 < j.1 then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ (rest.get k).1) else 1) *
              schurDenom p (rest.eraseIdx k.1) := by
            have h1a : schurDenom p (a :: rest) =
                (∏ j : Fin rest.length, (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1)) *
                schurDenom p rest := rfl
            have h1b : (∏ j : Fin rest.length,
                (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1 : Polynomial (ZMod p))) =
                (Polynomial.X ^ (rest.get k).1 - Polynomial.X ^ a.1) *
                (∏ j : Fin rest.length,
                  if j ≠ k then (Polynomial.X ^ (rest.get j).1 - Polynomial.X ^ a.1) else 1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
              congr 1
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
              refine Finset.prod_congr ?_ fun _ _ => rfl
              ext j; simp [Finset.mem_erase]
            rw [h1a, h1b, schurDenom_eraseIdx p rest k]
            ring
          rw [h1]
          simp only [map_mul, map_prod, map_sub, map_pow, Polynomial.aeval_X, map_one, apply_ite]
        have her_dist : ∀ i j : Fin (rest.eraseIdx k.1).length, i ≠ j →
            t ^ ((rest.eraseIdx k.1).get i).1 ≠ t ^ ((rest.eraseIdx k.1).get j).1 := by
          intro i j hij
          have hget_er : ∀ x : Fin (rest.eraseIdx k.1).length,
              ∃ y : Fin rest.length, (rest.eraseIdx k.1).get x = rest.get y ∧
                y.1 = if x.1 < k.1 then x.1 else x.1 + 1 := by
            intro x
            have hlen_er := List.length_eraseIdx_of_lt k.2
            refine ⟨⟨if x.1 < k.1 then x.1 else x.1 + 1, by split_ifs <;> omega⟩, ?_, rfl⟩
            simp only [List.get_eq_getElem, List.getElem_eraseIdx]
            split_ifs <;> rfl
          obtain ⟨yi, hyi, hyi_v⟩ := hget_er i
          obtain ⟨yj, hyj, hyj_v⟩ := hget_er j
          rw [hyi, hyj]
          have hyne : yi.1 ≠ yj.1 := by
            intro heq
            apply hij; apply Fin.ext
            rw [hyi_v, hyj_v] at heq
            split_ifs at heq <;> omega
          have hyi2 : yi.1 + 1 < (a :: b :: rest').length := by
            have := yi.2; simp only [rest, List.length_cons] at this ⊢; omega
          have hyj2 : yj.1 + 1 < (a :: b :: rest').length := by
            have := yj.2; simp only [rest, List.length_cons] at this ⊢; omega
          have := hdist ⟨yi.1 + 1, hyi2⟩ ⟨yj.1 + 1, hyj2⟩
            (fun h => hyne (by have := congrArg Fin.val h; simp at this; exact this))
          simpa [List.get_eq_getElem, rest] using this
        have her_lt : (rest.eraseIdx k.1).length < n := by
          have h1 := List.length_eraseIdx_of_lt k.2
          have h2 : rest.length + 1 = n := by simpa [rest] using hlen
          omega
        have hih := ih (rest.eraseIdx k.1).length her_lt (rest.eraseIdx k.1) rfl her_dist
        have hne_sub : t ^ (rest.get k).1 - t ^ a.1 ≠ 0 := sub_ne_zero.mpr hne_ak.symm
        rw [hden_split, hM_val]
        simp only [map_mul, map_prod, map_sub, map_pow, Polynomial.aeval_X,
          map_one, map_neg, apply_ite, hih]
        have hcancel : (t ^ (rest.get k).1 - t ^ a.1) * (t ^ (rest.get k).1 - t ^ a.1)⁻¹ = 1 :=
          mul_inv_cancel₀ hne_sub
        calc
          (-1 : K) ^ (k.1 + 1) *
              (∏ j : Fin rest.length, if j ≠ k then t ^ (rest.get j).1 - t ^ a.1 else 1) *
              (∏ j : Fin rest.length, if j.1 < k.1 then t ^ (rest.get k).1 - t ^ (rest.get j).1 else 1) *
              (∏ j : Fin rest.length, if k.1 < j.1 then t ^ (rest.get j).1 - t ^ (rest.get k).1 else 1) *
              (Polynomial.aeval t (schurDenom p (rest.eraseIdx k.1)) *
                pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
                  ((rest.eraseIdx k.1).map fun κ => (κ, 0)))
            = ((t ^ (rest.get k).1 - t ^ a.1) * (t ^ (rest.get k).1 - t ^ a.1)⁻¹) *
              ((-1 : K) ^ (k.1 + 1) *
                (∏ j : Fin rest.length, if j ≠ k then t ^ (rest.get j).1 - t ^ a.1 else 1) *
                (∏ j : Fin rest.length, if j.1 < k.1 then t ^ (rest.get k).1 - t ^ (rest.get j).1 else 1) *
                (∏ j : Fin rest.length, if k.1 < j.1 then t ^ (rest.get j).1 - t ^ (rest.get k).1 else 1) *
                (Polynomial.aeval t (schurDenom p (rest.eraseIdx k.1)) *
                  pfaffianList (cauchyPairEntry (fun κ : Fin ν => t ^ κ.1))
                    ((rest.eraseIdx k.1).map fun κ => (κ, 0)))) := by rw [hcancel, one_mul]
          _ = _ := by rw [pow_succ]; ring

private lemma part3a_schur_field (p : ℕ) [Fact (Nat.Prime p)] (s ν : ℕ) :
    ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
      (z : Fin s → k₁) (ξ : Fin ν → k₁),
      Module.finrank (ZMod p) k₁ ≤ Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 2 ∧
      ∀ e_P : ℕ,
        let P := p ^ e_P
        Function.Injective (Fin.append (fun i => (z i) ^ P) (fun κ => (ξ κ) ^ P)) ∧
        ∀ T : Finset (Fin ν), T.card % 2 = 0 →
          pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ P))
            ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  let M_pts : ℕ := s + ν ^ 3 * 2 ^ ν + ν + 1
  let n : ℕ := Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 2
  have hn_pos : n ≠ 0 := by omega
  let k₁ : Type := GaloisField p n
  let instFin : Fintype k₁ := Fintype.ofFinite k₁
  have hcard : @Fintype.card k₁ instFin = p ^ n := by
    simpa [k₁] using GaloisField.card p n hn_pos
  have hlt_pow : s + ν ^ 3 * 2 ^ ν + ν + 3 < p ^ n := by
    have h1 := Nat.lt_pow_succ_log_self hp.one_lt (s + ν ^ 3 * 2 ^ ν + ν + 3)
    simp only [Nat.succ_eq_add_one] at h1
    have h2 : p ^ (Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 1) ≤ p ^ n :=
      Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hfinrank : Module.finrank (ZMod p) k₁ = n := by
    have h1 : @Fintype.card k₁ instFin = (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) k₁ :=
      @Module.card_eq_pow_finrank (ZMod p) k₁ _ _ _ _ instFin
    rw [hcard, ZMod.card p] at h1
    exact (Nat.pow_right_injective hp.two_le h1).symm
  -- Build polynomial `Q_all` in `(ZMod p)[X]` whose non-roots give distinct `t^κ` and nonzero Schur Pfaffians
  let evenSubs : Finset (Finset (Fin ν)) := Finset.univ.filter (fun T => T.card % 2 = 0)
  let Q_dist : Polynomial (ZMod p) := schurDenom p (List.finRange ν)
  let Q_all : Polynomial (ZMod p) :=
    Q_dist * ∏ T ∈ evenSubs, schurPoly p (T.sort (· ≤ ·))
  have hfinRange_pw : (List.finRange ν).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa using hij
  have hQdist_mon : Q_dist.Monic := (schurDenom_monic_deg p (List.finRange ν) hfinRange_pw).1
  have hQdist_deg : Q_dist.natDegree ≤ ν ^ 3 := by
    have h := (schurDenom_monic_deg p (List.finRange ν) hfinRange_pw).2
    rw [List.length_finRange] at h
    calc Q_dist.natDegree ≤ ν * ν * ν := h
      _ = ν ^ 3 := by ring
  have hT_ne : ∀ T ∈ evenSubs, schurPoly p (T.sort (· ≤ ·)) ≠ 0 := by
    intro T hT
    have hcard_even : T.card % 2 = 0 := (Finset.mem_filter.mp hT).2
    have hlen : (T.sort (· ≤ ·)).length = 2 * (T.card / 2) := by
      rw [Finset.length_sort]; omega
    exact (schurPoly_dom p (T.card / 2) (T.sort (· ≤ ·)) hlen (finset_sort_pairwise_lt T)).1
  have hT_deg : ∀ T ∈ evenSubs, (schurPoly p (T.sort (· ≤ ·))).natDegree ≤ ν ^ 3 := by
    intro T hT
    have hcard_even : T.card % 2 = 0 := (Finset.mem_filter.mp hT).2
    have hlen : (T.sort (· ≤ ·)).length = 2 * (T.card / 2) := by
      rw [Finset.length_sort]; omega
    have hdom := (schurPoly_dom p (T.card / 2) (T.sort (· ≤ ·)) hlen (finset_sort_pairwise_lt T)).2.1
    have hden := (schurDenom_monic_deg p (T.sort (· ≤ ·)) (finset_sort_pairwise_lt T)).2
    have hlen_le : (T.sort (· ≤ ·)).length ≤ ν := by
      rw [Finset.length_sort]
      simpa using Finset.card_le_univ T
    have hmul_le : (T.sort (· ≤ ·)).length * (T.sort (· ≤ ·)).length * ν ≤ ν ^ 3 := by
      calc (T.sort (· ≤ ·)).length * (T.sort (· ≤ ·)).length * ν
          ≤ ν * ν * ν := by gcongr
        _ = ν ^ 3 := by ring
    omega
  have hQall_ne : Q_all ≠ 0 :=
    mul_ne_zero hQdist_mon.ne_zero (Finset.prod_ne_zero_iff.mpr hT_ne)
  have hQall_deg : Q_all.natDegree ≤ ν ^ 3 + ν ^ 3 * 2 ^ ν := by
    have hprod_deg : (∏ T ∈ evenSubs, schurPoly p (T.sort (· ≤ ·))).natDegree ≤ ν ^ 3 * 2 ^ ν := by
      calc (∏ T ∈ evenSubs, schurPoly p (T.sort (· ≤ ·))).natDegree
          ≤ ∑ T ∈ evenSubs, (schurPoly p (T.sort (· ≤ ·))).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _T ∈ evenSubs, ν ^ 3 := Finset.sum_le_sum hT_deg
        _ = evenSubs.card * ν ^ 3 := by simp
        _ ≤ 2 ^ ν * ν ^ 3 := by
            have hc : evenSubs.card ≤ 2 ^ ν := by
              calc evenSubs.card ≤ (Finset.univ : Finset (Finset (Fin ν))).card :=
                    Finset.card_le_card (Finset.filter_subset _ _)
                _ = 2 ^ ν := by simp
            exact Nat.mul_le_mul_right _ hc
        _ = ν ^ 3 * 2 ^ ν := mul_comm _ _
    have hmul_deg := Polynomial.natDegree_mul_le (p := Q_dist)
      (q := ∏ T ∈ evenSubs, schurPoly p (T.sort (· ≤ ·)))
    dsimp only [Q_all]
    omega
  -- Pick `t : k₁` with `aeval t Q_all ≠ 0`
  have hQmap_ne : Q_all.map (algebraMap (ZMod p) k₁) ≠ 0 := by
    intro h0
    apply hQall_ne
    exact Polynomial.map_injective (algebraMap (ZMod p) k₁) (algebraMap (ZMod p) k₁).injective
      (by simpa using h0)
  have hQmap_deg : (Q_all.map (algebraMap (ZMod p) k₁)).natDegree ≤ ν ^ 3 + ν ^ 3 * 2 ^ ν :=
    Polynomial.natDegree_map_le.trans hQall_deg
  have hcard_roots : (Q_all.map (algebraMap (ZMod p) k₁)).roots.toFinset.card < @Fintype.card k₁ instFin := by
    have h1 : (Q_all.map (algebraMap (ZMod p) k₁)).roots.toFinset.card ≤
        (Q_all.map (algebraMap (ZMod p) k₁)).roots.card := Multiset.toFinset_card_le _
    have h2 : (Q_all.map (algebraMap (ZMod p) k₁)).roots.card ≤
        (Q_all.map (algebraMap (ZMod p) k₁)).natDegree := Polynomial.card_roots' _
    have h3 : ν ^ 3 ≤ ν ^ 3 * 2 ^ ν := Nat.le_mul_of_pos_right _ (by positivity)
    have hp2 : 2 ≤ p := hp.two_le
    have hlt_log := Nat.lt_pow_succ_log_self hp.one_lt (s + ν ^ 3 * 2 ^ ν + ν + 3)
    simp only [Nat.succ_eq_add_one] at hlt_log
    have hpn_ge : 2 * (s + ν ^ 3 * 2 ^ ν + ν + 3) < p ^ n := by
      have hpow : p ^ n = p * p ^ (Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 1) := by
        show p ^ (Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 1 + 1) = _
        rw [pow_succ']
      rw [hpow]
      nlinarith
    omega
  have hex_t : ∃ t : k₁, Polynomial.aeval t Q_all ≠ 0 := by
    have hsub : ((Q_all.map (algebraMap (ZMod p) k₁)).roots.toFinset : Finset k₁) ⊂
        (@Finset.univ k₁ instFin) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => ?_⟩
      have := congrArg Finset.card heq
      rw [Finset.card_univ] at this
      omega
    obtain ⟨t, _, ht_not⟩ := Finset.exists_of_ssubset hsub
    refine ⟨t, fun h0 => ht_not ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQmap_ne, Polynomial.IsRoot.def]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using h0
  obtain ⟨t, ht_ne⟩ := hex_t
  have ht_dist_ne : Polynomial.aeval t Q_dist ≠ 0 := by
    intro h0; exact ht_ne (by simp [Q_all, h0])
  have ht_T_ne : ∀ T ∈ evenSubs, Polynomial.aeval t (schurPoly p (T.sort (· ≤ ·))) ≠ 0 := by
    intro T hT h0
    apply ht_ne
    have hprod0 : Polynomial.aeval t (∏ T' ∈ evenSubs, schurPoly p (T'.sort (· ≤ ·))) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero hT h0
    simp [Q_all, hprod0]
  let ξ : Fin ν → k₁ := fun κ => t ^ κ.1
  have hξ_inj : Function.Injective ξ := by
    intro a b hab
    by_contra hne
    have hlt : a.1 < b.1 ∨ b.1 < a.1 := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    have hdiv : ∀ (l : List (Fin ν)) (x y : Fin ν), x ∈ l → y ∈ l → x < y →
        ∀ i j : Fin l.length, l.get i = x → l.get j = y → i.1 < j.1 →
          (Polynomial.X ^ y.1 - Polynomial.X ^ x.1 : Polynomial (ZMod p)) ∣ schurDenom p l := by
      intro l
      induction l with
      | nil => intro x y hx; cases hx
      | cons c rest ih =>
        intro x y hx hy hxy i j hi hj hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => omega
          | succ j' =>
            have hxc : c = x := hi
            have hyr : rest.get j' = y := hj
            subst hxc; subst hyr
            exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j')) _
        | succ i' =>
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.val_zero, Fin.val_succ] at hij
            omega
          | succ j' =>
            simp only [Fin.val_succ] at hij
            exact dvd_mul_of_dvd_right (ih x y (by rw [← hi]; exact List.get_mem _ _)
              (by rw [← hj]; exact List.get_mem _ _) hxy i' j' hi hj (by omega)) _
    rcases hlt with h1 | h1
    · obtain ⟨q, hq⟩ := hdiv (List.finRange ν) a b (List.mem_finRange a) (List.mem_finRange b) h1
        ⟨a.1, by simp⟩ ⟨b.1, by simp⟩ (by simp) (by simp) h1
      have h0 : Polynomial.aeval t Q_dist = 0 := by
        show Polynomial.aeval t (schurDenom p (List.finRange ν)) = 0
        rw [hq, map_mul, map_sub, map_pow, map_pow, Polynomial.aeval_X]
        have : t ^ b.1 - t ^ a.1 = 0 := sub_eq_zero.mpr hab.symm
        rw [this, zero_mul]
      exact ht_dist_ne h0
    · obtain ⟨q, hq⟩ := hdiv (List.finRange ν) b a (List.mem_finRange b) (List.mem_finRange a) h1
        ⟨b.1, by simp⟩ ⟨a.1, by simp⟩ (by simp) (by simp) h1
      have h0 : Polynomial.aeval t Q_dist = 0 := by
        show Polynomial.aeval t (schurDenom p (List.finRange ν)) = 0
        rw [hq, map_mul, map_sub, map_pow, map_pow, Polynomial.aeval_X]
        have : t ^ a.1 - t ^ b.1 = 0 := sub_eq_zero.mpr hab
        rw [this, zero_mul]
      exact ht_dist_ne h0
  -- Choose `z : Fin s → k₁` disjoint from `range ξ`
  let remSet : Finset k₁ := @Finset.univ k₁ instFin \ Finset.univ.image ξ
  have hs_le : s ≤ remSet.card := by
    have h1 : (Finset.univ.image ξ).card ≤ ν := by
      calc (Finset.univ.image ξ).card ≤ (Finset.univ : Finset (Fin ν)).card := Finset.card_image_le
        _ = ν := by simp
    have h2 : remSet.card = @Fintype.card k₁ instFin - (Finset.univ.image ξ).card := by
      dsimp only [remSet]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  let z : Fin s → k₁ := fun i =>
    (Fintype.equivFin remSet).symm (Fin.castLE (by simpa [Fintype.card_coe] using hs_le) i)
  have hz_inj : Function.Injective z := fun i j h => by
    have hsub : ((Fintype.equivFin remSet).symm (Fin.castLE (by simpa [Fintype.card_coe] using hs_le) i) : remSet) =
        (Fintype.equivFin remSet).symm (Fin.castLE (by simpa [Fintype.card_coe] using hs_le) j) :=
      Subtype.ext h
    exact Fin.castLE_injective _ ((Fintype.equivFin remSet).symm.injective hsub)
  have hz_disj : ∀ i κ, z i ≠ ξ κ := fun i κ heq => by
    have hmem : z i ∈ remSet := ((Fintype.equivFin remSet).symm _).2
    rw [heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨κ, Finset.mem_univ _, rfl⟩)
  have happ_inj : Function.Injective (Fin.append z ξ) := by
    intro a b hab
    cases a using Fin.addCases with
    | left i =>
      cases b using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at hab
        rw [hz_inj hab]
      | right κ =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact (hz_disj i κ hab).elim
    | right κ =>
      cases b using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact (hz_disj j κ hab.symm).elim
      | right κ' =>
        simp only [Fin.append_right] at hab
        rw [hξ_inj hab]
  have hpf_ne_base : ∀ T : Finset (Fin ν), T.card % 2 = 0 →
      pfaffianList (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0 := by
    intro T hT
    have hTev : T ∈ evenSubs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩
    have hdist_T : ∀ i j : Fin (T.sort (· ≤ ·)).length, i ≠ j →
        t ^ ((T.sort (· ≤ ·)).get i).1 ≠ t ^ ((T.sort (· ≤ ·)).get j).1 := by
      intro i j hij heq
      have hget_eq : (T.sort (· ≤ ·)).get i = (T.sort (· ≤ ·)).get j := hξ_inj heq
      have hnd := Finset.sort_nodup T (· ≤ ·)
      exact hij (List.nodup_iff_injective_get.mp hnd hget_eq)
    have hev := schurPoly_eval_eq p t (T.sort (· ≤ ·)).length (T.sort (· ≤ ·)) rfl hdist_T
    intro h0
    rw [h0, mul_zero] at hev
    exact ht_T_ne T hTev hev
  have : CharP k₁ p := charP_of_algebra_zmod p k₁
  refine ⟨k₁, inferInstance, instFin, inferInstance, z, ξ, by omega, ?_⟩
  intro e_P
  let P := p ^ e_P
  let φ : k₁ →+* k₁ := frobPowHom k₁ p e_P
  have hφ_eq : ∀ x : k₁, φ x = x ^ P := frobPowHom_apply p e_P
  have hcomp_app : Fin.append (fun i => (z i) ^ P) (fun κ => (ξ κ) ^ P) =
      φ ∘ Fin.append z ξ := by
    funext x
    cases x using Fin.addCases with
    | left i => simp [hφ_eq]
    | right κ => simp [hφ_eq]
  refine ⟨by rw [hcomp_app]; exact φ.injective.comp happ_inj, ?_⟩
  intro T hT
  have hcomp_ξ : (fun κ => (ξ κ) ^ P) = φ ∘ ξ := funext fun κ => (hφ_eq (ξ κ)).symm
  rw [hcomp_ξ]
  have hmap := local_conc_step1.2.2.1 φ (cauchyPairEntry ξ) ((T.sort (· ≤ ·)).map fun κ => (κ, 0))
  have hfun_eq : (fun x y => φ (cauchyPairEntry ξ x y)) = cauchyPairEntry (φ ∘ ξ) := by
    funext x y; exact cauchyPairEntry_map_ringHom φ ξ x y
  rw [hfun_eq] at hmap
  rw [← hmap]
  intro h0
  exact hpf_ne_base T hT (φ.injective (h0.trans (map_zero φ).symm))

/-! ## Section 2: Part (3b) — Parity vanishing of `twoPt` via Pascal Gram matrix over `ℚ` -/

private lemma pfaffianList_bipartite {α β R : Type} [CommRing R]
    (M : (α ⊕ β) → (α ⊕ β) → R)
    (hLL : ∀ a₁ a₂, M (Sum.inl a₁) (Sum.inl a₂) = 0)
    (hRR : ∀ b₁ b₂, M (Sum.inr b₁) (Sum.inr b₂) = 0) :
    ∀ (n : ℕ) (la : List α) (lb : List β) (hla : la.length = n),
      (la.length ≠ lb.length → pfaffianList M (la.map Sum.inl ++ lb.map Sum.inr) = 0) ∧
      (∀ hlen : lb.length = n,
        pfaffianList M (la.map Sum.inl ++ lb.map Sum.inr) =
          (-1 : R) ^ (n * (n - 1) / 2) *
            Matrix.det (fun i j : Fin n =>
              M (Sum.inl (la.get ⟨i.1, by omega⟩)) (Sum.inr (lb.get ⟨j.1, by omega⟩)))) := by
  intro n
  induction n with
  | zero =>
    intro la lb hla
    cases la with
    | cons _ _ => simp at hla
    | nil =>
      constructor
      · intro hne
        cases lb with
        | nil => exact (hne rfl).elim
        | cons b rest =>
          cases rest with
          | nil => simp [pfaffianList]
          | cons b2 rest2 =>
            simp only [List.map_nil, List.nil_append, List.map_cons]
            conv_lhs => unfold pfaffianList
            refine Finset.sum_eq_zero fun k _ => ?_
            have h0 : M (Sum.inr b) ((Sum.inr b2 :: rest2.map Sum.inr).get k) = 0 := by
              change M (Sum.inr b) (((b2 :: rest2).map Sum.inr).get k) = 0
              simp only [List.get_eq_getElem, List.getElem_map]; exact hRR _ _
            rw [h0, mul_zero, zero_mul]
      · intro hlb
        cases lb with
        | cons _ _ => simp at hlb
        | nil =>
          simp only [List.map_nil, List.nil_append, Nat.zero_mul, Nat.zero_div, pow_zero, one_mul]
          let M0 : Matrix (Fin 0) (Fin 0) R := fun i j =>
            M (Sum.inl ([].get ⟨i.1, by omega⟩)) (Sum.inr ([].get ⟨j.1, by omega⟩))
          change pfaffianList M [] = Matrix.det M0
          rw [Matrix.det_isEmpty]
          unfold pfaffianList
          rfl
  | succ n ih =>
    intro la lb hla
    rcases la with _ | ⟨a, la'⟩
    · simp at hla
    · have hla' : la'.length = n := by simp at hla; omega
      have hsum_reduce :
          pfaffianList M ((a :: la').map Sum.inl ++ lb.map Sum.inr) =
            ∑ j : Fin lb.length,
              (-1 : R) ^ (n + j.1) *
              M (Sum.inl a) (Sum.inr (lb.get j)) *
              pfaffianList M (la'.map Sum.inl ++ (lb.eraseIdx j.1).map Sum.inr) := by
        let rest := la'.map Sum.inl ++ lb.map Sum.inr
        have hlen_rest : rest.length = n + lb.length := by
          simp [rest, hla']
        rcases hrest_eq : rest with _ | ⟨x0, rest'⟩
        · have hlen0 : rest.length = 0 := by rw [hrest_eq]; rfl
          have hlb0 : lb.length = 0 := by omega
          have h1 : (a :: la').map Sum.inl ++ lb.map Sum.inr = [Sum.inl a] := by
            change Sum.inl a :: rest = [Sum.inl a]
            rw [hrest_eq]
          rw [h1, pfaffianList]
          symm
          refine Finset.sum_eq_zero fun j _ => ?_
          have := j.2
          omega
        · change pfaffianList M (Sum.inl a :: rest) = _
          rw [hrest_eq]
          conv_lhs => unfold pfaffianList
          rw [← hrest_eq]
          let e : Fin rest.length ≃ Fin n ⊕ Fin lb.length :=
            (finCongr hlen_rest).trans finSumFinEquiv.symm
          rw [Fintype.sum_equiv e _ (fun x : Fin n ⊕ Fin lb.length =>
              match x with
              | Sum.inl _ => 0
              | Sum.inr j =>
                (-1 : R) ^ (n + j.1) *
                M (Sum.inl a) (Sum.inr (lb.get j)) *
                pfaffianList M (la'.map Sum.inl ++ (lb.eraseIdx j.1).map Sum.inr)) fun k => ?_]
          · rw [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
          · by_cases hk : k.1 < n
            · have he_l : e k = Sum.inl ⟨k.1, hk⟩ := by
                apply finSumFinEquiv.injective
                simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
                apply Fin.ext; simp
              rw [he_l]
              have hlt_map : k.1 < (la'.map (Sum.inl : α → α ⊕ β)).length := by
                rw [List.length_map, hla']; exact hk
              have hget : rest.get k = Sum.inl (la'.get ⟨k.1, by omega⟩) := by
                simp only [rest, List.get_eq_getElem]
                rw [List.getElem_append_left hlt_map, List.getElem_map]
              rw [hget, hLL, mul_zero, zero_mul]
            · have hk_ge : n ≤ k.1 := by omega
              have hkj : k.1 - n < lb.length := by
                have h : k.1 < n + lb.length := by rw [← hlen_rest]; exact k.2
                omega
              have he_r : e k = Sum.inr ⟨k.1 - n, hkj⟩ := by
                apply finSumFinEquiv.injective
                simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply]
                apply Fin.ext; simp; omega
              rw [he_r]
              dsimp only
              have hget : rest.get k = Sum.inr (lb.get ⟨k.1 - n, hkj⟩) := by
                simp only [rest, List.get_eq_getElem]
                rw [List.getElem_append_right (by simp [hla']; omega), List.getElem_map]
                congr 2; simp [hla']
              have her : rest.eraseIdx k.1 = la'.map Sum.inl ++ (lb.eraseIdx (k.1 - n)).map Sum.inr := by
                dsimp only [rest]
                rw [List.eraseIdx_append_of_length_le (by simp [hla']; omega), List.eraseIdx_map]
                simp [hla']
              have hval : n + (k.1 - n) = k.1 := by omega
              rw [hget, her, hval]
      constructor
      · intro hne
        rw [hsum_reduce]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj2 := j.2
        have hlen_er : (lb.eraseIdx j.1).length = lb.length - 1 := List.length_eraseIdx_of_lt hj2
        have hne' : la'.length ≠ (lb.eraseIdx j.1).length := by
          simp only [List.length_cons] at hne; omega
        rw [(ih la' (lb.eraseIdx j.1) hla').1 hne', mul_zero]
      · intro hlb
        rw [hsum_reduce]
        let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j =>
          M (Sum.inl ((a :: la').get ⟨i.1, by omega⟩)) (Sum.inr (lb.get ⟨j.1, by omega⟩))
        rw [Matrix.det_succ_row_zero A]
        have htri : (n + 1) * (n + 1 - 1) / 2 = n + n * (n - 1) / 2 := by
          cases n with
          | zero => simp
          | succ n' =>
            have h1 : (n' + 2) * (n' + 1) = 2 * (n' + 1) + (n' + 1) * n' := by ring
            have h2 : n' + 1 + 1 - 1 = n' + 1 := by omega
            have h3 : n' + 1 - 1 = n' := by omega
            rw [h2, h3, h1]; omega
        rw [htri, pow_add, mul_assoc, Finset.mul_sum, Finset.mul_sum]
        let e : Fin lb.length ≃ Fin (n + 1) := finCongr hlb
        refine Fintype.sum_equiv e _ _ fun j => ?_
        have hlen_er : (lb.eraseIdx j.1).length = n := by
          rw [List.length_eraseIdx_of_lt j.2]; omega
        rw [(ih la' (lb.eraseIdx j.1) hla').2 hlen_er]
        have hsubmat : (fun i k : Fin n =>
            M (Sum.inl (la'.get ⟨i.1, by omega⟩))
              (Sum.inr ((lb.eraseIdx j.1).get ⟨k.1, by omega⟩))) =
            A.submatrix Fin.succ (e j).succAbove := by
          funext i k
          dsimp only [A, Matrix.submatrix_apply]
          congr 2
          simp only [List.get_eq_getElem, List.getElem_eraseIdx, e, finCongr_apply]
          split_ifs with hlt
          · have : (Fin.cast hlb j).succAbove k = ⟨k.1, by omega⟩ := by
              apply Fin.ext; rw [Fin.succAbove_of_castSucc_lt]; simp
              exact Fin.lt_def.mpr (by simpa using hlt)
            simp [this]
          · have : (Fin.cast hlb j).succAbove k = ⟨k.1 + 1, by omega⟩ := by
              apply Fin.ext; rw [Fin.succAbove_of_le_castSucc]; simp
              exact Fin.le_def.mpr (by simp; omega)
            simp [this]
        rw [hsubmat]
        have hA0 : A 0 (e j) = M (Sum.inl a) (Sum.inr (lb.get j)) := by
          simp [A, e, List.get_eq_getElem]
        rw [hA0, pow_add]
        simp only [e, finCongr_apply, Fin.val_cast]
        ring

private lemma choose_vandermonde_sq (n m N : ℕ) (hn : n < N) :
    Nat.choose (n + m) n = ∑ k : Fin N, Nat.choose n k.1 * Nat.choose m k.1 := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Nat.choose n i * Nat.choose m j)]
  have h1 : (∑ k ∈ Finset.range (n + 1), Nat.choose n (n - k) * Nat.choose m k) =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n k * Nat.choose m k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hrev : (∑ k ∈ Finset.range (n + 1), Nat.choose n k * Nat.choose m (n - k)) =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n (n - k) * Nat.choose m k := by
    rw [← Finset.sum_range_reflect (fun k => Nat.choose n (n - k) * Nat.choose m k) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    rw [hsub, Nat.sub_sub_self hk_le]
  rw [hrev, h1]
  rw [Fin.sum_univ_eq_sum_range (fun k => Nat.choose n k * Nat.choose m k) N]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
  have hgt : n < k := by simp only [Finset.mem_range] at hnot; omega
  rw [Nat.choose_eq_zero_of_lt hgt, zero_mul]

private lemma det_gram_eq_sum_sq {d N : ℕ} (L : Fin d → Fin N → ℚ) (R : Fin d → Fin N → ℚ) :
    Matrix.det (fun i j : Fin d => ∑ k : Fin N, L i k * R j k) =
      ∑ K : { K : Finset (Fin N) // K.card = d },
        Matrix.det (fun i j : Fin d => L i ((K.1.sort (· ≤ ·)).get ⟨j.1, by
          rw [Finset.length_sort, K.2]; exact j.2⟩)) *
        Matrix.det (fun i j : Fin d => R i ((K.1.sort (· ≤ ·)).get ⟨j.1, by
          rw [Finset.length_sort, K.2]; exact j.2⟩)) := by
  -- Expand by `Matrix.det_apply` and `Fintype.prod_sum`
  let G : Matrix (Fin d) (Fin d) ℚ := fun i j => ∑ k : Fin N, L i k * R j k
  change Matrix.det G = _
  rw [Matrix.det_apply G]
  dsimp only [G]
  have hexp : ∀ σ : Equiv.Perm (Fin d),
      ∏ i : Fin d, (∑ k : Fin N, L (σ i) k * R i k) =
        ∑ f : Fin d → Fin N, (∏ i : Fin d, L (σ i) (f i)) * (∏ i : Fin d, R i (f i)) := fun σ => by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib]
  simp_rw [hexp, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hdet_L : ∀ f : Fin d → Fin N,
      (∑ σ : Equiv.Perm (Fin d),
        Equiv.Perm.sign σ • ((∏ i : Fin d, L (σ i) (f i)) * ∏ i : Fin d, R i (f i))) =
      Matrix.det (fun i j : Fin d => L i (f j)) * ∏ i : Fin d, R i (f i) := fun f => by
    let Mf : Matrix (Fin d) (Fin d) ℚ := fun i j => L i (f j)
    change _ = Matrix.det Mf * _
    rw [Matrix.det_apply Mf, Finset.sum_mul]
    dsimp only [Mf]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, mul_assoc]
  simp_rw [hdet_L]
  -- Drop non-injective `f` (duplicate columns → `det = 0`)
  let injSet : Finset (Fin d → Fin N) := Finset.univ.filter Function.Injective
  rw [← Finset.sum_subset (Finset.subset_univ injSet)]
  · -- Partition injective `f` by image `K = Finset.univ.image f`
    have hmap_mem : ∀ f ∈ injSet, Finset.univ.image f ∈ (Finset.univ : Finset (Fin N)).powersetCard d := by
      intro f hf
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap_mem]
    -- Convert `∑ K ∈ powersetCard d` to `∑ K : { K // K.card = d }`
    let eK : { K : Finset (Fin N) // K ∈ (Finset.univ : Finset (Fin N)).powersetCard d } ≃
        { K : Finset (Fin N) // K.card = d } :=
      { toFun := fun K => ⟨K.1, (Finset.mem_powersetCard.mp K.2).2⟩
        invFun := fun K => ⟨K.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, K.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.sum_coe_sort ((Finset.univ : Finset (Fin N)).powersetCard d)]
    refine Fintype.sum_equiv eK _ _ fun Ksub => ?_
    let K : { K : Finset (Fin N) // K.card = d } := eK Ksub
    change (∑ f ∈ injSet with Finset.univ.image f = K.1,
        Matrix.det (fun i j : Fin d => L i (f j)) * ∏ i : Fin d, R i (f i)) = _
    have hKcard : K.1.card = d := K.2
    let sortK : Fin d → Fin N := fun j => (K.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, hKcard]; exact j.2⟩
    have hsortK_inj : Function.Injective sortK := fun i j hij => by
      have hnd := Finset.sort_nodup K.1 (· ≤ ·)
      have hEq := List.nodup_iff_injective_get.mp hnd hij
      exact Fin.ext (congrArg (Fin.val : Fin (K.1.sort (· ≤ ·)).length → ℕ) hEq)
    have hsortK_img : Finset.univ.image sortK = K.1 := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hlenK : (K.1.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hKcard]
      constructor
      · rintro ⟨j, rfl⟩
        exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
      · intro hx
        have hmem := (Finset.mem_sort (· ≤ ·)).mpr hx
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
        have hidx_lt : idx.1 < d := Nat.lt_of_lt_of_eq idx.2 hlenK
        exact ⟨⟨idx.1, hidx_lt⟩, hidx⟩
    -- Bijection between `Equiv.Perm (Fin d)` and `{f ∈ injSet | image f = K.1}` via `τ ↦ sortK ∘ τ`
    let mkF : Equiv.Perm (Fin d) → (Fin d → Fin N) := fun τ => sortK ∘ τ
    have hmkF_inj : Function.Injective mkF := fun τ₁ τ₂ heq => by
      apply Equiv.ext
      intro i; exact hsortK_inj (congrFun heq i)
    have hfib_eq : Finset.filter (fun f => Finset.univ.image f = K.1) injSet =
        Finset.univ.image mkF := by
      ext f
      simp only [Finset.mem_filter, injSet, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hf_inj, hf_img⟩
        have hex : ∀ i : Fin d, ∃ j : Fin d, sortK j = f i := fun i => by
          have : f i ∈ K.1 := by rw [← hf_img]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          rw [← hsortK_img] at this
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp this
          exact ⟨j, hj⟩
        let g : Fin d → Fin d := fun i => (hex i).choose
        have hg_inj : Function.Injective g := fun i₁ i₂ h => by
          apply hf_inj
          dsimp only [g] at h
          rw [← (hex i₁).choose_spec, ← (hex i₂).choose_spec, h]
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
        funext i; exact (hex i).choose_spec
      · rintro ⟨τ, rfl⟩
        refine ⟨hsortK_inj.comp τ.injective, ?_⟩
        ext x; simp only [mkF, Function.comp_apply, Finset.mem_image, Finset.mem_univ, true_and]
        rw [← hsortK_img]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
    rw [hfib_eq, Finset.sum_image (fun a _ b _ h => hmkF_inj h)]
    have hdet_perm : ∀ τ : Equiv.Perm (Fin d),
        Matrix.det (fun i j : Fin d => L i (sortK (τ j))) =
          (Equiv.Perm.sign τ : ℚ) * Matrix.det (fun i j : Fin d => L i (sortK j)) := fun τ => by
      let A1 : Matrix (Fin d) (Fin d) ℚ := fun i j => L i (sortK (τ j))
      let A2 : Matrix (Fin d) (Fin d) ℚ := fun i j => L i (sortK j)
      change A1.det = (Equiv.Perm.sign τ : ℚ) * A2.det
      rw [← Matrix.det_transpose A1, ← Matrix.det_transpose A2]
      have h1 := Matrix.det_permute τ A2.transpose
      have hsub : A1.transpose = A2.transpose.submatrix τ id := rfl
      rw [hsub, h1]
    simp_rw [mkF, Function.comp_apply, hdet_perm]
    rw [Matrix.det_apply (fun i j : Fin d => R i (sortK j)), Finset.mul_sum]
    have hinv_sum :
        (∑ τ : Equiv.Perm (Fin d),
          (Equiv.Perm.sign τ : ℚ) * Matrix.det (fun i j : Fin d => L i (sortK j)) *
            ∏ i : Fin d, R i (sortK (τ i))) =
        ∑ τ : Equiv.Perm (Fin d),
          Matrix.det (fun i j : Fin d => L i (sortK j)) *
            (Equiv.Perm.sign τ • ∏ i : Fin d, R (τ i) (sortK i)) := by
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin d))) _ _ fun τ => ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
      have hprod : (∏ i : Fin d, R (τ⁻¹ i) (sortK i)) = ∏ i : Fin d, R i (sortK (τ i)) := by
        refine Fintype.prod_equiv τ.symm _ _ fun i => ?_
        simp
      rw [hprod]; ring
    exact hinv_sum
  · intro f _ hnot
    have hni : ¬ Function.Injective f := fun hi => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨j₁, j₂, hfeq, hjne⟩ := hni
    have hdet0 : Matrix.det (fun i j : Fin d => L i (f j)) = 0 :=
      Matrix.det_zero_of_column_eq hjne fun i => by rw [hfeq]
    rw [hdet0, zero_mul]

private lemma choose_det_strictPart_eq_delta {e' d : ℕ}
    (E K : StrictPart e') (hE : E.1.card = d) (hK : K.1.card = d) :
    Matrix.det (fun i j : Fin d =>
      (Nat.choose ((E.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hE]; exact i.2⟩)
        ((K.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, hK]; exact j.2⟩) : ℚ)) =
      if E = K then 1 else 0 := by
  let a : Fin d → ℕ := fun i => (E.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hE]; exact i.2⟩
  let b : Fin d → ℕ := fun j => (K.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, hK]; exact j.2⟩
  have hsum_a : ∑ i : Fin d, (2 * a i + 1) = e' := by
    have h1 := E.2
    rw [finset_sum_eq_sort_sum E.1 (fun x => 2 * x + 1)] at h1
    rw [← h1]
    have hlen : (E.1.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hE]
    rw [list_sum_eq_fin_sum]
    have hlen2 : ((E.1.sort (· ≤ ·)).map (fun x => 2 * x + 1)).length = d := by
      rw [List.length_map, hlen]
    exact (Fintype.sum_equiv (finCongr hlen2) _ _ fun i => by
      simp [a, List.get_eq_getElem]).symm
  have hsum_b : ∑ j : Fin d, (2 * b j + 1) = e' := by
    have h1 := K.2
    rw [finset_sum_eq_sort_sum K.1 (fun x => 2 * x + 1)] at h1
    rw [← h1]
    have hlen : (K.1.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hK]
    rw [list_sum_eq_fin_sum]
    have hlen2 : ((K.1.sort (· ≤ ·)).map (fun x => 2 * x + 1)).length = d := by
      rw [List.length_map, hlen]
    exact (Fintype.sum_equiv (finCongr hlen2) _ _ fun i => by
      simp [b, List.get_eq_getElem]).symm
  have hsum_ab : ∑ i : Fin d, a i = ∑ j : Fin d, b j := by
    have hA : ∑ i : Fin d, (2 * a i + 1) = 2 * (∑ i : Fin d, a i) + d := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    have hB : ∑ j : Fin d, (2 * b j + 1) = 2 * (∑ j : Fin d, b j) + d := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    omega
  have ha_mono : StrictMono a := fun i j hij =>
    List.pairwise_iff_get.mp (finset_sort_pairwise_lt E.1) _ _ hij
  let M : Matrix (Fin d) (Fin d) ℚ := fun i j => (Nat.choose (a i) (b j) : ℚ)
  change Matrix.det M = _
  rw [Matrix.det_apply M]
  dsimp only [M]
  have hterm_eq : ∀ σ : Equiv.Perm (Fin d),
      (∏ i : Fin d, (Nat.choose (a (σ i)) (b i) : ℚ)) =
        if E = K ∧ σ = 1 then 1 else 0 := by
    intro σ
    by_cases hprod0 : (∏ i : Fin d, (Nat.choose (a (σ i)) (b i) : ℚ)) = 0
    · rw [hprod0]; symm
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        have h1 : (∏ i : Fin d, (Nat.choose (a i) (a i) : ℚ)) = 1 :=
          Finset.prod_eq_one fun i _ => by simp
        exact absurd h1 (by simp [a, b] at hprod0)
      · rfl
    · have hle : ∀ i : Fin d, b i ≤ a (σ i) := by
        intro i
        have hi_ne : (Nat.choose (a (σ i)) (b i) : ℚ) ≠ 0 :=
          fun h0 => hprod0 (Finset.prod_eq_zero (Finset.mem_univ i) h0)
        by_contra hgt; push Not at hgt
        exact hi_ne (by simp [Nat.choose_eq_zero_of_lt hgt])
      have hsum_eq : ∑ i : Fin d, b i = ∑ i : Fin d, a (σ i) := by
        rw [← hsum_ab]
        exact (Equiv.sum_comp σ a).symm
      have heq_all : ∀ i : Fin d, b i = a (σ i) := by
        intro i
        by_contra hne
        have hlt : b i < a (σ i) := lt_of_le_of_ne (hle i) hne
        have hstrict : ∑ j : Fin d, b j < ∑ j : Fin d, a (σ j) :=
          Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      have hset_eq : E.1 = K.1 := by
        ext x
        have hlenE : (E.1.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hE]
        have hlenK : (K.1.sort (· ≤ ·)).length = d := by rw [Finset.length_sort, hK]
        have hxE : x ∈ E.1 ↔ ∃ i : Fin d, a i = x := by
          constructor
          · intro hx
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
            exact ⟨⟨idx.1, hlenE ▸ idx.2⟩, hidx⟩
          · rintro ⟨i, rfl⟩
            exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
        have hxK : x ∈ K.1 ↔ ∃ i : Fin d, b i = x := by
          constructor
          · intro hx
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
            exact ⟨⟨idx.1, hlenK ▸ idx.2⟩, hidx⟩
          · rintro ⟨i, rfl⟩
            exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
        rw [hxE, hxK]
        exact ⟨fun ⟨i, hi⟩ => ⟨σ.symm i, by rw [heq_all, Equiv.apply_symm_apply, hi]⟩,
               fun ⟨i, hi⟩ => ⟨σ i, by rw [← heq_all, hi]⟩⟩
      have hEK : E = K := Subtype.ext hset_eq
      subst hEK
      have hba : ∀ i : Fin d, b i = a i := fun _ => rfl
      have hσ1 : σ = 1 := by
        apply Equiv.ext
        intro i
        have heq_i : a i = a (σ i) := (hba i).symm.trans (heq_all i)
        exact (ha_mono.injective heq_i).symm
      subst hσ1
      rw [if_pos ⟨rfl, rfl⟩]
      exact Finset.prod_eq_one fun i _ => by rw [hba i]; simp
  simp_rw [hterm_eq]
  split_ifs with hEK
  · subst hEK
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp
    · intro σ _ hne; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun σ _ => by simp [hEK]

private lemma part3b_twoPt_odd_vanish :
    let twoPt := Classical.choose cauchy_cluster_fusion
    ∀ (e' g e : ℕ) (a : StrictPart e) (x : StrictPart g) (b : StrictPart e'),
      (e' + g + e) % 2 = 1 → twoPt e' g e a x b = 0 := by
  intro twoPt e' g e a x b hodd
  have hcf := (Classical.choose_spec cauchy_cluster_fusion).1
  -- Apply cluster fusion over `ℚ` to `k = 3, s = 2`, `blk = ![0, 0, 1]`, `α = ![0, 1, 0]`, `h = ![e, g, e']`, `p = ![0, 1]`
  let blk : Fin 3 → Fin 2 := ![0, 0, 1]
  let α : Fin 3 → ℚ := ![0, 1, 0]
  have hα : ∀ i i' : Fin 3, blk i = blk i' → i ≠ i' → α i ≠ α i' := by
    intro i i' hblk hne
    fin_cases i <;> fin_cases i'
    · exact (hne rfl).elim
    · change (0 : ℚ) ≠ 1; exact zero_ne_one
    · exfalso; exact (by decide : (0 : Fin 2) ≠ 1) hblk
    · change (1 : ℚ) ≠ 0; exact one_ne_zero
    · exact (hne rfl).elim
    · exfalso; exact (by decide : (0 : Fin 2) ≠ 1) hblk
    · exfalso; exact (by decide : (1 : Fin 2) ≠ 0) hblk
    · exfalso; exact (by decide : (1 : Fin 2) ≠ 0) hblk
    · exact (hne rfl).elim
  let h : Fin 3 → ℕ := ![e, g, e']
  obtain ⟨ε_perm, I_fus, hε_pm, _, hsing, hpair, hrat⟩ := hcf ℚ blk α hα h
  let p01 : Fin 2 → ℚ := ![0, 1]
  have hp01 : Function.Injective p01 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (zero_ne_one hij).elim
    · exact (one_ne_zero hij).elim
    · rfl
  obtain ⟨hQ0, _, P, hP⟩ := hrat p01 hp01
  -- For every `E₁ : StrictPart e'`, `∑ E₀, Pf(C(![E₀, E₁]; ![0, 1])) * twoPt e' g e a x E₀ = 0`
  have horth : ∀ E₁ : StrictPart e',
      ∑ E₀ : StrictPart e',
        pfaffianList (cauchyPairEntry p01) (cauchyVerts (m := fun _ : Fin 2 => e') ![E₀, E₁]) *
          (twoPt e' g e a x E₀ : ℚ) = 0 := by
    intro E₁
    let I : ∀ i : Fin 3, StrictPart (h i) := fun i =>
      match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => x
      | ⟨2, _⟩ => E₁
    obtain ⟨hPrat, _, hPps⟩ := hP I
    -- Show `P I = 0` because `cauchyVerts I` has odd length
    have hcard_par : ∀ {m : ℕ} (S : StrictPart m), S.1.card % 2 = m % 2 := fun S => by
      have hsum := S.2
      have h1 : (∑ i ∈ S.1, (2 * i + 1)) % 2 = S.1.card % 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
        omega
      omega
    have hlen_odd : (cauchyVerts I).length % 2 = 1 := by
      unfold cauchyVerts
      simp only [List.length_flatMap, List.length_map, Finset.length_sort, List.finRange_succ,
        List.finRange_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have ha_p := hcard_par a
      have hx_p := hcard_par x
      have hE_p := hcard_par E₁
      change (a.1.card + (x.1.card + E₁.1.card)) % 2 = 1
      omega
    have hPf0 : pfaffianList
        (cauchyPairEntry (fun i : Fin 3 => RatFunc.C (p01 (blk i)) + RatFunc.X * RatFunc.C (α i)))
        (cauchyVerts I) = 0 :=
      local_conc_step1.2.1 _ _ hlen_odd
    rw [hPf0, mul_zero] at hPrat
    have hPI0 : P I = 0 := by
      have h0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (P I) = algebraMap (Polynomial ℚ) (RatFunc ℚ) 0 := by
        simpa using hPrat
      exact (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) h0
    rw [hPI0, Polynomial.coe_zero] at hPps
    -- Cancel the unit `Q` in `PowerSeries ℚ`
    let Q : Polynomial ℚ :=
      ∏ x_1 ∈ Finset.univ.filter (fun x_1 : Fin 3 × Fin 3 => x_1.1 < x_1.2 ∧ blk x_1.1 ≠ blk x_1.2),
        (Polynomial.C (p01 (blk x_1.1) - p01 (blk x_1.2)) +
          Polynomial.C (α x_1.1 - α x_1.2) * Polynomial.X) ^ ((∑ i : Fin 3, h i) / 2)
    have hQunit : IsUnit (Q : PowerSeries ℚ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
      exact isUnit_iff_ne_zero.mpr hQ0
    have hS0 : PowerSeries.mk (fun n : ℕ =>
        (ε_perm : ℚ) *
          ∑ f : Fin 2 → Fin (2 * n + 1),
            if ∑ j : Fin 2, (f j).1 = 2 * n then
              ∑ E : ∀ j : Fin 2, StrictPart (f j).1,
                pfaffianList (cauchyPairEntry p01) (cauchyVerts E) *
                  ∏ j : Fin 2, I_fus j (f j).1 (fun i => I i.1) (E j)
            else 0) = 0 := by
      obtain ⟨u, hu⟩ := hQunit
      have hmul := congrArg (fun x => ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) * x) hPps.symm
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at hmul
      exact hmul
    have hcoeff := congrArg (PowerSeries.coeff e') hS0
    simp only [PowerSeries.coeff_mk, map_zero] at hcoeff
    have hε_ne : (ε_perm : ℚ) ≠ 0 := by
      rcases hε_pm with h1 | h1 <;> simp [h1]
    have hsum0 := (mul_eq_zero.mp hcoeff).resolve_left hε_ne
    -- Collapse `∑ f` to `f = ![⟨e', _⟩, ⟨e', _⟩]` using `hsing` at `j = 1`
    have hsing1 : ∀ (f1 : ℕ) (E1 : StrictPart f1),
        I_fus 1 f1 (fun i => I i.1) E1 = if E1.1 = E₁.1 then 1 else 0 := fun f1 E1 => by
      have h1 := hsing 1 ⟨2, by omega⟩ (by
        intro i; fin_cases i <;> simp [blk]) rfl f1 (fun i => I i.1) E1
      exact h1
    have hpair0 : ∀ (f0 : ℕ) (E0 : StrictPart f0),
        I_fus 0 f0 (fun i => I i.1) E0 = (twoPt f0 g e a x E0 : ℚ) := fun f0 E0 => by
      have h0 := hpair 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.lt_def.mpr (by norm_num)) (by
        intro i; fin_cases i <;> simp [blk]) rfl rfl f0
        (fun i => I i.1) E0
      exact h0
    let f0 : Fin 2 → Fin (2 * e' + 1) := ![⟨e', by omega⟩, ⟨e', by omega⟩]
    rw [Finset.sum_eq_single f0] at hsum0
    · rw [if_pos (by simp [f0]; omega)] at hsum0
      -- Collapse `∑ E : ∀ j, StrictPart (f0 j).1` to `E 1 = E₁`
      let mkE : StrictPart e' → (∀ j : Fin 2, StrictPart (f0 j).1) := fun E0 j =>
        match j with | ⟨0, _⟩ => E0 | ⟨1, _⟩ => E₁
      have hmkE_inj : Function.Injective mkE := fun A B hab => congrFun hab 0
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkE))] at hsum0
      · rw [Finset.sum_image (fun A _ B _ h => hmkE_inj h)] at hsum0
        rw [← hsum0]
        refine Finset.sum_congr rfl fun E₀ _ => ?_
        rw [Fin.prod_univ_two]
        change pfaffianList (cauchyPairEntry p01) (cauchyVerts (m := fun _ : Fin 2 => e') ![E₀, E₁]) *
            (twoPt e' g e a x E₀ : ℚ) =
          pfaffianList (cauchyPairEntry p01) (cauchyVerts (mkE E₀)) *
            (I_fus 0 e' (fun i => I i.1) E₀ * I_fus 1 e' (fun i => I i.1) E₁)
        rw [hpair0 e' E₀, hsing1 e' E₁, if_pos rfl, mul_one]
        congr 2
      · intro E _ hnot
        rw [Fin.prod_univ_two]
        change pfaffianList (cauchyPairEntry p01) (cauchyVerts E) *
            (I_fus 0 e' (fun i => I i.1) (E 0) * I_fus 1 e' (fun i => I i.1) (E 1)) = 0
        rw [hsing1 e' (E 1)]
        have hne1 : (E 1).1 ≠ E₁.1 := fun heq => hnot (Finset.mem_image.mpr
          ⟨E 0, Finset.mem_univ _, funext fun j => by
            fin_cases j
            · rfl
            · exact Subtype.ext heq.symm⟩)
        rw [if_neg hne1, mul_zero, mul_zero]
    · intro f _ hne
      split_ifs with hsum_eq
      · refine Finset.sum_eq_zero fun E _ => ?_
        rw [Fin.prod_univ_two, hsing1 (f 1).1 (E 1)]
        have hne1 : (E 1).1 ≠ E₁.1 := by
          intro heq
          have hf1 : (f 1).1 = e' := by rw [← (E 1).2, heq, E₁.2]
          have hf0 : (f 0).1 = e' := by
            rw [Fin.sum_univ_two] at hsum_eq; omega
          apply hne; funext j; fin_cases j <;> apply Fin.ext <;> simp [f0, hf0, hf1]
        rw [if_neg hne1, mul_zero, mul_zero]
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  -- Express `Pf(C(![E₀, E₁]; ![0, 1]))` via bipartite determinant and Pascal Gram matrix
  let v : StrictPart e' → ℚ := fun E => (twoPt e' g e a x E : ℚ)
  let d0 := b.1.card
  let Sd := { E : StrictPart e' // E.1.card = d0 }
  have hpf_bipart : ∀ (E₀ E₁ : StrictPart e'),
      pfaffianList (cauchyPairEntry p01) (cauchyVerts (m := fun _ : Fin 2 => e') ![E₀, E₁]) =
        if hcard : E₀.1.card = E₁.1.card then
          (-1 : ℚ) ^ (E₀.1.card * (E₀.1.card - 1) / 2) *
          (∏ m ∈ E₁.1, (-1 : ℚ) ^ (m + 1)) *
          Matrix.det (fun i j : Fin E₀.1.card =>
            (Nat.choose
              ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
               (E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩)
              ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ))
        else 0 := by
    intro E₀ E₁
    let M : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) → ℚ := fun x y =>
      cauchyPairEntry p01 (Sum.elim (fun n => ((0 : Fin 2), n)) (fun m => ((1 : Fin 2), m)) x)
        (Sum.elim (fun n => ((0 : Fin 2), n)) (fun m => ((1 : Fin 2), m)) y)
    have hverts : cauchyVerts (m := fun _ : Fin 2 => e') ![E₀, E₁] =
        ((E₀.1.sort (· ≤ ·)).map Sum.inl ++ (E₁.1.sort (· ≤ ·)).map Sum.inr).map
          (Sum.elim (fun n => ((0 : Fin 2), n)) (fun m => ((1 : Fin 2), m))) := by
      unfold cauchyVerts
      simp [List.finRange_succ, List.finRange_zero, List.map_append, List.map_map, Function.comp_def]
    have hpull : pfaffianList (cauchyPairEntry p01) (cauchyVerts (m := fun _ : Fin 2 => e') ![E₀, E₁]) =
        pfaffianList M ((E₀.1.sort (· ≤ ·)).map Sum.inl ++ (E₁.1.sort (· ≤ ·)).map Sum.inr) := by
      rw [hverts]
      -- Pullback of `pfaffianList` along a map
      let gmap : ℕ ⊕ ℕ → Fin 2 × ℕ := Sum.elim (fun n => ((0 : Fin 2), n)) (fun m => ((1 : Fin 2), m))
      have hgen : ∀ (l : List (ℕ ⊕ ℕ)),
          pfaffianList (cauchyPairEntry p01) (l.map gmap) = pfaffianList M l := by
        intro l
        induction hn : l.length using Nat.strong_induction_on generalizing l with
        | _ n ih =>
          cases l with
          | nil => simp [pfaffianList]
          | cons hd tl =>
            simp only [List.map_cons]
            conv_lhs => unfold pfaffianList
            conv_rhs => unfold pfaffianList
            cases tl with
            | nil => simp
            | cons hd2 tl2 =>
              let e : Fin ((hd2 :: tl2).map gmap).length ≃ Fin (hd2 :: tl2).length :=
                finCongr (List.length_map ..)
              refine Fintype.sum_equiv e _ _ fun k => ?_
              have hlt : ((hd2 :: tl2).eraseIdx k.1).length < n := by
                have h1 := List.length_eraseIdx_of_lt (by rw [← List.length_map (f := gmap)]; exact k.2)
                simp only [List.length_cons] at hn h1; omega
              have hmap2 : gmap hd2 :: tl2.map gmap = (hd2 :: tl2).map gmap := rfl
              simp only [hmap2, e, finCongr_apply, Fin.val_cast, List.get_eq_getElem,
                List.getElem_map, List.eraseIdx_map]
              rw [ih _ hlt ((hd2 :: tl2).eraseIdx k.1) rfl]
      exact hgen _
    rw [hpull]
    have hLL : ∀ n₁ n₂, M (Sum.inl n₁) (Sum.inl n₂) = 0 := fun _ _ => by
      simp [M, cauchyPairEntry]
    have hRR : ∀ m₁ m₂, M (Sum.inr m₁) (Sum.inr m₂) = 0 := fun _ _ => by
      simp [M, cauchyPairEntry]
    have hb := pfaffianList_bipartite M hLL hRR E₀.1.card (E₀.1.sort (· ≤ ·)) (E₁.1.sort (· ≤ ·))
      (Finset.length_sort ..)
    split_ifs with hcard
    · rw [hb.2 (by rw [Finset.length_sort, ← hcard])]
      have hM_entry : ∀ (n m : ℕ), M (Sum.inl n) (Sum.inr m) =
          (-1 : ℚ) ^ (m + 1) * (Nat.choose (n + m) n : ℚ) := fun n m => by
        simp only [M, cauchyPairEntry, cauchyKernel, p01, Matrix.cons_val_zero, Matrix.cons_val_one,
          Sum.elim_inl, Sum.elim_inr, Fin.isValue]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have h01q : (0 : ℚ) ≠ 1 := zero_ne_one
        simp only [h01, ↓reduceIte, h01q, zero_sub, inv_neg_one]
        have hpow_eq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + m + 1) = (-1 : ℚ) ^ (m + 1) := by
          rw [← pow_add]
          have : n + (n + m + 1) = (m + 1) + 2 * n := by ring
          rw [this, pow_add, pow_mul]; norm_num
        calc (-1 : ℚ) ^ n * (Nat.choose (n + m) n : ℚ) * (-1 : ℚ) ^ (n + m + 1)
            = (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n + m + 1) * (Nat.choose (n + m) n : ℚ) := by ring
          _ = (-1 : ℚ) ^ (m + 1) * (Nat.choose (n + m) n : ℚ) := by rw [hpow_eq]
      simp_rw [hM_entry]
      have hcol : Matrix.det (fun i j : Fin E₀.1.card =>
          (-1 : ℚ) ^ ((E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩ + 1) *
          (Nat.choose
            ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
             (E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩)
            ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ)) =
          (∏ j : Fin E₀.1.card,
            (-1 : ℚ) ^ ((E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩ + 1)) *
          Matrix.det (fun i j : Fin E₀.1.card =>
            (Nat.choose
              ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
               (E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩)
              ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ)) := by
        let M2 : Matrix (Fin E₀.1.card) (Fin E₀.1.card) ℚ := fun i j =>
          (Nat.choose
            ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
             (E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩)
            ((E₀.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ)
        exact Matrix.det_mul_row
          (fun j : Fin E₀.1.card =>
            (-1 : ℚ) ^ ((E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩ + 1))
          M2
      rw [hcol]
      have hprod_eq : (∏ j : Fin E₀.1.card,
          (-1 : ℚ) ^ ((E₁.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcard]; exact j.2⟩ + 1)) =
          ∏ m ∈ E₁.1, (-1 : ℚ) ^ (m + 1) := by
        rw [finset_prod_eq_sort_prod E₁.1 (fun m => (-1 : ℚ) ^ (m + 1))]
        have hlen1 : ((E₁.1.sort (· ≤ ·)).map (fun m => (-1 : ℚ) ^ (m + 1))).length = E₀.1.card := by
          rw [List.length_map, Finset.length_sort, ← hcard]
        rw [list_prod_eq_fin_prod]
        exact (Fintype.prod_equiv (finCongr hlen1) _ _ fun j => by
          simp [List.get_eq_getElem]).symm
      rw [hprod_eq]; ring
    · exact hb.1 (by rw [Finset.length_sort, Finset.length_sort]; exact hcard)
  -- Positive-definite sum over `E₀, E₁ : Sd`
  let sortE : Sd → Fin d0 → ℕ := fun E i =>
    (E.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, E.2]; exact i.2⟩
  let Gmat : Sd → Sd → ℚ := fun E₀ E₁ =>
    Matrix.det (fun i j : Fin d0 => (Nat.choose (sortE E₀ i + sortE E₁ j) (sortE E₀ i) : ℚ))
  have hsum_gram0 : ∑ E₁ : Sd, ∑ E₀ : Sd, v E₀.1 * v E₁.1 * Gmat E₀ E₁ = 0 := by
    refine Finset.sum_eq_zero fun E₁ _ => ?_
    have hE₁c : E₁.1.1.card = d0 := E₁.2
    have h0 := horth E₁.1
    simp_rw [hpf_bipart] at h0
    have hsign_ne : ((-1 : ℚ) ^ (d0 * (d0 - 1) / 2) * ∏ m ∈ E₁.1.1, (-1 : ℚ) ^ (m + 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num))
    have hinner0 : ∑ E₀ : Sd, v E₀.1 * Gmat E₀ E₁ = 0 := by
      have hfactor : ((-1 : ℚ) ^ (d0 * (d0 - 1) / 2) * ∏ m ∈ E₁.1.1, (-1 : ℚ) ^ (m + 1)) *
          (∑ E₀ : Sd, v E₀.1 * Gmat E₀ E₁) = 0 := by
        rw [← h0, Finset.mul_sum]
        let S_d : Finset (StrictPart e') := Finset.univ.filter fun E => E.1.card = d0
        rw [← Finset.sum_subset (Finset.subset_univ S_d)]
        · let eSd : Sd ≃ { E : StrictPart e' // E ∈ S_d } :=
            { toFun := fun E => ⟨E.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, E.2⟩⟩
              invFun := fun E => ⟨E.1, (Finset.mem_filter.mp E.2).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [← Finset.sum_coe_sort S_d]
          refine Fintype.sum_equiv eSd _ _ fun E₀ => ?_
          change _ = (if hcard : E₀.1.1.card = E₁.1.1.card then _ else 0) * (twoPt e' g e a x E₀.1 : ℚ)
          have hE₀c : E₀.1.1.card = d0 := E₀.2
          have hcc : E₀.1.1.card = E₁.1.1.card := hE₀c.trans hE₁c.symm
          rw [dif_pos hcc]
          have hdet_eq : Matrix.det (fun i j : Fin E₀.1.1.card =>
              (Nat.choose
                ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
                 (E₁.1.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcc]; exact j.2⟩)
                ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ)) =
              Gmat E₀ E₁ := by
            let f : ∀ (k : ℕ) (hk : k = d0),
                Matrix.det (fun i j : Fin k =>
                  (Nat.choose
                    ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hE₀c, ← hk]; exact i.2⟩ +
                     (E₁.1.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, hE₁c, ← hk]; exact j.2⟩)
                    ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort, hE₀c, ← hk]; exact i.2⟩) : ℚ)) =
                Gmat E₀ E₁ := by
              intro k hk; subst hk; rfl
            exact f E₀.1.1.card hE₀c
          change ((-1 : ℚ) ^ (d0 * (d0 - 1) / 2) * ∏ m ∈ E₁.1.1, (-1 : ℚ) ^ (m + 1)) * (v E₀.1 * Gmat E₀ E₁) =
            (((-1 : ℚ) ^ (E₀.1.1.card * (E₀.1.1.card - 1) / 2) * ∏ m ∈ E₁.1.1, (-1 : ℚ) ^ (m + 1)) *
              Matrix.det (fun i j : Fin E₀.1.1.card =>
                (Nat.choose
                  ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩ +
                   (E₁.1.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, ← hcc]; exact j.2⟩)
                  ((E₀.1.1.sort (· ≤ ·)).get ⟨i.1, by rw [Finset.length_sort]; exact i.2⟩) : ℚ))) *
            (twoPt e' g e a x E₀.1 : ℚ)
          rw [hdet_eq, hE₀c]; dsimp only [v]; ring
        · intro E₀ _ hnot
          have hne : E₀.1.card ≠ E₁.1.1.card := fun heq =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hE₁c⟩)
          rw [dif_neg hne, zero_mul]
      exact (mul_eq_zero.mp hfactor).resolve_left hsign_ne
    have hmul : (∑ E₀ : Sd, v E₀.1 * v E₁.1 * Gmat E₀ E₁) = v E₁.1 * (∑ E₀ : Sd, v E₀.1 * Gmat E₀ E₁) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun E₀ _ => by ring
    rw [hmul, hinner0, mul_zero]
  -- Apply `choose_vandermonde_sq` + `det_gram_eq_sum_sq` with `N = e' + 1`
  let N := e' + 1
  have hltN : ∀ (E : StrictPart e') (m : ℕ), m ∈ E.1 → m < N := fun E m hm => by
    have h1 : 2 * m + 1 ≤ ∑ i ∈ E.1, (2 * i + 1) :=
      Finset.single_le_sum (f := fun i => 2 * i + 1) (fun _ _ => Nat.zero_le _) hm
    rw [E.2] at h1; omega
  let Kd := { K : Finset (Fin N) // K.card = d0 }
  let L_of : Sd → Fin d0 → Fin N → ℚ := fun E i k => (Nat.choose (sortE E i) k.1 : ℚ)
  let D_EK : Sd → Kd → ℚ := fun E K =>
    Matrix.det (fun i j : Fin d0 =>
      L_of E i ((K.1.sort (· ≤ ·)).get ⟨j.1, by rw [Finset.length_sort, K.2]; exact j.2⟩))
  have hsum_sq0 : ∑ K : Kd, (∑ E : Sd, v E.1 * D_EK E K) ^ 2 = 0 := by
    rw [← hsum_gram0]
    have hstep : ∀ E₁ E₀ : Sd, Gmat E₀ E₁ = ∑ K : Kd, D_EK E₀ K * D_EK E₁ K := by
      intro E₁ E₀
      have hmat : (fun i j : Fin d0 => (Nat.choose (sortE E₀ i + sortE E₁ j) (sortE E₀ i) : ℚ)) =
          (fun i j : Fin d0 => ∑ k : Fin N, L_of E₀ i k * L_of E₁ j k) := by
        funext i j
        have hmem : sortE E₀ i ∈ E₀.1.1 := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
        have hvand := choose_vandermonde_sq (sortE E₀ i) (sortE E₁ j) N (hltN E₀.1 _ hmem)
        dsimp only [L_of]
        exact_mod_cast hvand
      dsimp only [Gmat, D_EK]
      rw [hmat]
      exact det_gram_eq_sum_sq (L_of E₀) (L_of E₁)
    symm
    calc
      ∑ E₁ : Sd, ∑ E₀ : Sd, v E₀.1 * v E₁.1 * Gmat E₀ E₁
        = ∑ E₁ : Sd, ∑ E₀ : Sd, ∑ K : Kd, (v E₀.1 * D_EK E₀ K) * (v E₁.1 * D_EK E₁ K) := by
            refine Finset.sum_congr rfl fun E₁ _ => Finset.sum_congr rfl fun E₀ _ => ?_
            rw [hstep E₁ E₀, Finset.mul_sum]
            refine Finset.sum_congr rfl fun K _ => by ring
      _ = ∑ E₁ : Sd, ∑ K : Kd, ∑ E₀ : Sd, (v E₀.1 * D_EK E₀ K) * (v E₁.1 * D_EK E₁ K) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ K : Kd, ∑ E₁ : Sd, ∑ E₀ : Sd, (v E₀.1 * D_EK E₀ K) * (v E₁.1 * D_EK E₁ K) :=
            Finset.sum_comm
      _ = ∑ K : Kd, (∑ E : Sd, v E.1 * D_EK E K) ^ 2 := by
            refine Finset.sum_congr rfl fun K _ => ?_
            rw [sq, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun E₀ _ => by rw [Finset.mul_sum]
  -- Extract `K_b := b.1` embedded in `Fin N`!
  let K_b_set : Finset (Fin N) := Finset.univ.filter fun k => k.1 ∈ b.1
  have hKb_card : K_b_set.card = d0 := by
    have hbij : Finset.image Fin.val K_b_set = b.1 := by
      ext m; simp only [Finset.mem_image, K_b_set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hm => ⟨⟨m, hltN b m hm⟩, hm, rfl⟩⟩
    change K_b_set.card = b.1.card
    rw [← hbij, Finset.card_image_of_injective _ Fin.val_injective]
  let K_b : Kd := ⟨K_b_set, hKb_card⟩
  have hsq_b := (Finset.sum_eq_zero_iff_of_nonneg (fun (K : Kd) _ => sq_nonneg _)).mp hsum_sq0 K_b (Finset.mem_univ _)
  have hlin_b := sq_eq_zero_iff.mp hsq_b
  -- Compare `(K_b.1.sort (· ≤ ·)).map Fin.val` with `b.1.sort (· ≤ ·)`
  have hsort_Kb : (K_b.1.sort (· ≤ ·)).map Fin.val = b.1.sort (· ≤ ·) := by
    have hperm : ((K_b.1.sort (· ≤ ·)).map Fin.val).Perm (b.1.sort (· ≤ ·)) := by
      have hnd1 : ((K_b.1.sort (· ≤ ·)).map Fin.val).Nodup :=
        (Finset.sort_nodup K_b.1 (· ≤ ·)).map Fin.val_injective
      have hnd2 : (b.1.sort (· ≤ ·)).Nodup := Finset.sort_nodup b.1 (· ≤ ·)
      rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
      intro m
      simp only [List.mem_map, Finset.mem_sort, K_b, K_b_set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hm => ⟨⟨m, hltN b m hm⟩, hm, rfl⟩⟩
    have hpw1 : ((K_b.1.sort (· ≤ ·)).map Fin.val).Pairwise (· ≤ ·) :=
      (Finset.pairwise_sort K_b.1 (· ≤ ·)).map Fin.val (fun _ _ h => h)
    have hpw2 : (b.1.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort b.1 (· ≤ ·)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
  let bSub : Sd := ⟨b, rfl⟩
  have hval_b : ∑ E : Sd, v E.1 * (if E = bSub then (1 : ℚ) else 0) = 0 := by
    trans (∑ E : Sd, v E.1 * D_EK E K_b)
    swap
    · exact hlin_b
    refine Finset.sum_congr rfl fun E _ => ?_
    congr 1
    have hdelta := choose_det_strictPart_eq_delta E.1 b E.2 rfl
    have hiff : (E = bSub) ↔ (E.1 = b) := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp_rw [hiff]
    rw [← hdelta]
    dsimp only [D_EK, L_of, sortE]
    congr 1; funext i j
    congr 2
    have h1 := congrArg (fun l : List ℕ => l[j.1]?) hsort_Kb
    have hlt1 : j.1 < (K_b.1.sort (· ≤ ·)).length := by rw [Finset.length_sort, K_b.2]; exact j.2
    have hlt2 : j.1 < (b.1.sort (· ≤ ·)).length := by rw [Finset.length_sort]; exact j.2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
      Option.map_some, Option.some.injEq] at h1
    simpa [List.get_eq_getElem] using h1.symm
  rw [Finset.sum_eq_single bSub] at hval_b
  · rw [if_pos rfl, mul_one] at hval_b
    dsimp only [v, bSub] at hval_b
    exact_mod_cast hval_b
  · intro E _ hne; rw [if_neg hne, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-! ## Section 3: Algebraic Partial-Fraction Residue Theorem on `ℙ¹` over any field `K` -/

private lemma isCoprime_X_sub_C {K : Type} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc
    Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ * Polynomial.C (b - a) := by
        rw [map_sub]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]

private lemma partial_fraction_decomp {K : Type} [Field K] :
    ∀ (n : ℕ) (a : Fin n → K), Function.Injective a →
      ∀ (π : Fin n → ℕ) (P : Polynomial K),
        (P = 0 ∨ P.natDegree < ∑ i : Fin n, π i) →
        ∃ R : Fin n → Polynomial K,
          (∀ i : Fin n, (π i = 0 → R i = 0) ∧ (0 < π i → (R i).natDegree < π i)) ∧
          P = ∑ i : Fin n, R i *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ (π j) := by
  intro n
  induction n with
  | zero =>
    intro a _ π P hP
    have hP0 : P = 0 := by
      rcases hP with rfl | hlt
      · rfl
      · simp at hlt
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hP0]⟩
  | succ n ih =>
    intro a ha π P hP
    let Q0 : Polynomial K := (Polynomial.X - Polynomial.C (a 0)) ^ (π 0)
    let Qr : Polynomial K := ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j.succ)) ^ (π j.succ)
    have hQ0_mon : Q0.Monic := (Polynomial.monic_X_sub_C (a 0)).pow (π 0)
    have hQr_mon : Qr.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      (Polynomial.monic_X_sub_C (a j.succ)).pow (π j.succ)
    have hQ0_deg : Q0.natDegree = π 0 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hQr_deg : Qr.natDegree = ∑ j : Fin n, π j.succ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ =>
        (Polynomial.monic_X_sub_C (a j.succ)).pow (π j.succ)]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hcop : IsCoprime Q0 Qr := by
      refine IsCoprime.prod_right fun j _ => ?_
      have hne : a 0 ≠ a j.succ := fun heq => Fin.succ_ne_zero j (ha heq).symm
      exact ((isCoprime_X_sub_C hne).pow_left).pow_right
    obtain ⟨u, v, huv⟩ := hcop
    let R0 : Polynomial K := (P * v) %ₘ Q0
    let q0 : Polynomial K := (P * v) /ₘ Q0
    have hdiv_eq : P * v = R0 + Q0 * q0 := by
      have := Polynomial.modByMonic_add_div (P * v) Q0
      exact this.symm
    let Prest : Polynomial K := P * u + q0 * Qr
    have hP_split : P = R0 * Qr + Prest * Q0 := by
      calc
        P = P * (u * Q0 + v * Qr) := by rw [huv, mul_one]
        _ = (P * v) * Qr + (P * u) * Q0 := by ring
        _ = (R0 + Q0 * q0) * Qr + (P * u) * Q0 := by rw [hdiv_eq]
        _ = R0 * Qr + Prest * Q0 := by dsimp only [Prest]; ring
    have hR0_spec : (π 0 = 0 → R0 = 0) ∧ (0 < π 0 → R0.natDegree < π 0) := by
      constructor
      · intro h0
        have hQ0_1 : Q0 = 1 := by simp [Q0, h0]
        dsimp only [R0]; rw [hQ0_1, Polynomial.modByMonic_one]
      · intro hpos
        have hdeg_lt := Polynomial.degree_modByMonic_lt (P * v) hQ0_mon
        by_cases hR0z : R0 = 0
        · rw [hR0z, Polynomial.natDegree_zero]; exact hpos
        · have := (Polynomial.natDegree_lt_natDegree_iff hR0z).mpr hdeg_lt
          rwa [hQ0_deg] at this
    have hPrest_deg : Prest = 0 ∨ Prest.natDegree < ∑ j : Fin n, π j.succ := by
      by_cases hPr0 : Prest = 0
      · exact Or.inl hPr0
      · right
        have hsum_all : ∑ i : Fin (n + 1), π i = π 0 + ∑ j : Fin n, π j.succ := Fin.sum_univ_succ π
        have hsub : Prest * Q0 = P - R0 * Qr := by
          linear_combination -hP_split
        have hP_lt : P.natDegree < π 0 + ∑ j : Fin n, π j.succ ∨ P = 0 := by
          rcases hP with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl (by omega)
        have hR0Qr_lt : (R0 * Qr).natDegree < π 0 + ∑ j : Fin n, π j.succ ∨ R0 * Qr = 0 := by
          by_cases hR0z : R0 = 0
          · exact Or.inr (by simp [hR0z])
          · left
            have hπ0_pos : 0 < π 0 := Nat.pos_of_ne_zero fun h0 => hR0z (hR0_spec.1 h0)
            rw [Polynomial.natDegree_mul hR0z hQr_mon.ne_zero, hQr_deg]
            have := hR0_spec.2 hπ0_pos; omega
        have hPrQ_lt : (Prest * Q0).natDegree < π 0 + ∑ j : Fin n, π j.succ := by
          rw [hsub]
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le P (R0 * Qr)) ?_
          rw [max_lt_iff]
          constructor
          · rcases hP_lt with hlt | rfl
            · exact hlt
            · rw [Polynomial.natDegree_zero]
              rcases hR0Qr_lt with hlt' | h0'
              · omega
              · rw [h0', sub_zero] at hsub
                exact (mul_ne_zero hPr0 hQ0_mon.ne_zero hsub).elim
          · rcases hR0Qr_lt with hlt | h0'
            · exact hlt
            · rw [h0', Polynomial.natDegree_zero]
              rcases hP_lt with hlt' | rfl
              · omega
              · rw [h0', sub_zero] at hsub
                exact (mul_ne_zero hPr0 hQ0_mon.ne_zero hsub).elim
        rw [Polynomial.natDegree_mul hPr0 hQ0_mon.ne_zero, hQ0_deg] at hPrQ_lt
        omega
    obtain ⟨Rrest, hRrest_spec, hRrest_eq⟩ :=
      ih (fun j => a j.succ) (ha.comp (Fin.succ_injective n)) (fun j => π j.succ) Prest hPrest_deg
    refine ⟨Fin.cases R0 Rrest, fun i => ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => exact hR0_spec
      | succ j => exact hRrest_spec j
    · rw [Fin.sum_univ_succ, hP_split, hRrest_eq, Finset.sum_mul]
      congr 1
      · simp only [Fin.cases_zero]
        congr 1
        dsimp only [Qr]
        have her0 : (Finset.univ.erase (0 : Fin (n + 1))) = Finset.univ.image Fin.succ := by
          ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
          cases i using Fin.cases with
          | zero => simp
          | succ j => exact ⟨fun _ => ⟨j, rfl⟩, fun _ => Fin.succ_ne_zero j⟩
        rw [her0, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.cases_succ]
        rw [mul_assoc]
        congr 1
        have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase j.succ :=
          Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero j).symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ h0_mem, mul_comm Q0]
        congr 1
        have herj : (Finset.univ.erase j.succ).erase (0 : Fin (n + 1)) =
            (Finset.univ.erase j).image Fin.succ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
          cases i using Fin.cases with
          | zero => simp
          | succ k =>
            constructor
            · rintro ⟨_, hne⟩
              exact ⟨k, fun h => hne (congrArg Fin.succ h), rfl⟩
            · rintro ⟨k', hne, heq⟩
              have hkk' : k' = k := Fin.succ_injective n heq
              subst hkk'
              exact ⟨Fin.succ_ne_zero k', fun h => hne (Fin.succ_injective n h)⟩
        rw [herj, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h)]

private lemma poly_comp_X_add_C_top_coeff {K : Type} [Field K]
    (R : Polynomial K) (c : K) (k : ℕ) (hdeg : R.natDegree ≤ k) :
    (R.comp (Polynomial.X + Polynomial.C c)).coeff k = R.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  have hsub : R.support ⊆ Finset.range (k + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hdeg))
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_C_mul]
      have hmon : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).Monic :=
        (Polynomial.monic_X_add_C c).pow k
      have hdegk : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).natDegree = k := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
      have hc1 : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ k).coeff k = 1 := by
        have := hmon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hdegk] at this
      rw [hc1, mul_one]
    · intro i hi hne
      have hilt : i < k := by
        have := Finset.mem_range.mp hi; omega
      simp only [Polynomial.coeff_C_mul]
      have hdeg_lt : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ i).natDegree < k := by
        have h1 : ((Polynomial.X + Polynomial.C c : Polynomial K) ^ i).natDegree ≤ i :=
          (Polynomial.natDegree_pow_le).trans (by
            have : (Polynomial.X + Polynomial.C c : Polynomial K).natDegree ≤ 1 := by
              refine (Polynomial.natDegree_add_le _ _).trans ?_
              simp [Polynomial.natDegree_C]
            nlinarith)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
  · intro i _ hnot
    rw [Polynomial.notMem_support_iff.mp hnot, map_zero, zero_mul, Polynomial.coeff_zero]

private lemma residue_sum_eq_zero {K : Type} [Field K] {n : ℕ}
    (a : Fin n → K) (ha : Function.Injective a) (π : Fin n → ℕ)
    (P : Polynomial K) (hP : P = 0 ∨ P.natDegree + 2 ≤ ∑ i : Fin n, π i)
    (invD : Fin n → PowerSeries K)
    (hinvD : ∀ i : Fin n,
      ((∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) : Polynomial K) :
        PowerSeries K) * invD i = 1) :
    ∑ i : Fin n,
      (if π i = 0 then (0 : K)
       else PowerSeries.coeff (π i - 1)
         (((P.comp (Polynomial.X + Polynomial.C (a i)) : Polynomial K) : PowerSeries K) * invD i)) = 0 := by
  have hP_lt : P = 0 ∨ P.natDegree < ∑ i : Fin n, π i := by
    rcases hP with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr (by omega)
  obtain ⟨R, hR_spec, hR_eq⟩ := partial_fraction_decomp n a ha π P hP_lt
  -- Step 1: Identify each residue with `(R i).coeff (π i - 1)`
  have hres_eq : ∀ i : Fin n,
      (if π i = 0 then (0 : K)
       else PowerSeries.coeff (π i - 1)
         (((P.comp (Polynomial.X + Polynomial.C (a i)) : Polynomial K) : PowerSeries K) * invD i)) =
      (if π i = 0 then 0 else (R i).coeff (π i - 1)) := by
    intro i
    split_ifs with hπ0
    · rfl
    · have hP_comp : P.comp (Polynomial.X + Polynomial.C (a i)) =
          ∑ k : Fin n,
            (R k).comp (Polynomial.X + Polynomial.C (a i)) *
            ∏ j ∈ Finset.univ.erase k, (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) := by
        rw [hR_eq, Polynomial.sum_comp]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Polynomial.mul_comp, Polynomial.prod_comp]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        ring
      rw [hP_comp]
      have hcoe_sum : ∀ (s : Finset (Fin n)) (g : Fin n → Polynomial K),
          ((∑ k ∈ s, g k : Polynomial K) : PowerSeries K) =
            ∑ k ∈ s, ((g k : Polynomial K) : PowerSeries K) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [hcoe_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single i]
      · rw [Polynomial.coe_mul, mul_assoc, hinvD i, mul_one, Polynomial.coeff_coe]
        exact poly_comp_X_add_C_top_coeff (R i) (a i) (π i - 1)
          (Nat.le_sub_one_of_lt ((hR_spec i).2 (Nat.pos_of_ne_zero hπ0)))
      · intro k _ hki
        have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem, sub_self, map_zero, add_zero]
        -- Factor out `X ^ (π i)` in `PowerSeries K`
        let restPS : PowerSeries K :=
          (((R k).comp (Polynomial.X + Polynomial.C (a i)) *
            ∏ j ∈ (Finset.univ.erase k).erase i,
              (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j) : Polynomial K) : PowerSeries K) * invD i
        have hfac : ((((R k).comp (Polynomial.X + Polynomial.C (a i)) *
            (Polynomial.X ^ (π i) *
              ∏ j ∈ (Finset.univ.erase k).erase i,
                (Polynomial.X + Polynomial.C (a i - a j)) ^ (π j)) : Polynomial K) : PowerSeries K) * invD i) =
            (PowerSeries.X : PowerSeries K) ^ (π i) * restPS := by
          dsimp only [restPS]
          push_cast
          ring
        rw [hfac, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum_p := Finset.mem_antidiagonal.mp hp
        rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  simp_rw [hres_eq]
  -- Step 2: Compare `coeff ((∑ j, π j) - 1)` on both sides of `hR_eq`
  by_cases hsum0 : ∑ j : Fin n, π j = 0
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hi0 : π i = 0 := by
      have := Finset.single_le_sum (f := π) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [if_pos hi0]
  · let S := ∑ j : Fin n, π j
    have hLHS0 : P.coeff (S - 1) = 0 := by
      rcases hP with rfl | hle
      · exact Polynomial.coeff_zero _
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hR_eq, Polynomial.finsetSum_coeff] at hLHS0
    trans (∑ b : Fin n,
      (R b * ∏ j ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (a j)) ^ (π j)).coeff (S - 1))
    swap
    · exact hLHS0
    refine Finset.sum_congr rfl fun i _ => ?_
    let Q_i : Polynomial K := ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j)) ^ (π j)
    have hQi_mon : Q_i.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ =>
      (Polynomial.monic_X_sub_C (a j)).pow (π j)
    have hQi_deg : Q_i.natDegree = S - π i := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ =>
        (Polynomial.monic_X_sub_C (a j)).pow (π j)]
      have h1 : ∑ j ∈ Finset.univ.erase i, ((Polynomial.X - Polynomial.C (a j) : Polynomial K) ^ (π j)).natDegree =
          ∑ j ∈ Finset.univ.erase i, π j := Finset.sum_congr rfl fun j _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have h2 := Finset.add_sum_erase Finset.univ π (Finset.mem_univ i)
      rw [h1]; omega
    split_ifs with hπ0
    · rw [(hR_spec i).1 hπ0, zero_mul, Polynomial.coeff_zero]
    · have hπ_pos : 0 < π i := Nat.pos_of_ne_zero hπ0
      have hπ_le : π i ≤ S := Finset.single_le_sum (f := π) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS1 : S - 1 = (π i - 1) + Q_i.natDegree := by rw [hQi_deg]; omega
      rw [hS1]
      have hRi_le : (R i).natDegree ≤ π i - 1 := Nat.le_sub_one_of_lt ((hR_spec i).2 hπ_pos)
      change (R i).coeff (π i - 1) = (R i * Q_i).coeff ((π i - 1) + Q_i.natDegree)
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single ((π i - 1, Q_i.natDegree))]
      · dsimp only
        have hlc1 : Q_i.coeff Q_i.natDegree = 1 := hQi_mon.leadingCoeff
        rw [hlc1, mul_one]
      · rintro ⟨x, y⟩ hmem hne
        have hxy : x + y = (π i - 1) + Q_i.natDegree := Finset.mem_antidiagonal.mp hmem
        by_cases hx : π i - 1 < x
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hRi_le hx), zero_mul]
        · have hy : Q_i.natDegree < y := by
            by_contra hle; push Not at hle
            exact hne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hy, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-! ## Section 4A: Pfaffian clearing, Frobenius stretch, and twin-paired Laurent expansion -/

private lemma cauchyPairEntry_skew {K : Type} [Field K] {k : ℕ} (z : Fin k → K)
    (x y : Fin k × ℕ) : cauchyPairEntry z y x = - cauchyPairEntry z x y := by
  unfold cauchyPairEntry cauchyKernel
  by_cases h : x.1 = y.1
  · rw [if_pos h.symm, if_pos h, neg_zero]
  · have h' : y.1 ≠ x.1 := Ne.symm h
    simp only [h, h', ↓reduceIte]
    by_cases hz : z x.1 = z y.1
    · rw [if_pos hz.symm, if_pos hz, neg_zero]
    · have hz' : z y.1 ≠ z x.1 := Ne.symm hz
      simp only [hz, hz', ↓reduceIte]
      have hch : Nat.choose (y.2 + x.2) y.2 = Nat.choose (x.2 + y.2) x.2 := by
        rw [add_comm y.2 x.2, Nat.choose_symm_add]
      have hsub : (z y.1 - z x.1)⁻¹ ^ (y.2 + x.2 + 1) =
          (-1 : K) ^ (x.2 + y.2 + 1) * (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1) := by
        rw [add_comm y.2 x.2, ← neg_sub (z x.1) (z y.1), inv_neg, neg_eq_neg_one_mul, mul_pow]
      rw [hch, hsub]
      have hpow : (-1 : K) ^ y.2 * (-1 : K) ^ (x.2 + y.2 + 1) = - (-1 : K) ^ x.2 := by
        rw [← pow_add]
        have heq : y.2 + (x.2 + y.2 + 1) = (x.2 + 1) + 2 * y.2 := by ring
        rw [heq, pow_add, pow_mul]
        norm_num [pow_succ]
      calc (-1 : K) ^ y.2 * (Nat.choose (x.2 + y.2) x.2 : K) *
            ((-1 : K) ^ (x.2 + y.2 + 1) * (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1))
          = ((-1 : K) ^ y.2 * (-1 : K) ^ (x.2 + y.2 + 1)) * (Nat.choose (x.2 + y.2) x.2 : K) *
            (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1) := by ring
        _ = - ((-1 : K) ^ x.2 * (Nat.choose (x.2 + y.2) x.2 : K) *
            (z x.1 - z y.1)⁻¹ ^ (x.2 + y.2 + 1)) := by rw [hpow]; ring

private lemma pfaffianList_swap_adj {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) (a : List α) (x y : α) (d : List α) :
    pfaffianList M (a ++ y :: x :: d) = - pfaffianList M (a ++ x :: y :: d) := by
  let l1 := a ++ x :: y :: d
  let l2 := a ++ y :: x :: d
  have hlen : l2.length = l1.length := by simp [l1, l2]
  let i0 : Fin l1.length := ⟨a.length, by simp [l1]⟩
  let i1 : Fin l1.length := ⟨a.length + 1, by simp [l1]⟩
  have hi_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  let σ : Equiv.Perm (Fin l1.length) := Equiv.swap i0 i1
  have hl1 : l1 = List.ofFn (fun i : Fin l1.length => l1.get i) := (List.ofFn_get l1).symm
  have hl2 : l2 = List.ofFn (fun i : Fin l1.length => l1.get (σ i)) := by
    apply List.ext_get (by simp [l1, l2]; omega)
    intro k hk1 hk2
    rw [List.get_ofFn]
    simp only [List.get_eq_getElem, Fin.cast_mk]
    by_cases hlt : k < a.length
    · have hσ : σ ⟨k, by simpa using hk2⟩ = ⟨k, by simpa using hk2⟩ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
          simp [i0, i1] at this <;> omega
      rw [hσ]
      simp [l1, l2, List.getElem_append_left hlt]
    · by_cases heq0 : k = a.length
      · have hσ : σ ⟨k, by simpa using hk2⟩ = i1 := by
          have : (⟨k, by simpa using hk2⟩ : Fin l1.length) = i0 := Fin.ext heq0
          rw [this]; exact Equiv.swap_apply_left i0 i1
        rw [hσ]
        have hge : a.length ≤ k := by omega
        have hge1 : a.length ≤ a.length + 1 := by omega
        simp [l1, l2, i1, List.getElem_append_right hge1, heq0]
      · by_cases heq1 : k = a.length + 1
        · have hσ : σ ⟨k, by simpa using hk2⟩ = i0 := by
            have : (⟨k, by simpa using hk2⟩ : Fin l1.length) = i1 := Fin.ext heq1
            rw [this]; exact Equiv.swap_apply_right i0 i1
          rw [hσ]
          simp [l1, l2, i0, heq1]
        · have hσ : σ ⟨k, by simpa using hk2⟩ = ⟨k, by simpa using hk2⟩ := by
            apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;> have := congrArg Fin.val h <;>
              simp [i0, i1] at this <;> omega
          rw [hσ]
          have hge : a.length ≤ k := by omega
          have hsub : k - a.length = (k - a.length - 2) + 2 := by omega
          simp only [l1, l2, List.getElem_append_right hge]
          have hopt : (y :: x :: d)[k - a.length]? = (x :: y :: d)[k - a.length]? := by
            rw [hsub]; rfl
          have hlt2 : k - a.length < (y :: x :: d).length := by
            have := hk1; simp only [l2, List.length_append] at this; omega
          have hlt1 : k - a.length < (x :: y :: d).length := by
            have := hk1; simp only [l2, List.length_append, List.length_cons] at this ⊢; omega
          rw [List.getElem?_eq_getElem hlt2, List.getElem?_eq_getElem hlt1] at hopt
          exact Option.some.inj hopt
  change pfaffianList M l2 = - pfaffianList M l1
  rw [hl2]
  conv_rhs => rw [hl1]
  have hperm := local_conc_step1.2.2.2.2.2.2 M hskew (fun i : Fin l1.length => l1.get i) σ
  change pfaffianList M (List.ofFn ((fun i : Fin l1.length => l1.get i) ∘ σ)) = _
  rw [hperm, Equiv.Perm.sign_swap hi_ne]
  simp

private lemma pfaffianList_swap_single {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) (a : List α) :
    ∀ (b : List α) (x : α) (d : List α),
      pfaffianList M (a ++ b ++ x :: d) = (-1 : R) ^ b.length * pfaffianList M (a ++ x :: b ++ d) := by
  intro b
  induction b using List.reverseRecOn with
  | nil => intro x d; simp
  | append_singleton b' y ih =>
    intro x d
    have h1 : a ++ (b' ++ [y]) ++ x :: d = (a ++ b') ++ y :: x :: d := by simp [List.append_assoc]
    have h2 : (a ++ b') ++ x :: y :: d = a ++ b' ++ x :: (y :: d) := by simp [List.append_assoc]
    have h3 : a ++ x :: b' ++ y :: d = a ++ x :: (b' ++ [y]) ++ d := by simp [List.append_assoc]
    rw [h1, pfaffianList_swap_adj M hskew (a ++ b') x y d, h2, ih x (y :: d), h3]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

private lemma pfaffianList_swap_mid {α R : Type} [CommRing R] (M : α → α → R)
    (hskew : ∀ x y, M y x = - M x y) :
    ∀ (c a b : List α),
      pfaffianList M (a ++ b ++ c) = (-1 : R) ^ (b.length * c.length) * pfaffianList M (a ++ c ++ b) := by
  intro c
  induction c with
  | nil => intro a b; simp
  | cons x c' ih =>
    intro a b
    rw [pfaffianList_swap_single M hskew a b x c']
    have h1 : a ++ x :: b ++ c' = (a ++ [x]) ++ b ++ c' := by simp [List.append_assoc]
    have h2 : (a ++ [x]) ++ c' ++ b = a ++ (x :: c') ++ b := by simp [List.append_assoc]
    rw [h1, ih (a ++ [x]) b, h2]
    simp only [List.length_cons, Nat.mul_succ, pow_add]
    ring

private def powExpand {K : Type} [CommRing K] (P : ℕ) (_hP : 0 < P) (f : PowerSeries K) :
    PowerSeries K :=
  PowerSeries.mk fun n => if P ∣ n then PowerSeries.coeff (n / P) f else 0

private lemma coeff_powExpand {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (powExpand P hP f) = if P ∣ n then PowerSeries.coeff (n / P) f else 0 := by
  simp [powExpand]

private lemma powExpand_add {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f g : PowerSeries K) :
    powExpand P hP (f + g) = powExpand P hP f + powExpand P hP g := by
  ext n
  simp only [map_add, coeff_powExpand]
  split_ifs <;> simp

private lemma powExpand_one {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) :
    powExpand P hP (1 : PowerSeries K) = 1 := by
  ext n
  rw [coeff_powExpand]
  cases n with
  | zero => simp
  | succ n =>
    by_cases hd : P ∣ n + 1
    · rw [if_pos hd]
      have hne : (n + 1) / P ≠ 0 := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq
        rw [hq, Nat.mul_div_cancel_left q hP]; exact hq0
      rw [PowerSeries.coeff_one, PowerSeries.coeff_one, if_neg hne, if_neg (Nat.succ_ne_zero n)]
    · rw [if_neg hd, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n)]

private lemma powExpand_C {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (c : K) :
    powExpand P hP (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  rw [coeff_powExpand]
  cases n with
  | zero => simp
  | succ n =>
    by_cases hd : P ∣ n + 1
    · rw [if_pos hd]
      have hne : (n + 1) / P ≠ 0 := by
        obtain ⟨q, hq⟩ := hd
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq
        rw [hq, Nat.mul_div_cancel_left q hP]; exact hq0
      rw [PowerSeries.coeff_C, PowerSeries.coeff_C, if_neg hne, if_neg (Nat.succ_ne_zero n)]
    · rw [if_neg hd, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]

private lemma powExpand_X {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) :
    powExpand P hP (PowerSeries.X : PowerSeries K) = PowerSeries.X ^ P := by
  ext n
  rw [coeff_powExpand, PowerSeries.coeff_X_pow]
  by_cases hd : P ∣ n
  · rw [if_pos hd]
    by_cases hEq : n = P
    · subst hEq
      rw [if_pos rfl, Nat.div_self hP, PowerSeries.coeff_X, if_pos rfl]
    · rw [if_neg hEq]
      have hne1 : n / P ≠ 1 := by
        intro h1; obtain ⟨q, hq⟩ := hd
        rw [hq, Nat.mul_div_cancel_left q hP] at h1
        subst h1; exact hEq (by rw [hq, mul_one])
      rw [PowerSeries.coeff_X, if_neg hne1]
  · rw [if_neg hd]
    have hEq : n ≠ P := fun h => hd (h ▸ dvd_refl P)
    rw [if_neg hEq]

private lemma powExpand_mul {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (f g : PowerSeries K) :
    powExpand P hP (f * g) = powExpand P hP f * powExpand P hP g := by
  ext n
  rw [coeff_powExpand]
  conv_rhs => rw [PowerSeries.coeff_mul]
  simp_rw [coeff_powExpand]
  by_cases hd : P ∣ n
  · rw [if_pos hd, PowerSeries.coeff_mul]
    obtain ⟨q, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left q hP]
    let imgSet : Finset (ℕ × ℕ) := (Finset.antidiagonal q).image (fun p => (P * p.1, P * p.2))
    have hsub : imgSet ⊆ Finset.antidiagonal (P * q) := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_antidiagonal] at hp ⊢
      dsimp only
      rw [← mul_add, hp]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun p _ => ?_
        simp [Nat.mul_div_cancel_left _ hP]
      · intro p₁ _ p₂ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left hP heq.1) (Nat.eq_of_mul_eq_mul_left hP heq.2)
    · intro x hx hnot
      by_cases h1 : P ∣ x.1
      · by_cases h2 : P ∣ x.2
        · exfalso; apply hnot
          obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          rw [Finset.mem_antidiagonal] at hx
          have hab : a + b = q := by
            have : P * (a + b) = P * q := by linarith
            exact Nat.eq_of_mul_eq_mul_left hP this
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_antidiagonal.mpr hab, Prod.ext ha.symm hb.symm⟩
        · simp [h2]
      · simp [h1]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : P ∣ x.1
    · have h2 : ¬ P ∣ x.2 := by
        intro h2
        rw [Finset.mem_antidiagonal] at hx
        exact hd (hx ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

private lemma powExpand_prod {K : Type} [CommRing K] {ι : Type*} (P : ℕ) (hP : 0 < P)
    (s : Finset ι) (f : ι → PowerSeries K) :
    powExpand P hP (∏ i ∈ s, f i) = ∏ i ∈ s, powExpand P hP (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [powExpand_one]
  | insert a s ha ih => simp [Finset.prod_insert ha, powExpand_mul, ih]

private lemma powExpand_X_pow {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (k : ℕ) :
    powExpand P hP ((PowerSeries.X : PowerSeries K) ^ k) = PowerSeries.X ^ (P * k) := by
  induction k with
  | zero => simp [powExpand_one]
  | succ k ih =>
    rw [pow_succ, powExpand_mul, ih, powExpand_X, ← pow_add, Nat.mul_succ]

private lemma powExpand_poly {K : Type} [CommRing K] (P : ℕ) (hP : 0 < P) (q : Polynomial K) :
    powExpand P hP (q : PowerSeries K) = ((q.comp (Polynomial.X ^ P) : Polynomial K) : PowerSeries K) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.coe_add, powExpand_add, ih₁, ih₂, Polynomial.add_comp, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp, ← pow_mul]
    push_cast
    rw [powExpand_mul, powExpand_C, powExpand_X_pow]

private lemma poly_comp_add_pow_charP (p : ℕ) [Fact (Nat.Prime p)]
    {K : Type} [Field K] [Algebra (ZMod p) K] (e_P : ℕ) (c : K) :
    (Polynomial.X + Polynomial.C c : Polynomial K) ^ (p ^ e_P) =
      Polynomial.X ^ (p ^ e_P) + Polynomial.C (c ^ (p ^ e_P)) := by
  have : CharP K p := charP_of_algebra_zmod p K
  have h := map_add (frobPowHom (Polynomial K) p e_P) Polynomial.X (Polynomial.C c)
  simp only [frobPowHom_apply] at h
  rw [h, map_pow]

private lemma powExpand_comp_shift_charP (p : ℕ) [Fact (Nat.Prime p)]
    {K : Type} [Field K] [Algebra (ZMod p) K] (e_P : ℕ) (q : Polynomial K) (c : K) :
    (((q.comp (Polynomial.X ^ (p ^ e_P))).comp (Polynomial.X + Polynomial.C c) : Polynomial K) :
      PowerSeries K) =
    powExpand (p ^ e_P) (pow_pos (Fact.out : Nat.Prime p).pos e_P)
      ((q.comp (Polynomial.X + Polynomial.C (c ^ (p ^ e_P))) : Polynomial K) : PowerSeries K) := by
  have hP : 0 < p ^ e_P := pow_pos (Fact.out : Nat.Prime p).pos e_P
  rw [powExpand_poly (p ^ e_P) hP]
  congr 1
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc]
  congr 1
  rw [Polynomial.pow_comp, Polynomial.X_comp, poly_comp_add_pow_charP p e_P c,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]

private def shiftRat {K : Type} [Field K] (c : K) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := Polynomial K) (K := RatFunc K)
    (g := (algebraMap (Polynomial K) (RatFunc K)).comp
      (Polynomial.compRingHom (Polynomial.X + Polynomial.C c)))
    (by
      intro q₁ q₂ hq
      have h1 : q₁.comp (Polynomial.X + Polynomial.C c) = q₂.comp (Polynomial.X + Polynomial.C c) :=
        (IsFractionRing.injective (Polynomial K) (RatFunc K)) hq
      have h2 := congrArg (fun p => p.comp (Polynomial.X - Polynomial.C c)) h1
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        sub_add_cancel, Polynomial.comp_X] at h2
      exact h2)

private lemma shiftRat_algebraMap {K : Type} [Field K] (c : K) (q : Polynomial K) :
    shiftRat c (algebraMap (Polynomial K) (RatFunc K) q) =
      algebraMap (Polynomial K) (RatFunc K) (q.comp (Polynomial.X + Polynomial.C c)) := by
  unfold shiftRat
  exact IsFractionRing.lift_algebraMap _ q

private lemma shiftRat_C {K : Type} [Field K] (c a : K) :
    shiftRat c (RatFunc.C a) = RatFunc.C a := by
  have hC : RatFunc.C a = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a) := rfl
  rw [hC, shiftRat_algebraMap, Polynomial.C_comp]

private lemma shiftRat_X {K : Type} [Field K] (c : K) :
    shiftRat c (RatFunc.X : RatFunc K) = RatFunc.X + RatFunc.C c := by
  have hX : (RatFunc.X : RatFunc K) = algebraMap (Polynomial K) (RatFunc K) Polynomial.X := rfl
  have hC : RatFunc.C c = algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c) := rfl
  rw [hX, shiftRat_algebraMap, Polynomial.X_comp, map_add, ← hX, ← hC]

private def energyAt {m : ℕ} (l : List (Fin (m + 1) × ℕ)) (x : Fin (m + 1)) : ℕ :=
  ((l.filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1)).sum

private def capOf {m : ℕ} (l : List (Fin (m + 1) × ℕ)) (u : Fin m) : ℕ :=
  (energyAt l (Fin.castSucc u) + energyAt l (Fin.last m)) / 2

private lemma energyAt_cons {m : ℕ} (a : Fin (m + 1) × ℕ) (rest : List (Fin (m + 1) × ℕ))
    (x : Fin (m + 1)) :
    energyAt (a :: rest) x = (if a.1 = x then 2 * a.2 + 1 else 0) + energyAt rest x := by
  unfold energyAt
  by_cases h : a.1 = x
  · simp [h]
  · simp [h]

private lemma energyAt_eraseIdx {m : ℕ} :
    ∀ (l : List (Fin (m + 1) × ℕ)) (k : Fin l.length) (x : Fin (m + 1)),
      energyAt l x = (if (l.get k).1 = x then 2 * (l.get k).2 + 1 else 0) +
        energyAt (l.eraseIdx k.1) x := by
  intro l
  induction l with
  | nil => intro k; exact Fin.elim0 k
  | cons a rest ih =>
    intro k x
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.eraseIdx_zero, List.tail_cons, List.get_eq_getElem,
        List.getElem_cons_zero]
      exact energyAt_cons a rest x
    | succ k' =>
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
      rw [energyAt_cons, energyAt_cons, ih k' x]
      simp only [List.get_eq_getElem]
      ring

private lemma pfaffClearPoly {K : Type} [Field K] {m : ℕ} (t : Fin m → K)
    (ht : Function.Injective t) :
    ∀ (n : ℕ) (l : List (Fin (m + 1) × ℕ)), l.length = n →
      ∃ P : Polynomial K,
        (P = 0 ∨ P.natDegree ≤ ∑ u : Fin m, capOf l u) ∧
        (algebraMap (Polynomial K) (RatFunc K) P =
          (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
            ((Polynomial.X - Polynomial.C (t u)) ^ (capOf l u))) *
          pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) l) ∧
        (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
          P.eval s₀ =
            (∏ u : Fin m, (s₀ - t u) ^ (capOf l u)) *
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hlen
    rcases l with _ | ⟨x, rest⟩
    · refine ⟨1, Or.inr (by simp), ?_, fun _ _ => by simp [capOf, energyAt, pfaffianList]⟩
      simp [capOf, energyAt, pfaffianList]
    · rcases rest with _ | ⟨y, rest'⟩
      · refine ⟨0, Or.inl rfl, ?_, fun _ _ => by simp [pfaffianList]⟩
        simp [pfaffianList]
      · let tail := y :: rest'
        have hrec : ∀ k : Fin tail.length,
            ∃ P_k : Polynomial K,
              (P_k = 0 ∨ P_k.natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u) ∧
              (algebraMap (Polynomial K) (RatFunc K) P_k =
                (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                  ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) *
                ((-1 : RatFunc K) ^ k.1 *
                  cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x (tail.get k) *
                  pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X))
                    (tail.eraseIdx k.1))) ∧
              (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
                P_k.eval s₀ =
                  (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) *
                  ((-1 : K) ^ k.1 *
                    cauchyPairEntry (Fin.snoc t s₀) x (tail.get k) *
                    pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) (tail.eraseIdx k.1))) := by
          intro k
          let z := tail.get k
          let rem := tail.eraseIdx k.1
          have hrem_lt : rem.length < n := by
            have h1 : rem.length = tail.length - 1 := List.length_eraseIdx_of_lt k.2
            have h2 : tail.length + 1 = n := by simpa [tail] using hlen
            omega
          obtain ⟨P_rem, hdeg_rem, hrat_rem, hev_rem⟩ := ih rem.length hrem_lt rem rfl
          have hen_split : ∀ v : Fin (m + 1),
              energyAt (x :: tail) v =
                (if x.1 = v then 2 * x.2 + 1 else 0) +
                (if z.1 = v then 2 * z.2 + 1 else 0) +
                energyAt rem v := fun v => by
            rw [energyAt_cons, energyAt_eraseIdx tail k v]; ring
          have hcap_le : ∀ u : Fin m, capOf rem u ≤ capOf (x :: tail) u := fun u => by
            unfold capOf
            have h1 := hen_split (Fin.castSucc u)
            have h2 := hen_split (Fin.last m)
            omega
          -- Case split on `x.1` and `z.1` via `Fin.lastCases`
          by_cases hx_last : x.1 = Fin.last m
          · by_cases hz_last : z.1 = Fin.last m
            · -- Both at `Fin.last m`: entry is `0`
              refine ⟨0, Or.inl rfl, ?_, fun s₀ _ => ?_⟩
              · have h0 : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z = 0 := by
                  simp [cauchyPairEntry, hx_last, hz_last]
                change algebraMap (Polynomial K) (RatFunc K) 0 =
                  _ * (_ * cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z * _)
                rw [map_zero, h0, mul_zero, zero_mul, mul_zero]
              · have h0 : cauchyPairEntry (Fin.snoc t s₀) x z = 0 := by
                  simp [cauchyPairEntry, hx_last, hz_last]
                change (0 : Polynomial K).eval s₀ = _ * (_ * cauchyPairEntry (Fin.snoc t s₀) x z * _)
                rw [Polynomial.eval_zero, h0, mul_zero, zero_mul, mul_zero]
            · -- `x.1 = Fin.last m`, `z.1 = Fin.castSucc u₀`
              let u₀ : Fin m := ⟨z.1.1, by
                have := z.1.2
                have hne : z.1.1 ≠ m := fun h => hz_last (Fin.ext h)
                omega⟩
              have hz_eq : z.1 = Fin.castSucc u₀ := Fin.ext rfl
              have hcap_u0 : capOf (x :: tail) u₀ = capOf rem u₀ + (x.2 + z.2 + 1) := by
                unfold capOf
                have h1 := hen_split (Fin.castSucc u₀)
                have h2 := hen_split (Fin.last m)
                have hne_u0 : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                simp only [hx_last, hz_eq, ↓reduceIte, hne_u0, hne_u0.symm] at h1 h2
                omega
              let c_xz : K := (-1 : K) ^ k.1 * ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K))
              let fac_poly : Polynomial K :=
                ∏ u ∈ Finset.univ.erase u₀,
                  (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree =
                  ∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_diff :
                      (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u : Fin m, capOf rem u ≤ ∑ u : Fin m, capOf (x :: tail) u := by
                    have hsplit1 := Finset.add_sum_erase Finset.univ (capOf rem) (Finset.mem_univ u₀)
                    have hsplit2 := Finset.add_sum_erase Finset.univ (capOf (x :: tail)) (Finset.mem_univ u₀)
                    have hsum_er : (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u ∈ Finset.univ.erase u₀, capOf rem u =
                        ∑ u ∈ Finset.univ.erase u₀, capOf (x :: tail) u := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                    omega
                  omega
              · -- RatFunc identity
                have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_lu : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                  have hXne : (RatFunc.X : RatFunc K) ≠ RatFunc.C (t u₀) := by
                    intro heq
                    have h1 := (IsFractionRing.injective (Polynomial K) (RatFunc K)) heq
                    have := congrArg Polynomial.natDegree h1
                    simp at this
                  simp only [hx_last, hz_eq, hne_lu, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hXne]
                  have hsub : (RatFunc.X - RatFunc.C (t u₀) : RatFunc K) =
                      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)) := by
                    rw [map_sub]; rfl
                  rw [hsub]
                  simp [map_mul, map_pow, map_neg, map_one, map_natCast]
                have hXsub_ne : (algebraMap (Polynomial K) (RatFunc K)
                    (Polynomial.X - Polynomial.C (t u₀))) ≠ 0 := by
                  intro h0
                  have := (IsFractionRing.injective (Polynomial K) (RatFunc K)) (h0.trans (map_zero _).symm)
                  exact (Polynomial.monic_X_sub_C (t u₀)).ne_zero this
                have hprod_split :
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) =
                    algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase (Finset.univ)
                        (fun u => algebraMap (Polynomial K) (RatFunc K)
                          ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) (Finset.mem_univ u₀),
                      hcap_u0, pow_add, map_mul]
                  have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                      (∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) =
                      ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u)) := by
                    dsimp only [fac_poly]
                    rw [map_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ capOf rem u₀) *
                          algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) fac_poly *
                            ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) := by rw [hfac_map]
                    _ = _ := by ring
                have hcancel : algebraMap (Polynomial K) (RatFunc K)
                    ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) = 1 := by
                  rw [map_pow, ← mul_pow, mul_inv_cancel₀ hXsub_ne, one_pow]
                dsimp only [P_k, z, rem] at hM_rat hprod_split hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat, hprod_split]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one, map_natCast]
                rw [hc_map]
                calc _ = (algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^ (x.2 + z.2 + 1)) *
                        ((-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                          algebraMap (Polynomial K) (RatFunc K) fac_poly *
                          ((∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) *
                            pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) rem)) := by
                      rw [hcancel, one_mul]
                  _ = _ := by ring
              · -- Pointwise evaluation at `s₀`
                intro s₀ hs₀
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_lu : Fin.last m ≠ Fin.castSucc u₀ := (Fin.castSucc_lt_last u₀).ne'
                  have hsne : s₀ ≠ t u₀ := (hs₀ u₀).symm
                  simp only [hx_last, hz_eq, hne_lu, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hsne]
                have hsne_sub : s₀ - t u₀ ≠ 0 := sub_ne_zero.mpr (hs₀ u₀).symm
                have hprod_ev : (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) =
                    fac_poly.eval s₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                    (∏ u : Fin m, (s₀ - t u) ^ (capOf rem u)) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ (fun u => (s₀ - t u) ^ capOf rem u) (Finset.mem_univ u₀),
                      hcap_u0, pow_add]
                  have hfac_ev : fac_poly.eval s₀ *
                      (∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) =
                      ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf (x :: tail) u := by
                    dsimp only [fac_poly]
                    rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                    rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = (s₀ - t u₀) ^ capOf rem u₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                          (fac_poly.eval s₀ * ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) := by
                        rw [hfac_ev]
                    _ = _ := by ring
                have hcancel_ev : (s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) = 1 := by
                  rw [← mul_pow, mul_inv_cancel₀ hsne_sub, one_pow]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hprod_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, hprod_ev]
                calc _ = ((s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1)) *
                        (((-1 : K) ^ k.1 * ((-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K))) *
                          fac_poly.eval s₀ *
                          ((∏ u : Fin m, (s₀ - t u) ^ capOf rem u) *
                            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) rem)) := by
                      rw [hcancel_ev, one_mul]
                  _ = _ := by ring
          · -- `x.1 = Fin.castSucc u₀`
            let u₀ : Fin m := ⟨x.1.1, by
              have := x.1.2
              have hne : x.1.1 ≠ m := fun h => hx_last (Fin.ext h)
              omega⟩
            have hx_eq : x.1 = Fin.castSucc u₀ := Fin.ext rfl
            by_cases hz_last : z.1 = Fin.last m
            · -- `x.1 = Fin.castSucc u₀`, `z.1 = Fin.last m`
              have hcap_u0 : capOf (x :: tail) u₀ = capOf rem u₀ + (x.2 + z.2 + 1) := by
                unfold capOf
                have h1 := hen_split (Fin.castSucc u₀)
                have h2 := hen_split (Fin.last m)
                have hne_u0 : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                simp only [hx_eq, hz_last, ↓reduceIte, hne_u0, hne_u0.symm] at h1 h2
                omega
              let c_xz : K := (-1 : K) ^ k.1 * ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K))
              let fac_poly : Polynomial K :=
                ∏ u ∈ Finset.univ.erase u₀,
                  (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree =
                  ∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_diff :
                      (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u : Fin m, capOf rem u ≤ ∑ u : Fin m, capOf (x :: tail) u := by
                    have hsplit1 := Finset.add_sum_erase Finset.univ (capOf rem) (Finset.mem_univ u₀)
                    have hsplit2 := Finset.add_sum_erase Finset.univ (capOf (x :: tail)) (Finset.mem_univ u₀)
                    have hsum_er : (∑ u ∈ Finset.univ.erase u₀, (capOf (x :: tail) u - capOf rem u)) +
                        ∑ u ∈ Finset.univ.erase u₀, capOf rem u =
                        ∑ u ∈ Finset.univ.erase u₀, capOf (x :: tail) u := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                    omega
                  omega
              · have hsign_neg : (-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1) = (-1 : K) ^ (z.2 + 1) := by
                  rw [← pow_add]
                  have heq : x.2 + (x.2 + z.2 + 1) = (z.2 + 1) + 2 * x.2 := by ring
                  rw [heq, pow_add, pow_mul]; norm_num
                have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_ul : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                  have hXne : RatFunc.C (t u₀) ≠ (RatFunc.X : RatFunc K) := by
                    intro heq
                    have h1 := (IsFractionRing.injective (Polynomial K) (RatFunc K)) heq
                    have := congrArg Polynomial.natDegree h1
                    simp at this
                  simp only [hx_eq, hz_last, hne_ul, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hXne]
                  have hsub : (RatFunc.C (t u₀) - RatFunc.X : RatFunc K)⁻¹ ^ (x.2 + z.2 + 1) =
                      (-1 : RatFunc K) ^ (x.2 + z.2 + 1) *
                      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                        (x.2 + z.2 + 1) := by
                    rw [← neg_sub RatFunc.X (RatFunc.C (t u₀)), inv_neg, neg_eq_neg_one_mul, mul_pow]
                    have hsub2 : (RatFunc.X - RatFunc.C (t u₀) : RatFunc K) =
                        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)) := by
                      rw [map_sub]; rfl
                    rw [hsub2]
                  rw [hsub]
                  have hsign_r : (-1 : RatFunc K) ^ x.2 * (-1 : RatFunc K) ^ (x.2 + z.2 + 1) =
                      (-1 : RatFunc K) ^ (z.2 + 1) := by
                    have := congrArg (RatFunc.C : K →+* RatFunc K) hsign_neg
                    simpa [map_mul, map_pow, map_neg, map_one] using this
                  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
                  calc _ = ((-1 : RatFunc K) ^ x.2 * (-1 : RatFunc K) ^ (x.2 + z.2 + 1)) *
                          (Nat.choose (x.2 + z.2) x.2 : RatFunc K) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                            (x.2 + z.2 + 1) := by ring
                    _ = _ := by rw [hsign_r]
                have hXsub_ne : (algebraMap (Polynomial K) (RatFunc K)
                    (Polynomial.X - Polynomial.C (t u₀))) ≠ 0 := by
                  intro h0
                  have := (IsFractionRing.injective (Polynomial K) (RatFunc K)) (h0.trans (map_zero _).symm)
                  exact (Polynomial.monic_X_sub_C (t u₀)).ne_zero this
                have hprod_split :
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u))) =
                    algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ
                        (fun u => algebraMap (Polynomial K) (RatFunc K)
                          ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) (Finset.mem_univ u₀),
                      hcap_u0, pow_add, map_mul]
                  have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                      (∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf rem u))) =
                      ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                        ((Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u)) := by
                    dsimp only [fac_poly]
                    rw [map_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ capOf rem u₀) *
                          algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) fac_poly *
                            ∏ u ∈ Finset.univ.erase u₀, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) := by rw [hfac_map]
                    _ = _ := by ring
                have hcancel : algebraMap (Polynomial K) (RatFunc K)
                    ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                    (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^
                      (x.2 + z.2 + 1) = 1 := by
                  rw [map_pow, ← mul_pow, mul_inv_cancel₀ hXsub_ne, one_pow]
                dsimp only [P_k, z, rem] at hM_rat hprod_split hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat, hprod_split]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one, map_natCast]
                rw [hc_map]
                calc _ = (algebraMap (Polynomial K) (RatFunc K) ((Polynomial.X - Polynomial.C (t u₀)) ^ (x.2 + z.2 + 1)) *
                          (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (t u₀)))⁻¹ ^ (x.2 + z.2 + 1)) *
                        ((-1 : RatFunc K) ^ k.1 * RatFunc.C ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                          algebraMap (Polynomial K) (RatFunc K) fac_poly *
                          ((∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                              ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) *
                            pfaffianList (cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X)) rem)) := by
                      rw [hcancel, one_mul]
                  _ = _ := by ring
              · intro s₀ hs₀
                have hsign_neg : (-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1) = (-1 : K) ^ (z.2 + 1) := by
                  rw [← pow_add]
                  have heq : x.2 + (x.2 + z.2 + 1) = (z.2 + 1) + 2 * x.2 := by ring
                  rw [heq, pow_add, pow_mul]; norm_num
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K)) *
                    (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by
                  unfold cauchyPairEntry cauchyKernel
                  have hne_ul : Fin.castSucc u₀ ≠ Fin.last m := (Fin.castSucc_lt_last u₀).ne
                  have hsne : t u₀ ≠ s₀ := hs₀ u₀
                  simp only [hx_eq, hz_last, hne_ul, ↓reduceIte, Fin.snoc_last, Fin.snoc_castSucc, hsne]
                  rw [← neg_sub s₀ (t u₀), inv_neg, neg_eq_neg_one_mul (s₀ - t u₀)⁻¹, mul_pow]
                  calc (-1 : K) ^ x.2 * (Nat.choose (x.2 + z.2) x.2 : K) *
                        ((-1 : K) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1))
                      = ((-1 : K) ^ x.2 * (-1 : K) ^ (x.2 + z.2 + 1)) * (Nat.choose (x.2 + z.2) x.2 : K) *
                        (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by ring
                    _ = (-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K) *
                        (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) := by rw [hsign_neg]
                have hsne_sub : s₀ - t u₀ ≠ 0 := sub_ne_zero.mpr (hs₀ u₀).symm
                have hprod_ev : (∏ u : Fin m, (s₀ - t u) ^ (capOf (x :: tail) u)) =
                    fac_poly.eval s₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                    (∏ u : Fin m, (s₀ - t u) ^ (capOf rem u)) := by
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀),
                      ← Finset.mul_prod_erase Finset.univ (fun u => (s₀ - t u) ^ capOf rem u) (Finset.mem_univ u₀),
                      hcap_u0, pow_add]
                  have hfac_ev : fac_poly.eval s₀ *
                      (∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) =
                      ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf (x :: tail) u := by
                    dsimp only [fac_poly]
                    rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                    refine Finset.prod_congr rfl fun u _ => ?_
                    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                    rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                  calc _ = (s₀ - t u₀) ^ capOf rem u₀ * (s₀ - t u₀) ^ (x.2 + z.2 + 1) *
                          (fac_poly.eval s₀ * ∏ u ∈ Finset.univ.erase u₀, (s₀ - t u) ^ capOf rem u) := by
                        rw [hfac_ev]
                    _ = _ := by ring
                have hcancel_ev : (s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1) = 1 := by
                  rw [← mul_pow, mul_inv_cancel₀ hsne_sub, one_pow]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hprod_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, hprod_ev]
                calc _ = ((s₀ - t u₀) ^ (x.2 + z.2 + 1) * (s₀ - t u₀)⁻¹ ^ (x.2 + z.2 + 1)) *
                        (((-1 : K) ^ k.1 * ((-1 : K) ^ (z.2 + 1) * (Nat.choose (x.2 + z.2) x.2 : K))) *
                          fac_poly.eval s₀ *
                          ((∏ u : Fin m, (s₀ - t u) ^ capOf rem u) *
                            pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) rem)) := by
                      rw [hcancel_ev, one_mul]
                  _ = _ := by ring
            · -- Both `x.1 = Fin.castSucc u₀` and `z.1 = Fin.castSucc v₀`: constant entry!
              let v₀ : Fin m := ⟨z.1.1, by
                have := z.1.2
                have hne : z.1.1 ≠ m := fun h => hz_last (Fin.ext h)
                omega⟩
              have hz_eq : z.1 = Fin.castSucc v₀ := Fin.ext rfl
              let c_xz : K := (-1 : K) ^ k.1 * cauchyPairEntry t (u₀, x.2) (v₀, z.2)
              let fac_poly : Polynomial K :=
                ∏ u : Fin m, (Polynomial.X - Polynomial.C (t u)) ^ (capOf (x :: tail) u - capOf rem u)
              let P_k : Polynomial K := Polynomial.C c_xz * fac_poly * P_rem
              have hfac_mon : fac_poly.Monic := Polynomial.monic_prod_of_monic _ _ fun u _ =>
                (Polynomial.monic_X_sub_C (t u)).pow _
              have hfac_deg : fac_poly.natDegree = ∑ u : Fin m, (capOf (x :: tail) u - capOf rem u) := by
                rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ =>
                  (Polynomial.monic_X_sub_C (t u)).pow _]
                exact Finset.sum_congr rfl fun u _ => by
                  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
              refine ⟨P_k, ?_, ?_, ?_⟩
              · by_cases hPk0 : P_k = 0
                · exact Or.inl hPk0
                · right
                  have hPrem_ne : P_rem ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hPrem_deg : P_rem.natDegree ≤ ∑ u : Fin m, capOf rem u :=
                    hdeg_rem.resolve_left hPrem_ne
                  have hc_ne : c_xz ≠ 0 := fun h0 => hPk0 (by simp [P_k, h0])
                  have hdeg1 : P_k.natDegree = fac_poly.natDegree + P_rem.natDegree := by
                    dsimp only [P_k]
                    rw [mul_assoc, Polynomial.natDegree_C_mul hc_ne,
                        Polynomial.natDegree_mul hfac_mon.ne_zero hPrem_ne]
                  have hsum_eq : (∑ u : Fin m, (capOf (x :: tail) u - capOf rem u)) +
                      ∑ u : Fin m, capOf rem u = ∑ u : Fin m, capOf (x :: tail) u := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hcap_le u)
                  omega
              · have hM_rat : cauchyPairEntry (Fin.snoc (fun u => RatFunc.C (t u)) RatFunc.X) x z =
                    RatFunc.C (cauchyPairEntry t (u₀, x.2) (v₀, z.2)) := by
                  unfold cauchyPairEntry cauchyKernel
                  by_cases huv : u₀ = v₀
                  · rw [hx_eq, hz_eq, huv]; simp
                  · have hne_cs : Fin.castSucc u₀ ≠ Fin.castSucc v₀ := fun h => huv (Fin.castSucc_injective m h)
                    have htne : t u₀ ≠ t v₀ := fun h => huv (ht h)
                    have htne_r : RatFunc.C (t u₀) ≠ RatFunc.C (t v₀) := fun h => htne (RatFunc.C.injective h)
                    simp only [hx_eq, hz_eq, hne_cs, huv, ↓reduceIte, Fin.snoc_castSucc, htne, htne_r]
                    simp [map_mul, map_pow, map_neg, map_one, map_natCast, map_inv₀, map_sub]
                have hfac_map : algebraMap (Polynomial K) (RatFunc K) fac_poly *
                    (∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ capOf rem u)) =
                    ∏ u : Fin m, algebraMap (Polynomial K) (RatFunc K)
                      ((Polynomial.X - Polynomial.C (t u)) ^ capOf (x :: tail) u) := by
                  dsimp only [fac_poly]
                  rw [map_prod, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun u _ => ?_
                  rw [← map_mul, ← pow_add, Nat.sub_add_cancel (hcap_le u)]
                dsimp only [P_k, z, rem] at hM_rat hfac_map hrat_rem ⊢
                rw [map_mul, map_mul, hrat_rem, hM_rat]
                have hc_map : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C c_xz) =
                    (-1 : RatFunc K) ^ k.1 * RatFunc.C (cauchyPairEntry t (u₀, x.2) (v₀, z.2)) := by
                  change RatFunc.C c_xz = _
                  simp [c_xz, map_mul, map_pow, map_neg, map_one]
                rw [hc_map, ← hfac_map]; ring
              · intro s₀ hs₀
                have hM_ev : cauchyPairEntry (Fin.snoc t s₀) x z =
                    cauchyPairEntry t (u₀, x.2) (v₀, z.2) := by
                  unfold cauchyPairEntry cauchyKernel
                  by_cases huv : u₀ = v₀
                  · rw [hx_eq, hz_eq, huv]; simp
                  · have hne_cs : Fin.castSucc u₀ ≠ Fin.castSucc v₀ := fun h => huv (Fin.castSucc_injective m h)
                    simp [hx_eq, hz_eq, hne_cs, huv]
                have hfac_ev : fac_poly.eval s₀ * (∏ u : Fin m, (s₀ - t u) ^ capOf rem u) =
                    ∏ u : Fin m, (s₀ - t u) ^ capOf (x :: tail) u := by
                  dsimp only [fac_poly]
                  rw [Polynomial.eval_prod, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun u _ => ?_
                  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
                  rw [← pow_add, Nat.sub_add_cancel (hcap_le u)]
                dsimp only [P_k, c_xz, z, rem] at hM_ev hfac_ev hev_rem ⊢
                rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, hev_rem s₀ hs₀,
                    hM_ev, ← hfac_ev]
                ring
        choose P_k hPk_deg hPk_rat hPk_ev using hrec
        refine ⟨∑ k : Fin tail.length, P_k k, ?_, ?_, ?_⟩
        · by_cases hsum0 : (∑ k : Fin tail.length, P_k k) = 0
          · exact Or.inl hsum0
          · right
            have hle : ∀ k : Fin tail.length, (P_k k).natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u := fun k => by
              rcases hPk_deg k with h0 | hle
              · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
              · exact hle
            have hlt : (∑ k : Fin tail.length, P_k k).natDegree < (∑ u : Fin m, capOf (x :: tail) u) + 1 :=
              natDegree_sum_lt_of_forall_lt _ _ _ (Nat.succ_pos _) fun k _ => Nat.lt_succ_of_le (hle k)
            change (∑ k : Fin tail.length, P_k k).natDegree ≤ ∑ u : Fin m, capOf (x :: tail) u
            omega
        · rw [map_sum]
          conv_rhs => unfold pfaffianList
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => hPk_rat k
        · intro s₀ hs₀
          rw [Polynomial.eval_finsetSum]
          conv_rhs => unfold pfaffianList
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => hPk_ev k s₀ hs₀

private lemma energyAt_cauchyVerts_snoc {m : ℕ} {e : Fin m → ℕ} {g : ℕ}
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x)
    (∀ u : Fin m, energyAt allVerts (Fin.castSucc u) = e u) ∧
    energyAt allVerts (Fin.last m) = g := by
  intro m_snoc allVerts
  have hgen : ∀ x : Fin (m + 1),
      energyAt allVerts x = m_snoc x := by
    intro x
    unfold energyAt allVerts cauchyVerts
    have hflat : ∀ (l : List (Fin (m + 1))) (F : Fin (m + 1) → List (Fin (m + 1) × ℕ)),
        ((l.flatMap F).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1) =
        l.flatMap (fun j => ((F j).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1)) := by
      intro l F
      induction l with
      | nil => rfl
      | cons a rest ih => simp [List.filter_append, List.map_append, ih]
    rw [hflat]
    have hsum_flat : ∀ (l : List (Fin (m + 1))) (G : Fin (m + 1) → List ℕ),
        (l.flatMap G).sum = (l.map (fun j => (G j).sum)).sum := by
      intro l G
      induction l with
      | nil => rfl
      | cons a rest ih => simp [List.sum_append, ih]
    rw [hsum_flat, list_sum_eq_fin_sum]
    let gTerm : Fin (m + 1) → ℕ := fun j =>
      ((((Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
        ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) j).1.sort (· ≤ ·)).map
        (fun a => (j, a))).filter (fun p => decide (p.1 = x)) |>.map (fun p => 2 * p.2 + 1)).sum
    have hlen : ((List.finRange (m + 1)).map gTerm).length = m + 1 := by simp
    change (∑ i : Fin ((List.finRange (m + 1)).map gTerm).length, ((List.finRange (m + 1)).map gTerm).get i) = _
    rw [Fintype.sum_equiv (finCongr hlen) _ gTerm (fun i => by simp [List.get_eq_getElem]; rfl)]
    rw [Finset.sum_eq_single x]
    · dsimp only [gTerm]
      have hfilt : ∀ (l : List ℕ),
          ((l.map (fun a => (x, a))).filter (fun p => decide (p.1 = x))).map (fun p => 2 * p.2 + 1) =
          l.map (fun a => 2 * a + 1) := by
        intro l; induction l with | nil => rfl | cons a r ih => simp [ih]
      rw [hfilt, ← finset_sum_eq_sort_sum]
      exact (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
        ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x).2
    · intro j _ hne
      dsimp only [gTerm]
      have hfilt0 : ∀ (l : List ℕ),
          (l.map (fun a => (j, a))).filter (fun p => decide (p.1 = x)) = [] := by
        intro l; induction l with | nil => rfl | cons a r ih => simp [hne, ih]
      rw [hfilt0]; rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact ⟨fun u => by simpa [m_snoc] using hgen (Fin.castSucc u), by simpa [m_snoc] using hgen (Fin.last m)⟩

private lemma finRange_split_le_gt (m : ℕ) (u : Fin m) :
    (List.finRange m =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) ++
      (List.finRange m).filter (fun v => decide (u.1 < v.1))) ∧
    (List.finRange (m + 1) =
      ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ) ∧
    ((List.finRange m).filter (fun v => decide (u.1 < v.1)) =
      (Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·)) := by
  have hsplit_k : ∀ (k n : ℕ), List.finRange n =
      (List.finRange n).filter (fun v => decide (v.1 < k)) ++
      (List.finRange n).filter (fun v => decide (k ≤ v.1)) := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ_last, List.filter_append, List.filter_append]
      by_cases hnk : n < k
      · have h1 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (v.1 < k)) =
            (List.finRange n).map Fin.castSucc :=
          List.filter_eq_self.mpr fun v hv => by
            obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
            simp; omega
        have h2 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (k ≤ v.1)) = [] :=
          List.filter_eq_nil_iff.mpr fun v hv => by
            obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
            simp; omega
        simp [h1, h2, hnk, show ¬ k ≤ n by omega]
      · have hkn : k ≤ n := by omega
        have h1 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (v.1 < k)) =
            ((List.finRange n).filter (fun v => decide (v.1 < k))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        have h2 : ((List.finRange n).map Fin.castSucc).filter (fun v : Fin (n + 1) => decide (k ≤ v.1)) =
            ((List.finRange n).filter (fun v => decide (k ≤ v.1))).map Fin.castSucc := by
          rw [List.filter_map]; rfl
        simp only [h1, h2, List.filter_cons, Fin.val_last, decide_eq_true_eq, hkn, ↓reduceIte,
          show ¬ n < k by omega, decide_false, Bool.false_eq_true, List.filter_nil, List.append_nil]
        rw [← List.append_assoc, ← List.map_append, ← ih]
  have hs := hsplit_k (u.1 + 1) m
  have hA_eq : (List.finRange m).filter (fun v => decide (v.1 < u.1 + 1)) =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) := by
    congr 1; funext v; simp
  have hB_eq : (List.finRange m).filter (fun v => decide (u.1 + 1 ≤ v.1)) =
      (List.finRange m).filter (fun v => decide (u.1 < v.1)) := rfl
  have h1 : List.finRange m =
      (List.finRange m).filter (fun v => decide (v.1 ≤ u.1)) ++
      (List.finRange m).filter (fun v => decide (u.1 < v.1)) := by
    rwa [hA_eq, hB_eq] at hs
  have h2 : List.finRange (m + 1) =
      ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ := by
    -- Both lists are strictly increasing (`Pairwise (· < ·)`) and have the same elements!
    let L := ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).map Fin.castSucc ++
      [⟨u.1 + 1, by omega⟩] ++
      ((List.finRange m).filter (fun v => decide (u.1 < v.1))).map Fin.succ
    have hpw_fr : (List.finRange (m + 1)).Pairwise (· < ·) :=
      List.pairwise_iff_get.mpr fun a b hab => by simpa using hab
    have hpw_m : (List.finRange m).Pairwise (· < ·) :=
      List.pairwise_iff_get.mpr fun a b hab => by simpa using hab
    have hpw_L : L.Pairwise (· < ·) := by
      dsimp only [L]
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨(hpw_m.filter _).map Fin.castSucc (fun _ _ h => h), List.pairwise_singleton _ _,
          fun x hx y hy => ?_⟩,
        (hpw_m.filter _).map Fin.succ (fun _ _ h => Nat.succ_lt_succ h), fun x hx y hy => ?_⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy; subst hy
        simp only [List.mem_filter, decide_eq_true_eq] at hv
        exact Fin.lt_def.mpr (by simp; omega)
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        simp only [List.mem_filter, decide_eq_true_eq] at hv
        rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx1
          simp only [List.mem_filter, decide_eq_true_eq] at hw
          exact Fin.lt_def.mpr (by simp; omega)
        · simp only [List.mem_singleton] at hx2; subst hx2
          exact Fin.lt_def.mpr (by simp; omega)
    have hnd_L : L.Nodup := hpw_L.imp fun h => ne_of_lt h
    have hperm : (List.finRange (m + 1)).Perm L := by
      rw [List.perm_ext_iff_of_nodup (List.nodup_finRange (m + 1)) hnd_L]
      intro x
      simp only [List.mem_finRange, true_iff, L, List.mem_append, List.mem_map, List.mem_filter,
        decide_eq_true_eq, List.mem_singleton]
      by_cases hlt : x.1 ≤ u.1
      · left; left; exact ⟨⟨x.1, by omega⟩, ⟨trivial, hlt⟩, Fin.ext rfl⟩
      · by_cases heq : x.1 = u.1 + 1
        · left; right; exact Fin.ext heq
        · right; have hx2 := x.2
          refine ⟨⟨x.1 - 1, by omega⟩, ⟨trivial, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (hpw_fr.imp fun h => le_of_lt h) (hpw_L.imp fun h => le_of_lt h)
  have h3 : (List.finRange m).filter (fun v => decide (u.1 < v.1)) =
      (Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·) := by
    have hperm : ((List.finRange m).filter (fun v => decide (u.1 < v.1))).Perm
        ((Finset.univ.filter (fun v : Fin m => u.1 < v.1)).sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (Finset.sort_nodup _ _)]
      intro v; simp
    have hpw1 : ((List.finRange m).filter (fun v => decide (u.1 < v.1))).Pairwise (· ≤ ·) :=
      (List.pairwise_iff_get.mpr fun a b hab => le_of_lt (by simpa using hab)).filter _
    have hpw2 := Finset.pairwise_sort (Finset.univ.filter (fun v : Fin m => u.1 < v.1)) (· ≤ ·)
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
  exact ⟨h1, h2, h3⟩

private lemma single_species_block_swap {K : Type} [Field K] {m : ℕ}
    (t : Fin m → K) (e : Fin m → ℕ) (g : ℕ)
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) (u : Fin m) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x)
    let blk : Fin (m + 1) → Fin m := fun i =>
      if h1 : i.1 ≤ u.1 then ⟨i.1, by omega⟩
      else if _h2 : i.1 = u.1 + 1 then u
      else ⟨i.1 - 1, by omega⟩
    let i1 : Fin (m + 1) := ⟨u.1 + 1, by omega⟩
    let α : Fin (m + 1) → K := fun i => if i = i1 then 1 else 0
    let h_blk : Fin (m + 1) → ℕ := fun i => if i = i1 then g else e (blk i)
    let I_blk : ∀ i : Fin (m + 1), StrictPart (h_blk i) := fun i =>
      if h : i = i1 then ⟨w.1, by simp [h_blk, h, w.2]⟩
      else ⟨(I (blk i)).1, by simp [h_blk, h, (I (blk i)).2]⟩
    pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts =
      RatFunc.C ((-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card)) *
      pfaffianList (cauchyPairEntry (fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i)))
        (cauchyVerts I_blk) := by
  intro m_snoc allVerts blk i1 α h_blk I_blk
  let pts_blk : Fin (m + 1) → RatFunc K := fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i)
  let pts_orig : Fin (m + 1) → RatFunc K := Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u))
  let permIdx : Fin (m + 1) → Fin (m + 1) := fun i =>
    if h : i.1 ≤ u.1 then ⟨i.1, i.2⟩
    else if h2 : i = i1 then Fin.last m
    else ⟨i.1 - 1, by omega⟩
  have hpts_eq : ∀ i : Fin (m + 1), pts_orig (permIdx i) = pts_blk i := fun i => by
    dsimp only [pts_orig, pts_blk, permIdx, blk, α]
    by_cases h1 : i.1 ≤ u.1
    · have hne1 : i ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      rw [dif_pos h1, dif_pos h1, if_neg hne1]
      have hcs : (⟨i.1, i.2⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1, by omega⟩ := rfl
      rw [hcs, Fin.snoc_castSucc]; simp
    · by_cases h2 : i = i1
      · subst h2
        rw [dif_neg h1, dif_pos rfl, dif_neg h1, dif_pos rfl, if_pos rfl, Fin.snoc_last]
        simp [add_comm]
      · have h2v : i.1 ≠ u.1 + 1 := fun h => h2 (Fin.ext h)
        rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2v, if_neg h2]
        have hcs : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨i.1 - 1, by omega⟩ := rfl
        rw [hcs, Fin.snoc_castSucc]; simp
  have hpinj : Function.Injective permIdx := by
    intro a b hab
    have habv : (permIdx a).1 = (permIdx b).1 := congrArg Fin.val hab
    dsimp only [permIdx] at habv
    by_cases ha1 : a.1 ≤ u.1 <;> by_cases hb1 : b.1 ≤ u.1
    · rw [dif_pos ha1, dif_pos hb1] at habv; exact Fin.ext habv
    · by_cases hb2 : b = i1
      · rw [dif_pos ha1, dif_neg hb1, dif_pos hb2] at habv; simp at habv; omega
      · rw [dif_pos ha1, dif_neg hb1, dif_neg hb2] at habv
        have : b.1 ≠ u.1 + 1 := fun h => hb2 (Fin.ext h)
        dsimp at habv; omega
    · by_cases ha2 : a = i1
      · rw [dif_neg ha1, dif_pos ha2, dif_pos hb1] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_pos hb1] at habv
        have : a.1 ≠ u.1 + 1 := fun h => ha2 (Fin.ext h)
        dsimp at habv; omega
    · by_cases ha2 : a = i1 <;> by_cases hb2 : b = i1
      · exact ha2.trans hb2.symm
      · rw [dif_neg ha1, dif_pos ha2, dif_neg hb1, dif_neg hb2] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_pos hb2] at habv; simp at habv; omega
      · rw [dif_neg ha1, dif_neg ha2, dif_neg hb1, dif_neg hb2] at habv
        have h1 : a.1 ≠ u.1 + 1 := fun h => ha2 (Fin.ext h)
        have h2 : b.1 ≠ u.1 + 1 := fun h => hb2 (Fin.ext h)
        dsimp at habv; exact Fin.ext (by omega)
  let A_list : List (Fin (m + 1) × ℕ) :=
    ((List.finRange m).filter (fun v => decide (v.1 ≤ u.1))).flatMap fun v =>
      ((I v).1.sort (· ≤ ·)).map fun a => (Fin.castSucc v, a)
  let B_list : List (Fin (m + 1) × ℕ) :=
    ((List.finRange m).filter (fun v => decide (u.1 < v.1))).flatMap fun v =>
      ((I v).1.sort (· ≤ ·)).map fun a => (Fin.castSucc v, a)
  let C_list : List (Fin (m + 1) × ℕ) :=
    (w.1.sort (· ≤ ·)).map fun a => (Fin.last m, a)
  obtain ⟨hfr_m, hfr_m1, hsort_gt⟩ := finRange_split_le_gt m u
  have hall_eq : allVerts = A_list ++ B_list ++ C_list := by
    unfold allVerts cauchyVerts
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton]
    simp only [Fin.lastCases_last, List.flatMap_map, Fin.lastCases_castSucc]
    congr 1
    rw [hfr_m, List.flatMap_append]
  have hblk_eq : (cauchyVerts I_blk).map (fun p => (permIdx p.1, p.2)) = A_list ++ C_list ++ B_list := by
    unfold cauchyVerts
    rw [List.map_flatMap, hfr_m1, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    congr 1
    · congr 1
      · rw [List.flatMap_map]
        refine List.flatMap_congr fun v hv => ?_
        have hvu : v.1 ≤ u.1 := by simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
        have hne1 : Fin.castSucc v ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
        have hblk_v : blk (Fin.castSucc v) = v := by
          apply Fin.ext; dsimp only [blk]; simp only [Fin.val_castSucc]; rw [dif_pos hvu]
        have hperm_v : permIdx (Fin.castSucc v) = Fin.castSucc v := by
          apply Fin.ext; dsimp only [permIdx]; simp only [Fin.val_castSucc]; rw [dif_pos hvu]
        have hS_eq : (I_blk (Fin.castSucc v)).1 = (I v).1 := by
          dsimp only [I_blk]; rw [dif_neg hne1]; exact congrArg (fun v' => (I v').1) hblk_v
        simp only [List.map_map, hS_eq]
        refine List.map_congr_left fun a _ => ?_
        simp [hperm_v]
      · have hS_eq : (I_blk i1).1 = w.1 := by dsimp only [I_blk]; rw [dif_pos rfl]
        have hperm1 : permIdx i1 = Fin.last m := by
          dsimp only [permIdx, i1]; rw [dif_neg (by omega), dif_pos rfl]
        dsimp only [C_list]
        rw [List.map_map]
        have hI1 : ((I_blk ⟨u.1 + 1, by omega⟩).1.sort (· ≤ ·)) = (w.1.sort (· ≤ ·)) := by
          exact congrArg (fun S : Finset ℕ => S.sort (· ≤ ·)) hS_eq
        rw [hI1]
        refine List.map_congr_left fun a _ => ?_
        change (permIdx i1, a) = (Fin.last m, a)
        rw [hperm1]
    · rw [List.flatMap_map]
      refine List.flatMap_congr fun v hv => ?_
      have hvu : u.1 < v.1 := by simp only [List.mem_filter, decide_eq_true_eq] at hv; exact hv.2
      have hne1 : Fin.succ v ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1] at this; omega
      have hblk_v : blk (Fin.succ v) = v := by
        apply Fin.ext; dsimp only [blk]
        rw [dif_neg (by simp; omega), dif_neg (by simp; omega)]; simp
      have hperm_v : permIdx (Fin.succ v) = Fin.castSucc v := by
        apply Fin.ext; dsimp only [permIdx]
        rw [dif_neg (by simp; omega), dif_neg hne1]; simp
      have hS_eq : (I_blk (Fin.succ v)).1 = (I v).1 := by
        dsimp only [I_blk]; rw [dif_neg hne1]; exact congrArg (fun v' => (I v').1) hblk_v
      simp only [List.map_map, hS_eq]
      refine List.map_congr_left fun a _ => ?_
      simp [hperm_v]
  have hpf_pull : pfaffianList (cauchyPairEntry pts_orig) ((cauchyVerts I_blk).map fun p => (permIdx p.1, p.2)) =
      pfaffianList (cauchyPairEntry pts_blk) (cauchyVerts I_blk) := by
    let fmap : Fin (m + 1) × ℕ → Fin (m + 1) × ℕ := fun p => (permIdx p.1, p.2)
    have hgen : ∀ (l : List (Fin (m + 1) × ℕ)),
        pfaffianList (cauchyPairEntry pts_orig) (l.map fmap) =
        pfaffianList (cauchyPairEntry pts_blk) l := by
      intro l
      induction hn : l.length using Nat.strong_induction_on generalizing l with
      | _ n ih =>
        cases l with
        | nil => simp [pfaffianList]
        | cons hd tl =>
          cases tl with
          | nil => simp [pfaffianList]
          | cons hd2 tl2 =>
            simp only [List.map_cons]
            conv_lhs => unfold pfaffianList
            conv_rhs => unfold pfaffianList
            let ef : Fin ((hd2 :: tl2).map fmap).length ≃ Fin (hd2 :: tl2).length :=
              finCongr (List.length_map ..)
            refine Fintype.sum_equiv ef _ _ fun j => ?_
            have hj_lt : j.1 < (hd2 :: tl2).length := Nat.lt_of_lt_of_eq j.2 (List.length_map ..)
            have hlt : ((hd2 :: tl2).eraseIdx j.1).length < n := by
              have h1 := List.length_eraseIdx_of_lt hj_lt
              simp only [List.length_cons] at hn h1; omega
            have hmap2 : fmap hd2 :: tl2.map fmap = (hd2 :: tl2).map fmap := rfl
            simp only [hmap2, ef, finCongr_apply, Fin.val_cast, List.get_eq_getElem,
              List.getElem_map, List.eraseIdx_map]
            rw [ih _ hlt ((hd2 :: tl2).eraseIdx j.1) rfl]
            congr 2
            let y := (hd2 :: tl2)[j.1]'hj_lt
            change cauchyPairEntry pts_orig (permIdx hd.1, hd.2) (permIdx y.1, y.2) =
              cauchyPairEntry pts_blk hd y
            unfold cauchyPairEntry cauchyKernel
            by_cases hEq : hd.1 = y.1
            · simp [hEq]
            · have hEq' : permIdx hd.1 ≠ permIdx y.1 := fun h => hEq (hpinj h)
              simp [hEq, hEq', hpts_eq]
    exact hgen (cauchyVerts I_blk)
  have hB_len : B_list.length = ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card := by
    dsimp only [B_list]
    rw [List.length_flatMap, finset_sum_eq_sort_sum, ← hsort_gt]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp
  have hC_len : C_list.length = w.1.card := by simp [C_list]
  rw [hall_eq, pfaffianList_swap_mid _ (cauchyPairEntry_skew pts_orig), ← hblk_eq, hpf_pull,
      hB_len, hC_len, mul_comm (∑ v ∈ _, _)]
  congr 1
  simp [map_pow, map_neg, map_one]

private lemma single_species_laurent_at {K : Type} [Field K] {m : ℕ}
    (t : Fin m → K) (ht : Function.Injective t)
    (e : Fin m → ℕ) (g : ℕ)
    (I : ∀ u : Fin m, StrictPart (e u)) (w : StrictPart g) :
    let m_snoc : Fin (m + 1) → ℕ := Fin.lastCases (motive := fun _ => ℕ) g e
    let allVerts : List (Fin (m + 1) × ℕ) :=
      cauchyVerts (m := m_snoc)
        (fun x => Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
          ⟨w.1, by simp [m_snoc, w.2]⟩ (fun u => ⟨(I u).1, by simp [m_snoc, (I u).2]⟩) x)
    ∃ P_sp : Polynomial K,
      (P_sp = 0 ∨ P_sp.natDegree ≤ ∑ u : Fin m, (e u + g) / 2) ∧
      (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
        P_sp.eval s₀ =
          (∏ u : Fin m, (s₀ - t u) ^ ((e u + g) / 2)) *
          pfaffianList (cauchyPairEntry (Fin.snoc t s₀)) allVerts) ∧
      (∀ (u : Fin m) (invD : PowerSeries K),
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2) : Polynomial K) :
          PowerSeries K) * invD = 1 →
        ∀ k : ℕ,
          PowerSeries.coeff k
            (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
          (-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card) *
          ∑ F : StrictPart (2 * k + (e u + g) % 2),
            (Classical.choose cauchy_cluster_fusion (2 * k + (e u + g) % 2) g (e u) (I u) w F : K) *
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun v => if v = u then 2 * k + (e u + g) % 2 else e v)
                (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
                  else ⟨(I v).1, by simp [hv, (I v).2]⟩))) := by
  intro m_snoc allVerts
  obtain ⟨P_sp, hdeg, hrat, hev⟩ := pfaffClearPoly t ht allVerts.length allVerts rfl
  have hen := energyAt_cauchyVerts_snoc I w
  have hcap_eq : ∀ u : Fin m, capOf allVerts u = (e u + g) / 2 := fun u => by
    unfold capOf; rw [hen.1 u, hen.2]
  simp_rw [hcap_eq] at hdeg hrat hev
  refine ⟨P_sp, hdeg, hev, ?_⟩
  intro u invD hinvD k
  have hcard_par : ∀ {d : ℕ} (S : StrictPart d), S.1.card % 2 = d % 2 := fun S => by
    have hsum := S.2
    have h1 : (∑ i ∈ S.1, (2 * i + 1)) % 2 = S.1.card % 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    omega
  let h_tot : ℕ := (∑ v : Fin m, e v) + g
  by_cases hodd : h_tot % 2 = 1
  · have hlen_all : allVerts.length % 2 = 1 := by
      have hlen_eq : allVerts.length = (∑ v : Fin m, (I v).1.card) + w.1.card := by
        unfold allVerts cauchyVerts
        rw [List.length_flatMap, list_sum_eq_fin_sum]
        let fLen : Fin (m + 1) → ℕ := fun x =>
          (((Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
            ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.sort (· ≤ ·)).map
            (fun a => (x, a))).length
        have hl : ((List.finRange (m + 1)).map fLen).length = m + 1 := by simp
        change (∑ i : Fin ((List.finRange (m + 1)).map fLen).length, ((List.finRange (m + 1)).map fLen).get i) = _
        rw [Fintype.sum_equiv (finCongr hl) _ (fun x : Fin (m + 1) =>
            (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
              ⟨w.1, by simp [m_snoc, w.2]⟩ (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.card)
            (fun i => by
              simp only [fLen, List.get_eq_getElem, List.getElem_map, List.length_map,
                Finset.length_sort]
              have hidx : (List.finRange (m + 1))[i.1]'(by simp only [List.length_finRange]; exact Nat.lt_of_lt_of_eq i.2 hl) =
                  (finCongr hl) i := Fin.ext (by simp [finCongr_apply])
              exact congrArg (fun x : Fin (m + 1) =>
                (Fin.lastCases (motive := fun x => StrictPart (m_snoc x))
                  ⟨w.1, by simp [m_snoc, w.2]⟩
                  (fun v => ⟨(I v).1, by simp [m_snoc, (I v).2]⟩) x).1.card) hidx)]
        rw [Fin.sum_univ_castSucc]; simp
      have hsum_par : (∑ v : Fin m, (I v).1.card) % 2 = (∑ v : Fin m, e v) % 2 := by
        have hmod : ∀ s : Finset (Fin m), (∑ v ∈ s, (I v).1.card) % 2 = (∑ v ∈ s, e v) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have := hcard_par (I a); omega
        exact hmod Finset.univ
      have hw_par := hcard_par w
      omega
    have hPf0 : pfaffianList
        (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X)) allVerts = 0 :=
      local_conc_step1.2.1 _ _ hlen_all
    rw [hPf0, mul_zero] at hrat
    have hP0 : P_sp = 0 :=
      (IsFractionRing.injective (Polynomial K) (RatFunc K)) (by simpa using hrat)
    rw [hP0, Polynomial.zero_comp, Polynomial.coe_zero, zero_mul, map_zero]
    symm
    have hsum_rhs0 : ∀ F : StrictPart (2 * k + (e u + g) % 2),
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun v => if v = u then 2 * k + (e u + g) % 2 else e v)
            (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
              else ⟨(I v).1, by simp [hv, (I v).2]⟩)) = 0 := by
      intro F
      apply local_conc_step1.2.1
      unfold cauchyVerts
      rw [List.length_flatMap, list_sum_eq_fin_sum]
      let fLen2 : Fin m → ℕ := fun v =>
        (((if hv : v = u then (⟨F.1, by simp [hv, F.2]⟩ : StrictPart (if v = u then 2 * k + (e u + g) % 2 else e v))
          else ⟨(I v).1, by simp [hv, (I v).2]⟩).1.sort (· ≤ ·)).map fun a => (v, a)).length
      have hl : ((List.finRange m).map fLen2).length = m := by simp
      change (∑ i : Fin ((List.finRange m).map fLen2).length, ((List.finRange m).map fLen2).get i) % 2 = 1
      rw [Fintype.sum_equiv (finCongr hl) _ (fun v : Fin m =>
          (if v = u then F.1.card else (I v).1.card))
          (fun i => by
            simp only [fLen2, List.get_eq_getElem, List.getElem_map, List.length_map,
              Finset.length_sort]
            have hidx : (List.finRange m)[i.1]'(by simp only [List.length_finRange]; exact Nat.lt_of_lt_of_eq i.2 hl) =
                (finCongr hl) i := Fin.ext (by simp [finCongr_apply])
            rw [hidx]; split_ifs <;> rfl)]
      have hmod_F : F.1.card % 2 = (e u + g) % 2 := by have := hcard_par F; omega
      have hsum_er : (∑ v ∈ Finset.univ.erase u, (I v).1.card) % 2 =
          (∑ v ∈ Finset.univ.erase u, e v) % 2 := by
        have hmod : ∀ s : Finset (Fin m), (∑ v ∈ s, (I v).1.card) % 2 = (∑ v ∈ s, e v) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have := hcard_par (I a); omega
        exact hmod (Finset.univ.erase u)
      have h1 := Finset.add_sum_erase Finset.univ (fun v : Fin m => if v = u then F.1.card else (I v).1.card)
        (Finset.mem_univ u)
      have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u)
      have h3 : ∑ v ∈ Finset.univ.erase u, (if v = u then F.1.card else (I v).1.card) =
          ∑ v ∈ Finset.univ.erase u, (I v).1.card :=
        Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
      rw [if_pos rfl, h3] at h1
      omega
    simp [hsum_rhs0]
  · have heven : h_tot % 2 = 0 := by omega
    let blk : Fin (m + 1) → Fin m := fun i =>
      if h1 : i.1 ≤ u.1 then ⟨i.1, by omega⟩
      else if _h2 : i.1 = u.1 + 1 then u
      else ⟨i.1 - 1, by omega⟩
    have hblk_mono : Monotone blk := by
      intro i j hij; change (blk i).1 ≤ (blk j).1
      dsimp only [blk]; split_ifs <;> simp <;> omega
    let i0 : Fin (m + 1) := ⟨u.1, by omega⟩
    let i1 : Fin (m + 1) := ⟨u.1 + 1, by omega⟩
    let α : Fin (m + 1) → K := fun i => if i = i1 then 1 else 0
    have hα : ∀ a b : Fin (m + 1), blk a = blk b → a ≠ b → α a ≠ α b := by
      intro a b hab hne
      have habv : (blk a).1 = (blk b).1 := congrArg Fin.val hab
      dsimp only [blk] at habv
      by_cases ha1 : a = i1
      · have hb1 : b ≠ i1 := fun h => hne (ha1.trans h.symm); simp [α, ha1, hb1]
      · by_cases hb1 : b = i1
        · simp [α, ha1, hb1]
        · exfalso
          have ha_ne : a.1 ≠ u.1 + 1 := fun h => ha1 (Fin.ext h)
          have hb_ne : b.1 ≠ u.1 + 1 := fun h => hb1 (Fin.ext h)
          split_ifs at habv <;> simp at habv <;> apply hne <;> apply Fin.ext <;> omega
    let h_blk : Fin (m + 1) → ℕ := fun i => if i = i1 then g else e (blk i)
    have hh_sum : ∑ i : Fin (m + 1), h_blk i = h_tot := by
      have h1 := Finset.add_sum_erase Finset.univ h_blk (Finset.mem_univ i1)
      rw [← h1]
      have hi1_val : h_blk i1 = g := by simp [h_blk]
      rw [hi1_val, add_comm]; dsimp only [h_tot]; congr 1
      let eFin : Fin m ≃ ↥(Finset.univ.erase i1) :=
        { toFun := fun v =>
            if h : v.1 ≤ u.1 then
              ⟨⟨v.1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; simp [i1] at this; omega, Finset.mem_univ _⟩⟩
            else
              ⟨⟨v.1 + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by have := congrArg Fin.val heq; simp [i1] at this; omega, Finset.mem_univ _⟩⟩
          invFun := fun x => blk x.1
          left_inv := fun v => by
            apply Fin.ext
            by_cases h : v.1 ≤ u.1
            · dsimp only; rw [dif_pos h]; dsimp only [blk]; rw [dif_pos h]
            · dsimp only; rw [dif_neg h]; dsimp only [blk]
              rw [dif_neg (by omega), dif_neg (by omega)]; simp
          right_inv := fun ⟨x, hx⟩ => by
            have hne : x.1 ≠ u.1 + 1 := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            apply Subtype.ext; apply Fin.ext
            dsimp only [blk]
            by_cases h : x.1 ≤ u.1
            · rw [dif_pos h]; dsimp only; rw [dif_pos h]
            · rw [dif_neg h, dif_neg hne]; dsimp only
              rw [dif_neg (by omega)]; dsimp only; omega }
      rw [← Finset.sum_coe_sort (Finset.univ.erase i1)]
      refine (Fintype.sum_equiv eFin _ _ fun v => ?_).symm
      have hne1 : (eFin v).1 ≠ i1 := Finset.ne_of_mem_erase (eFin v).2
      have hblk_v : blk (eFin v).1 = v := eFin.left_inv v
      simp [h_blk, hne1, hblk_v]
    obtain ⟨ε_perm, I_fus, _, hε_mono, hsing, hpair, hcf_rat⟩ :=
      (Classical.choose_spec cauchy_cluster_fusion).1 K blk α hα h_blk
    have hε1 : ε_perm = 1 := hε_mono hblk_mono
    obtain ⟨hQ0, _, P_cf, hP_cf⟩ := hcf_rat t ht
    let I_blk : ∀ i : Fin (m + 1), StrictPart (h_blk i) := fun i =>
      if h : i = i1 then ⟨w.1, by simp [h_blk, h, w.2]⟩
      else ⟨(I (blk i)).1, by simp [h_blk, h, (I (blk i)).2]⟩
    obtain ⟨hPcf_rat, _, hPcf_ps⟩ := hP_cf I_blk
    have hrat_shift := congrArg (shiftRat (t u)) hrat
    rw [shiftRat_algebraMap, map_mul, map_prod] at hrat_shift
    have hprod_shift :
        (∏ v : Fin m, shiftRat (t u) (algebraMap (Polynomial K) (RatFunc K)
          ((Polynomial.X - Polynomial.C (t v)) ^ ((e v + g) / 2)))) =
        algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.X ^ ((e u + g) / 2) *
            ∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2)) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u), map_mul, map_prod]
      congr 1
      · rw [shiftRat_algebraMap, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp]
        congr 1; simp
      · refine Finset.prod_congr rfl fun v _ => ?_
        rw [shiftRat_algebraMap, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp, map_sub]
        congr 1; ring
    rw [hprod_shift] at hrat_shift
    have hpf_shift :
        shiftRat (t u) (pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X)) allVerts) =
        pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts := by
      rw [local_conc_step1.2.2.1 (shiftRat (t u))]
      have hfun : (fun x y => shiftRat (t u)
          (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) RatFunc.X) x y)) =
          cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u))) := by
        funext x y
        rw [cauchyPairEntry_map_ringHom]
        congr 1; funext j
        cases j using Fin.lastCases with
        | last => simp [shiftRat_X]
        | cast v => simp [shiftRat_C]
      rw [hfun]
    rw [hpf_shift] at hrat_shift
    have hpf_swap := single_species_block_swap t e g I w u
    let σ_u : K := (-1 : K) ^ (w.1.card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), (I v).1.card)
    let Q_cf : Polynomial K :=
      ∏ x ∈ Finset.univ.filter (fun x : Fin (m + 1) × Fin (m + 1) => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
        (Polynomial.C (t (blk x.1) - t (blk x.2)) +
          Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin (m + 1), h_blk i) / 2)
    let D_no_u : Polynomial K :=
      ∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e v + g) / 2)
    have hpi_le : (e u + g) / 2 ≤ h_tot / 2 := by
      have hle : e u ≤ ∑ v : Fin m, e v :=
        Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
      omega
    let shift : ℕ := h_tot / 2 - (e u + g) / 2
    have hshift_add : shift + (e u + g) / 2 = (∑ i : Fin (m + 1), h_blk i) / 2 := by
      rw [hh_sum]; omega
    have hpoly_eq :
        Q_cf * Polynomial.X ^ shift * P_sp.comp (Polynomial.X + Polynomial.C (t u)) =
        D_no_u * (Polynomial.C σ_u * P_cf I_blk) := by
      apply IsFractionRing.injective (Polynomial K) (RatFunc K)
      simp only [map_mul, map_pow]
      have hpf_swap' :
          pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts =
          RatFunc.C σ_u *
            pfaffianList (cauchyPairEntry fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i))
              (cauchyVerts I_blk) := hpf_swap
      have hPcf_rat' :
          algebraMap (Polynomial K) (RatFunc K) (P_cf I_blk) =
          algebraMap (Polynomial K) (RatFunc K) Q_cf *
            (RatFunc.X : RatFunc K) ^ ((∑ i : Fin (m + 1), h_blk i) / 2) *
            pfaffianList (cauchyPairEntry fun i => RatFunc.C (t (blk i)) + RatFunc.X * RatFunc.C (α i))
              (cauchyVerts I_blk) := hPcf_rat
      have hrat_shift' :
          algebraMap (Polynomial K) (RatFunc K) (P_sp.comp (Polynomial.X + Polynomial.C (t u))) =
          (RatFunc.X : RatFunc K) ^ ((e u + g) / 2) * algebraMap (Polynomial K) (RatFunc K) D_no_u *
            pfaffianList (cauchyPairEntry (Fin.snoc (fun v => RatFunc.C (t v)) (RatFunc.X + RatFunc.C (t u)))) allVerts := by
        rw [hrat_shift, map_mul, map_pow]; rfl
      rw [hrat_shift', hpf_swap', hPcf_rat']
      have hX_eq : (algebraMap (Polynomial K) (RatFunc K) Polynomial.X : RatFunc K) = RatFunc.X := rfl
      have hC_eq : algebraMap (Polynomial K) (RatFunc K) (Polynomial.C σ_u) = RatFunc.C σ_u := rfl
      rw [hX_eq, hC_eq]
      have hXpow : (RatFunc.X : RatFunc K) ^ shift * (RatFunc.X : RatFunc K) ^ ((e u + g) / 2) =
          (RatFunc.X : RatFunc K) ^ ((∑ i : Fin (m + 1), h_blk i) / 2) := by
        rw [← pow_add, hshift_add]
      rw [← hXpow]; ring
    have hps_eq :
        (PowerSeries.X : PowerSeries K) ^ shift *
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
        PowerSeries.C σ_u *
          PowerSeries.mk (fun n : ℕ =>
            (ε_perm : K) *
              ∑ f : Fin m → Fin (2 * n + 1),
                if ∑ j : Fin m, (f j).1 = 2 * n then
                  ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                    pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                      ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                else 0) := by
      have h1 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := K)) hpoly_eq
      simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, Polynomial.coe_C] at h1
      rw [hPcf_ps] at h1
      have hQunit : IsUnit (Q_cf : PowerSeries K) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        exact isUnit_iff_ne_zero.mpr hQ0
      obtain ⟨uQ, huQ⟩ := hQunit
      have h2 := congrArg (fun x => ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * x * invD) h1
      have hD_inv : (D_no_u : PowerSeries K) * invD = 1 := hinvD
      have hL : ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
          ((Q_cf : PowerSeries K) * (PowerSeries.X : PowerSeries K) ^ shift *
            ((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K)) * invD =
          (PowerSeries.X : PowerSeries K) ^ shift *
            (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) := by
        calc _ = (((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (Q_cf : PowerSeries K)) *
                ((PowerSeries.X : PowerSeries K) ^ shift *
                  (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD)) := by ring
          _ = _ := by rw [← huQ, Units.inv_mul, one_mul]
      have hR : ((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) *
          ((D_no_u : PowerSeries K) * (PowerSeries.C σ_u * ((Q_cf : PowerSeries K) *
            PowerSeries.mk (fun n : ℕ =>
              (ε_perm : K) *
                ∑ f : Fin m → Fin (2 * n + 1),
                  if ∑ j : Fin m, (f j).1 = 2 * n then
                    ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                      pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                        ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                  else 0)))) * invD =
          PowerSeries.C σ_u *
            PowerSeries.mk (fun n : ℕ =>
              (ε_perm : K) *
                ∑ f : Fin m → Fin (2 * n + 1),
                  if ∑ j : Fin m, (f j).1 = 2 * n then
                    ∑ E : ∀ j : Fin m, StrictPart (f j).1,
                      pfaffianList (cauchyPairEntry t) (cauchyVerts E) *
                        ∏ j : Fin m, I_fus j (f j).1 (fun i => I_blk i.1) (E j)
                  else 0) := by
        calc _ = (((uQ⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) * (Q_cf : PowerSeries K)) *
                ((D_no_u : PowerSeries K) * invD) *
                (PowerSeries.C σ_u * PowerSeries.mk _) := by ring
          _ = _ := by rw [← huQ, Units.inv_mul, hD_inv, one_mul, one_mul]
      rw [hL, hR] at h2
      exact h2
    have hcoeff := congrArg (PowerSeries.coeff (shift + k)) hps_eq
    have hLHS_c : PowerSeries.coeff (shift + k)
        ((PowerSeries.X : PowerSeries K) ^ shift *
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD)) =
        PowerSeries.coeff k
          (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (shift, k)]
      · simp
      · rintro ⟨a, b⟩ hab hne
        have := Finset.mem_antidiagonal.mp hab
        rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne (Prod.ext h (by omega))), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    rw [hLHS_c, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hε1, Int.cast_one, one_mul] at hcoeff
    rw [hcoeff]
    congr 1
    have hsing_j : ∀ (j : Fin m), j ≠ u →
        ∀ (fj : ℕ) (Ej : StrictPart fj),
          I_fus j fj (fun i => I_blk i.1) Ej = if Ej.1 = (I j).1 then 1 else 0 := by
      intro j hju fj Ej
      let j0 : Fin (m + 1) := if h : j.1 < u.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hj0_ne : j0 ≠ i1 := by
        intro h; have hv := congrArg Fin.val h; dsimp only [j0, i1] at hv
        by_cases hlt : j.1 < u.1
        · rw [dif_pos hlt] at hv; dsimp at hv; omega
        · rw [dif_neg hlt] at hv; dsimp at hv; exact hju (Fin.ext (by omega))
      have hsing_cond : ∀ i : Fin (m + 1), blk i = j ↔ i = j0 := by
        intro i
        constructor
        · intro hi
          have hiv : (blk i).1 = j.1 := congrArg Fin.val hi
          dsimp only [blk] at hiv
          apply Fin.ext; dsimp only [j0]
          by_cases hlt : j.1 < u.1
          · rw [dif_pos hlt]; dsimp only
            by_cases hi1 : i.1 ≤ u.1
            · rw [dif_pos hi1] at hiv; exact hiv
            · by_cases hi2 : i.1 = u.1 + 1
              · rw [dif_neg hi1, dif_pos hi2] at hiv; exact (hju (Fin.ext hiv.symm)).elim
              · rw [dif_neg hi1, dif_neg hi2] at hiv; dsimp at hiv; omega
          · rw [dif_neg hlt]; dsimp only
            by_cases hi1 : i.1 ≤ u.1
            · rw [dif_pos hi1] at hiv; dsimp at hiv; omega
            · by_cases hi2 : i.1 = u.1 + 1
              · rw [dif_neg hi1, dif_pos hi2] at hiv; exact (hju (Fin.ext hiv.symm)).elim
              · rw [dif_neg hi1, dif_neg hi2] at hiv; dsimp at hiv; omega
        · rintro rfl
          apply Fin.ext; dsimp only [blk, j0]
          by_cases hlt : j.1 < u.1
          · rw [dif_pos hlt, dif_pos (by dsimp; omega)]
          · rw [dif_neg hlt, dif_neg (by dsimp; omega), dif_neg (by dsimp; intro h; exact hju (Fin.ext (by omega)))]; simp
      have hα0 : α j0 = 0 := by simp [α, hj0_ne]
      have h1 := hsing j j0 hsing_cond hα0 fj (fun i => I_blk i.1) Ej
      have hbj : blk j0 = j := (hsing_cond j0).mpr rfl
      have hIblk : (I_blk j0).1 = (I j).1 := by
        dsimp only [I_blk]; rw [dif_neg hj0_ne]; exact congrArg (fun v' => (I v').1) hbj
      simpa [hIblk] using h1
    have hpair_u : ∀ (fu : ℕ) (Eu : StrictPart fu),
        I_fus u fu (fun i => I_blk i.1) Eu =
          (Classical.choose cauchy_cluster_fusion fu g (e u) (I u) w Eu : K) := by
      intro fu Eu
      have hpair_cond : ∀ i : Fin (m + 1), blk i = u ↔ i = i0 ∨ i = i1 := by
        intro i
        constructor
        · intro hi
          have hiv : (blk i).1 = u.1 := congrArg Fin.val hi
          dsimp only [blk] at hiv
          by_cases h1 : i.1 ≤ u.1
          · simp [h1] at hiv; exact Or.inl (Fin.ext hiv)
          · by_cases h2 : i.1 = u.1 + 1
            · exact Or.inr (Fin.ext h2)
            · simp [h1, h2] at hiv; omega
        · rintro (rfl | rfl)
          · apply Fin.ext; simp [blk, i0]
          · apply Fin.ext; dsimp only [blk, i1]; simp
      have hlt01 : i0 < i1 := Fin.lt_def.mpr (by simp [i0, i1])
      have hi0_ne : i0 ≠ i1 := ne_of_lt hlt01
      have hα0 : α i0 = 0 := by simp [α, hi0_ne]
      have hα1 : α i1 = 1 := by simp [α]
      have h0 := hpair u i0 i1 hlt01 hpair_cond hα0 hα1 fu (fun i => I_blk i.1) Eu
      have hblk0 : blk i0 = u := (hpair_cond i0).mpr (Or.inl rfl)
      have hh0 : h_blk i0 = e u := by dsimp only [h_blk]; rw [if_neg hi0_ne, hblk0]
      have hh1 : h_blk i1 = g := by simp [h_blk]
      have hcast : ∀ (h1 h0 : ℕ) (h1e : h1 = g) (h0e : h0 = e u)
          (a' : StrictPart h0) (x' : StrictPart h1),
          a'.1 = (I u).1 → x'.1 = w.1 →
          Classical.choose cauchy_cluster_fusion fu h1 h0 a' x' Eu =
            Classical.choose cauchy_cluster_fusion fu g (e u) (I u) w Eu := by
        intro h1 h0 h1e h0e a' x' ha hx
        subst h1e; subst h0e
        have ha' : a' = I u := Subtype.ext ha
        have hx' : x' = w := Subtype.ext hx
        rw [ha', hx']
      rw [h0]; congr 1
      exact hcast (h_blk i1) (h_blk i0) hh1 hh0 (I_blk i0) (I_blk i1)
        (by dsimp only [I_blk]; rw [dif_neg hi0_ne]; exact congrArg (fun v' => (I v').1) hblk0)
        (by dsimp only [I_blk]; rw [dif_pos rfl])
    let eu_tgt : ℕ := 2 * k + (e u + g) % 2
    have hsum_tgt : (∑ j : Fin m, if j = u then eu_tgt else e j) = 2 * (shift + k) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin m => if j = u then eu_tgt else e j)
        (Finset.mem_univ u)
      have h2 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ u)
      have h3 : ∑ j ∈ Finset.univ.erase u, (if j = u then eu_tgt else e j) =
          ∑ j ∈ Finset.univ.erase u, e j :=
        Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [if_pos rfl, h3] at h1
      dsimp only [eu_tgt, shift, h_tot] at h1 ⊢; omega
    have hlt_tgt : ∀ j : Fin m, (if j = u then eu_tgt else e j) < 2 * (shift + k) + 1 := fun j => by
      have := Finset.single_le_sum (f := fun j : Fin m => if j = u then eu_tgt else e j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    let f_tgt : Fin m → Fin (2 * (shift + k) + 1) := fun j =>
      ⟨if j = u then eu_tgt else e j, hlt_tgt j⟩
    rw [Finset.sum_eq_single f_tgt]
    · rw [if_pos hsum_tgt]
      let mkE : StrictPart eu_tgt → (∀ j : Fin m, StrictPart (f_tgt j).1) := fun F j =>
        if hj : j = u then ⟨F.1, by simp [f_tgt, hj, F.2]⟩
        else ⟨(I j).1, by simp [f_tgt, hj, (I j).2]⟩
      have hmkE_inj : Function.Injective mkE := fun F₁ F₂ h => by
        have h1 := congrFun h u
        dsimp only [mkE] at h1; rw [dif_pos rfl, dif_pos rfl] at h1
        exact Subtype.ext (congrArg (fun S : StrictPart (f_tgt u).1 => S.1) h1)
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkE))]
      · rw [Finset.sum_image (fun _ _ _ _ h => hmkE_inj h)]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u)]
        have hprod1 : ∏ j ∈ Finset.univ.erase u, I_fus j (f_tgt j).1 (fun i => I_blk i.1) (mkE F j) = 1 :=
          Finset.prod_eq_one fun j hj => by
            have hne := Finset.ne_of_mem_erase hj
            rw [hsing_j j hne, if_pos (by dsimp only [mkE]; rw [dif_neg hne])]
        rw [hprod1, mul_one]
        have hpair_F : I_fus u (f_tgt u).1 (fun i => I_blk i.1) (mkE F u) =
            (Classical.choose cauchy_cluster_fusion eu_tgt g (e u) (I u) w F : K) := by
          have hf_u : (f_tgt u).1 = eu_tgt := by simp [f_tgt]
          have hcast : ∀ (d : ℕ) (hd : d = eu_tgt) (Eu : StrictPart d), Eu.1 = F.1 →
              I_fus u d (fun i => I_blk i.1) Eu =
                (Classical.choose cauchy_cluster_fusion eu_tgt g (e u) (I u) w F : K) := by
            intro d hd Eu hEu; subst hd
            have hEq : Eu = F := Subtype.ext hEu
            rw [hEq]; exact hpair_u eu_tgt F
          exact hcast (f_tgt u).1 hf_u (mkE F u) (by dsimp only [mkE]; rw [dif_pos rfl])
        rw [hpair_F, mul_comm]
      · intro E _ hnot
        have hex : ∃ j : Fin m, j ≠ u ∧ (E j).1 ≠ (I j).1 := by
          by_contra hall; push Not at hall
          apply hnot
          have hEu_sum : ∑ i ∈ (E u).1, (2 * i + 1) = eu_tgt := by
            have := (E u).2; simpa [f_tgt] using this
          refine Finset.mem_image.mpr ⟨⟨(E u).1, hEu_sum⟩, Finset.mem_univ _, funext fun j => ?_⟩
          apply Subtype.ext
          by_cases hj : j = u
          · subst hj; dsimp only [mkE]; rw [dif_pos rfl]
          · dsimp only [mkE]; rw [dif_neg hj]; exact (hall j hj).symm
        obtain ⟨j, hju, hEne⟩ := hex
        have h0 : ∏ j' : Fin m, I_fus j' (f_tgt j').1 (fun i => I_blk i.1) (E j') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hsing_j j hju, if_neg hEne])
        rw [h0, mul_zero]
    · intro f _ hne
      split_ifs with hsum_f
      · refine Finset.sum_eq_zero fun E _ => ?_
        have hex : ∃ j : Fin m, j ≠ u ∧ (E j).1 ≠ (I j).1 := by
          by_contra hall; push Not at hall
          apply hne; funext j; apply Fin.ext
          have hother : ∀ v : Fin m, v ≠ u → (f v).1 = e v := fun v hv => by
            rw [← (E v).2, hall v hv, (I v).2]
          by_cases hju : j = u
          · rw [hju]
            have h1 := Finset.add_sum_erase Finset.univ (fun v : Fin m => (f v).1) (Finset.mem_univ u)
            have h2 := Finset.add_sum_erase Finset.univ (fun v : Fin m => (f_tgt v).1) (Finset.mem_univ u)
            have h3 : ∑ v ∈ Finset.univ.erase u, (f v).1 = ∑ v ∈ Finset.univ.erase u, (f_tgt v).1 :=
              Finset.sum_congr rfl fun v hv => by
                have hne_v := Finset.ne_of_mem_erase hv
                simp [f_tgt, hne_v, hother v hne_v]
            have h4 : ∑ v : Fin m, (f_tgt v).1 = 2 * (shift + k) := hsum_tgt
            omega
          · simp [f_tgt, hju, hother j hju]
        obtain ⟨j, hju, hEne⟩ := hex
        have h0 : ∏ j' : Fin m, I_fus j' (f j').1 (fun i => I_blk i.1) (E j') = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hsing_j j hju, if_neg hEne])
        rw [h0, mul_zero]
      · rfl
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma coeff_prod_powerSeries {K : Type} [CommRing K] {n : ℕ}
    (f : Fin n → PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (∏ i : Fin n, f i) =
      ∑ c : Fin n → Fin (k + 1),
        if ∑ i : Fin n, (c i).1 = k then ∏ i : Fin n, PowerSeries.coeff (c i).1 (f i) else 0 := by
  induction n generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, PowerSeries.coeff_one, Finset.sum_empty]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {Fin.elim0} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  | succ n ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul]
    simp_rw [ih]
    -- Reindex `(a, b) ∈ antidiagonal k` + `c' : Fin n → Fin (b + 1)` into `c : Fin (n + 1) → Fin (k + 1)`
    have hRHS_split :
        (∑ c : Fin (n + 1) → Fin (k + 1),
          if ∑ i : Fin (n + 1), (c i).1 = k then ∏ i : Fin (n + 1), PowerSeries.coeff (c i).1 (f i) else 0) =
        ∑ a : Fin (k + 1), ∑ c' : Fin n → Fin (k + 1),
          if a.1 + ∑ i : Fin n, (c' i).1 = k then
            PowerSeries.coeff a.1 (f 0) * ∏ i : Fin n, PowerSeries.coeff (c' i).1 (f i.succ)
          else 0 := by
      let eCons : (Fin (k + 1) × (Fin n → Fin (k + 1))) ≃ (Fin (n + 1) → Fin (k + 1)) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun c => (c 0, fun i => c i.succ)
          left_inv := fun ⟨a, c'⟩ => Prod.ext rfl (funext fun i => rfl)
          right_inv := fun c => funext fun i => by cases i using Fin.cases <;> rfl }
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv eCons _ _ fun ⟨a, c'⟩ => ?_).symm
      simp only [eCons, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hRHS_split, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    let emb : (Fin n → Fin (k - a.1 + 1)) → (Fin n → Fin (k + 1)) := fun c' i =>
      ⟨(c' i).1, by have := (c' i).2; omega⟩
    have hemb_inj : Function.Injective emb := fun c₁ c₂ h => funext fun i =>
      Fin.ext (congrArg (Fin.val : Fin (k + 1) → ℕ) (congrFun h i))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.sum_congr rfl fun c' _ => ?_
      have hiff : (a.1 + ∑ i : Fin n, (c' i).1 = k) ↔ (∑ i : Fin n, (c' i).1 = k - a.1) := by
        have := a.2; omega
      simp only [emb, hiff]
      split_ifs <;> ring
    · intro c' _ hnot
      rw [if_neg]
      intro hsum
      apply hnot
      have hlt : ∀ i : Fin n, (c' i).1 < k - a.1 + 1 := fun i => by
        have hle := Finset.single_le_sum (f := fun i : Fin n => (c' i).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact Finset.mem_image.mpr ⟨fun i => ⟨(c' i).1, hlt i⟩, Finset.mem_univ _, funext fun i => Fin.ext rfl⟩

private lemma twin_paired_product_laurent_at {K : Type} [Field K] {m R : ℕ}
    (t : Fin m → K) (ht : Function.Injective t)
    (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow (2 * R) (E u))
    (w : StrictPartPow (2 * R) M)
    (hI_tw : ∀ (u : Fin m) (r : Fin R),
      (∑ i ∈ (I u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ (I u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2)
    (hw_tw : ∀ r : Fin R,
      (∑ i ∈ w.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
      (∑ i ∈ w.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) :
    let e_sp : Fin (2 * R) → Fin m → ℕ := fun sp u => ∑ i ∈ (I u).1 sp, (2 * i + 1)
    let g_sp : Fin (2 * R) → ℕ := fun sp => ∑ i ∈ w.1 sp, (2 * i + 1)
    let π_tot : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (e_sp sp u + g_sp sp) / 2
    let δ_tot : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (e_sp sp u + g_sp sp) % 2
    ∃ P_prod : Polynomial K,
      (P_prod = 0 ∨ P_prod.natDegree ≤ ∑ u : Fin m, π_tot u) ∧
      (∀ u : Fin m, 2 * π_tot u + δ_tot u = E u + M ∧ δ_tot u % 2 = 0) ∧
      (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
        P_prod.eval s₀ =
          (∏ u : Fin m, (s₀ - t u) ^ (π_tot u)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀))
              (cauchyVerts
                (m := fun x => Fin.lastCases (g_sp sp) (e_sp sp) x)
                (fun x => Fin.lastCases
                  (motive := fun x => StrictPart (Fin.lastCases (g_sp sp) (e_sp sp) x))
                  ⟨w.1 sp, by simp [g_sp]⟩ (fun u => ⟨(I u).1 sp, by simp [e_sp]⟩) x)))) ∧
      (∀ (u : Fin m) (invD : PowerSeries K),
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) :
          PowerSeries K) * invD = 1 →
        ∀ k : ℕ,
          PowerSeries.coeff k
            (((P_prod.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
          ∑ F : StrictPartPow (2 * R) (2 * k + δ_tot u),
            if ∀ r : Fin R,
                (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (Classical.choose cauchy_cluster_fusion
                  (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
                  ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry t)
                  (cauchyVerts
                    (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
                    (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                      else ⟨(I v).1 sp, by simp [hv, e_sp]⟩)))
            else 0) := by
  intro e_sp g_sp π_tot δ_tot
  have hsp : ∀ sp : Fin (2 * R),
      ∃ P_sp : Polynomial K,
        (P_sp = 0 ∨ P_sp.natDegree ≤ ∑ u : Fin m, (e_sp sp u + g_sp sp) / 2) ∧
        (∀ s₀ : K, (∀ u : Fin m, t u ≠ s₀) →
          P_sp.eval s₀ =
            (∏ u : Fin m, (s₀ - t u) ^ ((e_sp sp u + g_sp sp) / 2)) *
            pfaffianList (cauchyPairEntry (Fin.snoc t s₀))
              (cauchyVerts
                (m := fun x => Fin.lastCases (g_sp sp) (e_sp sp) x)
                (fun x => Fin.lastCases
                  (motive := fun x => StrictPart (Fin.lastCases (g_sp sp) (e_sp sp) x))
                  ⟨w.1 sp, by simp [g_sp]⟩ (fun u => ⟨(I u).1 sp, by simp [e_sp]⟩) x))) ∧
        (∀ (u : Fin m) (invD : PowerSeries K),
          ((∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K) :
            PowerSeries K) * invD = 1 →
          ∀ k : ℕ,
            PowerSeries.coeff k
              (((P_sp.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD) =
            (-1 : K) ^ ((w.1 sp).card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 sp).card) *
            ∑ F : StrictPart (2 * k + (e_sp sp u + g_sp sp) % 2),
              (Classical.choose cauchy_cluster_fusion (2 * k + (e_sp sp u + g_sp sp) % 2)
                (g_sp sp) (e_sp sp u) ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ F : K) *
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun v => if v = u then 2 * k + (e_sp sp u + g_sp sp) % 2 else e_sp sp v)
                  (fun v => if hv : v = u then ⟨F.1, by simp [hv, F.2]⟩
                    else ⟨(I v).1 sp, by simp [hv, e_sp]⟩))) := fun sp =>
    single_species_laurent_at t ht (e_sp sp) (g_sp sp) (fun u => ⟨(I u).1 sp, rfl⟩) ⟨w.1 sp, rfl⟩
  choose P_sp hdeg_sp hev_sp hcoeff_sp using hsp
  refine ⟨∏ sp : Fin (2 * R), P_sp sp, ?_, ?_, ?_, ?_⟩
  · -- Degree bound
    by_cases h0 : (∏ sp : Fin (2 * R), P_sp sp) = 0
    · exact Or.inl h0
    · right
      have hne : ∀ sp : Fin (2 * R), P_sp sp ≠ 0 := fun sp h => h0 (Finset.prod_eq_zero (Finset.mem_univ sp) h)
      calc (∏ sp : Fin (2 * R), P_sp sp).natDegree
          ≤ ∑ sp : Fin (2 * R), (P_sp sp).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ sp : Fin (2 * R), ∑ u : Fin m, (e_sp sp u + g_sp sp) / 2 :=
            Finset.sum_le_sum fun sp _ => (hdeg_sp sp).resolve_left (hne sp)
        _ = ∑ u : Fin m, π_tot u := Finset.sum_comm
  · -- `2 * π_tot u + δ_tot u = E u + M` and `δ_tot u % 2 = 0`
    intro u
    constructor
    · calc 2 * π_tot u + δ_tot u
          = ∑ sp : Fin (2 * R), (2 * ((e_sp sp u + g_sp sp) / 2) + (e_sp sp u + g_sp sp) % 2) := by
              dsimp only [π_tot, δ_tot]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        _ = ∑ sp : Fin (2 * R), (e_sp sp u + g_sp sp) :=
              Finset.sum_congr rfl fun sp _ => Nat.div_add_mod _ 2
        _ = (∑ sp : Fin (2 * R), e_sp sp u) + ∑ sp : Fin (2 * R), g_sp sp := Finset.sum_add_distrib
        _ = E u + M := by rw [(I u).2, w.2]
    · -- Pair `2r` and `2r + 1`!
      let ePair : Fin R × Fin 2 ≃ Fin (2 * R) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
          left_inv := fun ⟨r, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun sp => Fin.ext (by dsimp; omega) }
      have hsum_pair : δ_tot u = ∑ r : Fin R,
          ((e_sp ⟨2 * r.1, by omega⟩ u + g_sp ⟨2 * r.1, by omega⟩) % 2 +
           (e_sp ⟨2 * r.1 + 1, by omega⟩ u + g_sp ⟨2 * r.1 + 1, by omega⟩) % 2) := by
        dsimp only [δ_tot]
        rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => by rw [Fin.sum_univ_two]; rfl
      rw [hsum_pair]
      have hpair_even : ∀ r : Fin R,
          ((e_sp ⟨2 * r.1, by omega⟩ u + g_sp ⟨2 * r.1, by omega⟩) % 2 +
           (e_sp ⟨2 * r.1 + 1, by omega⟩ u + g_sp ⟨2 * r.1 + 1, by omega⟩) % 2) % 2 = 0 := fun r => by
        have h1 := hI_tw u r; have h2 := hw_tw r; dsimp only [e_sp, g_sp]; omega
      have hmod_sum : ∀ (s : Finset (Fin R)) (f : Fin R → ℕ),
          (∀ r ∈ s, f r % 2 = 0) → (∑ r ∈ s, f r) % 2 = 0 := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 := hf a (Finset.mem_insert_self _ _)
          have h2 := ih fun r hr => hf r (Finset.mem_insert_of_mem hr)
          omega
      exact hmod_sum Finset.univ _ fun r _ => hpair_even r
  · -- Pointwise evaluation at `s₀`
    intro s₀ hs₀
    rw [Polynomial.eval_prod]
    simp_rw [hev_sp _ s₀ hs₀, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun u _ => by rw [← Finset.prod_pow_eq_pow_sum]
  · -- Power-series Laurent expansion at `u`!
    intro u invD hinvD k
    -- Construct per-species `invD_sp sp` and check `∏ sp, invD_sp sp = invD`
    have hunit_sp : ∀ sp : Fin (2 * R),
        ∃ invD_sp : PowerSeries K,
          ((∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K) :
            PowerSeries K) * invD_sp = 1 := by
      intro sp
      have hne0 : (∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K).eval 0 ≠ 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
        exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
      have hu : IsUnit ((∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K) :
          PowerSeries K) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
        exact isUnit_iff_ne_zero.mpr hne0
      obtain ⟨uS, huS⟩ := hu
      exact ⟨((uS⁻¹ : (PowerSeries K)ˣ) : PowerSeries K), by rw [← huS, Units.mul_inv]⟩
    choose invD_sp hinvD_sp using hunit_sp
    have hprod_D :
        ∏ sp : Fin (2 * R),
          ((∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K) :
            PowerSeries K) =
        ((∏ v ∈ Finset.univ.erase u,
            (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) : PowerSeries K) := by
      have hcoe_prod : ∀ (s : Finset (Fin (2 * R))) (q : Fin (2 * R) → Polynomial K),
          ∏ i ∈ s, ((q i : Polynomial K) : PowerSeries K) = ((∏ i ∈ s, q i : Polynomial K) : PowerSeries K) := by
        intro s q; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.prod_insert ha, ih]
      rw [hcoe_prod Finset.univ (fun sp => ∏ v ∈ Finset.univ.erase u,
        (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2))]
      congr 1
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun v _ => by rw [← Finset.prod_pow_eq_pow_sum]
    have hinv_eq : invD = ∏ sp : Fin (2 * R), invD_sp sp := by
      have h1 : (∏ sp : Fin (2 * R),
          ((∏ v ∈ Finset.univ.erase u,
              (Polynomial.X + Polynomial.C (t u - t v)) ^ ((e_sp sp v + g_sp sp) / 2) : Polynomial K) :
            PowerSeries K)) * (∏ sp : Fin (2 * R), invD_sp sp) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun sp _ => hinvD_sp sp
      rw [hprod_D] at h1
      calc invD = 1 * invD := (one_mul _).symm
        _ = ((∏ sp : Fin (2 * R), invD_sp sp) *
              ((∏ v ∈ Finset.univ.erase u,
                (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) : PowerSeries K)) * invD := by
            rw [mul_comm (∏ sp : Fin (2 * R), invD_sp sp), h1]
        _ = (∏ sp : Fin (2 * R), invD_sp sp) *
              (((∏ v ∈ Finset.univ.erase u,
                (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_tot v) : Polynomial K) : PowerSeries K) * invD) := by
            ring
        _ = ∏ sp : Fin (2 * R), invD_sp sp := by rw [hinvD, mul_one]
    have hprod_ps :
        (((∏ sp : Fin (2 * R), P_sp sp).comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD =
        ∏ sp : Fin (2 * R),
          ((((P_sp sp).comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_sp sp) := by
      rw [hinv_eq, Polynomial.prod_comp]
      have hcoe_prod : ∀ (s : Finset (Fin (2 * R))) (q : Fin (2 * R) → Polynomial K),
          ((∏ i ∈ s, q i : Polynomial K) : PowerSeries K) = ∏ i ∈ s, ((q i : Polynomial K) : PowerSeries K) := by
        intro s q; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.prod_insert ha, ih]
      rw [hcoe_prod, ← Finset.prod_mul_distrib]
    rw [hprod_ps, coeff_prod_powerSeries]
    -- Sign cancellation across twin pairs!
    have hsign_prod :
        ∏ sp : Fin (2 * R),
          (-1 : K) ^ ((w.1 sp).card * ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 sp).card) = 1 := by
      let ePair : Fin R × Fin 2 ≃ Fin (2 * R) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
          left_inv := fun ⟨r, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun sp => Fin.ext (by dsimp; omega) }
      rw [← Fintype.prod_equiv ePair _ _ fun _ => rfl, Fintype.prod_prod_type]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [Fin.prod_univ_two, ← pow_add]
      have hcard_par : ∀ (S : Finset ℕ), S.card % 2 = (∑ i ∈ S, (2 * i + 1)) % 2 := fun S => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]; omega
      have hw_par : (w.1 ⟨2 * r.1, by omega⟩).card % 2 = (w.1 ⟨2 * r.1 + 1, by omega⟩).card % 2 := by
        rw [hcard_par, hcard_par]; exact hw_tw r
      have hI_sum_par :
          (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1, by omega⟩).card) % 2 =
          (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1 + 1, by omega⟩).card) % 2 := by
        have hgen : ∀ s : Finset (Fin m),
            (∑ v ∈ s, ((I v).1 ⟨2 * r.1, by omega⟩).card) % 2 =
            (∑ v ∈ s, ((I v).1 ⟨2 * r.1 + 1, by omega⟩).card) % 2 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have h1 : ((I a).1 ⟨2 * r.1, by omega⟩).card % 2 = ((I a).1 ⟨2 * r.1 + 1, by omega⟩).card % 2 := by
              rw [hcard_par, hcard_par]; exact hI_tw a r
            omega
        exact hgen _
      have heven_exp :
          ((w.1 ⟨2 * r.1, by omega⟩).card *
              ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1, by omega⟩).card +
           (w.1 ⟨2 * r.1 + 1, by omega⟩).card *
              ∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1 + 1, by omega⟩).card) % 2 = 0 := by
        have hmul_mod : ∀ a b a' b' : ℕ, a % 2 = a' % 2 → b % 2 = b' % 2 → (a * b + a' * b') % 2 = 0 := by
          intro a b a' b' ha hb
          have h1 : (a * b) % 2 = (a' * b') % 2 := by
            rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]
          omega
        exact hmul_mod _ _ _ _ hw_par hI_sum_par
      have hq :
          (w.1 ⟨2 * r.1, by omega⟩).card *
              (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1, by omega⟩).card) +
           (w.1 ⟨2 * r.1 + 1, by omega⟩).card *
              (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1 + 1, by omega⟩).card) =
          2 * (((w.1 ⟨2 * r.1, by omega⟩).card *
              (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1, by omega⟩).card) +
           (w.1 ⟨2 * r.1 + 1, by omega⟩).card *
              (∑ v ∈ Finset.univ.filter (fun v : Fin m => u.1 < v.1), ((I v).1 ⟨2 * r.1 + 1, by omega⟩).card)) / 2) := by
        omega
      have he0 : ePair (r, 0) = ⟨2 * r.1, by omega⟩ := Fin.ext (by simp [ePair])
      have he1 : ePair (r, 1) = ⟨2 * r.1 + 1, by omega⟩ := Fin.ext (by simp [ePair])
      rw [he0, he1, hq, pow_mul]; norm_num
    -- Expand `∏ sp, (coeff (c sp) ...)` and match fibers of `F : StrictPartPow (2 * R) (2 * k + δ_tot u)`!
    let term_F : StrictPartPow (2 * R) (2 * k + δ_tot u) → K := fun F =>
      (∏ sp : Fin (2 * R),
        (Classical.choose cauchy_cluster_fusion
          (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
          ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
      (∏ sp : Fin (2 * R),
        pfaffianList (cauchyPairEntry t)
          (cauchyVerts
            (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1) else e_sp sp v)
            (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
              else ⟨(I v).1 sp, by simp [hv, e_sp]⟩)))
    -- Drop the twin-parity `if` on RHS using `part3b_twoPt_odd_vanish` (non-parity-matching `F` vanish!)
    let goodF : Finset (StrictPartPow (2 * R) (2 * k + δ_tot u)) :=
      Finset.univ.filter fun F =>
        ∀ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 = (e_sp sp u + g_sp sp) % 2
    have hRHS_eq_good :
        (∑ F : StrictPartPow (2 * R) (2 * k + δ_tot u),
          if ∀ r : Fin R,
              (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            term_F F else 0) =
        ∑ F ∈ goodF, term_F F := by
      rw [← Finset.sum_subset (Finset.subset_univ goodF)]
      · refine Finset.sum_congr rfl fun F hF => ?_
        have hpar := (Finset.mem_filter.mp hF).2
        rw [if_pos]
        intro r
        have h1 := hpar ⟨2 * r.1, by omega⟩
        have h2 := hpar ⟨2 * r.1 + 1, by omega⟩
        have h3 := hI_tw u r; have h4 := hw_tw r
        dsimp only [e_sp, g_sp] at h1 h2; omega
      · intro F _ hnot
        split_ifs with htw
        · have hex : ∃ sp : Fin (2 * R), ((∑ i ∈ F.1 sp, (2 * i + 1)) + g_sp sp + e_sp sp u) % 2 = 1 := by
            have hnot' : ¬ ∀ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) % 2 = (e_sp sp u + g_sp sp) % 2 :=
              fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            push Not at hnot'
            obtain ⟨sp, hsp_ne⟩ := hnot'
            exact ⟨sp, by omega⟩
          obtain ⟨sp, hodd_sp⟩ := hex
          have hzero := part3b_twoPt_odd_vanish (∑ i ∈ F.1 sp, (2 * i + 1)) (g_sp sp) (e_sp sp u)
            ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ hodd_sp
          dsimp only [term_F]
          rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by simp [hzero]), zero_mul]
        · rfl
    rw [show (∑ F : StrictPartPow (2 * R) (2 * k + δ_tot u), _) = ∑ F ∈ goodF, term_F F from hRHS_eq_good]
    -- Partition `goodF` by `c(F) sp := (∑ i ∈ F.1 sp, (2 * i + 1)) / 2`!
    let cOf : StrictPartPow (2 * R) (2 * k + δ_tot u) → (Fin (2 * R) → Fin (k + 1)) := fun F sp =>
      if h : (∑ i ∈ F.1 sp, (2 * i + 1)) / 2 < k + 1 then ⟨(∑ i ∈ F.1 sp, (2 * i + 1)) / 2, h⟩
      else ⟨0, Nat.succ_pos k⟩
    have hcOf_sum : ∀ F ∈ goodF,
        (∀ sp : Fin (2 * R), (cOf F sp).1 = (∑ i ∈ F.1 sp, (2 * i + 1)) / 2) ∧
        (∑ sp : Fin (2 * R), (cOf F sp).1 = k) := by
      intro F hF
      have hpar := (Finset.mem_filter.mp hF).2
      have hdiv_sum : 2 * (∑ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) / 2) + δ_tot u = 2 * k + δ_tot u := by
        calc 2 * (∑ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) / 2) + δ_tot u
            = ∑ sp : Fin (2 * R), (2 * ((∑ i ∈ F.1 sp, (2 * i + 1)) / 2) + (e_sp sp u + g_sp sp) % 2) := by
                dsimp only [δ_tot]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          _ = ∑ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) :=
                Finset.sum_congr rfl fun sp _ => by rw [← hpar sp]; exact Nat.div_add_mod _ 2
          _ = 2 * k + δ_tot u := F.2
      have hsum_k : ∑ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) / 2 = k := by omega
      have hlt : ∀ sp : Fin (2 * R), (∑ i ∈ F.1 sp, (2 * i + 1)) / 2 < k + 1 := fun sp => by
        have := Finset.single_le_sum (f := fun sp : Fin (2 * R) => (∑ i ∈ F.1 sp, (2 * i + 1)) / 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ sp)
        omega
      refine ⟨fun sp => by simp only [cOf, dif_pos (hlt sp)], ?_⟩
      simp only [cOf, hlt, ↓reduceDIte]
      exact hsum_k
    rw [← Finset.sum_fiberwise_of_maps_to (g := cOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcsum : ∑ sp : Fin (2 * R), (c sp).1 = k
    · rw [if_pos hcsum]
      simp_rw [hcoeff_sp _ u (invD_sp _) (hinvD_sp _)]
      rw [Finset.prod_mul_distrib, hsign_prod, one_mul, Fintype.prod_sum]
      -- Bijection between `F_tup : ∀ sp, StrictPart (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)` and `{F ∈ goodF | cOf F = c}`!
      let mkF : (∀ sp : Fin (2 * R), StrictPart (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)) →
          StrictPartPow (2 * R) (2 * k + δ_tot u) := fun Ft =>
        ⟨fun sp => (Ft sp).1, by
          calc ∑ sp : Fin (2 * R), ∑ i ∈ (Ft sp).1, (2 * i + 1)
              = ∑ sp : Fin (2 * R), (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2) :=
                Finset.sum_congr rfl fun sp _ => (Ft sp).2
            _ = 2 * (∑ sp : Fin (2 * R), (c sp).1) + δ_tot u := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = 2 * k + δ_tot u := by rw [hcsum]⟩
      have hmkF_inj : Function.Injective mkF := fun A B h => funext fun sp =>
        Subtype.ext (congrFun (congrArg Subtype.val h) sp)
      have hfib_eq : Finset.filter (fun F => cOf F = c) goodF = Finset.univ.image mkF := by
        ext F
        simp only [Finset.mem_filter, goodF, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hpar, hc_eq⟩
          have hF_in : F ∈ goodF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩
          have hval := (hcOf_sum F hF_in).1
          refine ⟨fun sp => ⟨F.1 sp, by
            have h1 : (c sp).1 = (∑ i ∈ F.1 sp, (2 * i + 1)) / 2 := by rw [← hc_eq]; exact hval sp
            rw [h1, ← hpar sp]; exact (Nat.div_add_mod _ 2).symm⟩, ?_⟩
          exact Subtype.ext rfl
        · rintro ⟨Ft, rfl⟩
          have hpar : ∀ sp : Fin (2 * R), (∑ i ∈ (Ft sp).1, (2 * i + 1)) % 2 = (e_sp sp u + g_sp sp) % 2 := fun sp => by
            rw [(Ft sp).2]; omega
          refine ⟨hpar, funext fun sp => ?_⟩
          have hdiv : (∑ i ∈ (Ft sp).1, (2 * i + 1)) / 2 = (c sp).1 := by
            rw [(Ft sp).2]; omega
          apply Fin.ext
          have hlt : (c sp).1 < k + 1 := (c sp).2
          dsimp only [cOf, mkF]
          rw [hdiv, dif_pos hlt]
      rw [hfib_eq, Finset.sum_image (fun _ _ _ _ h => hmkF_inj h)]
      refine Finset.sum_congr rfl fun Ft _ => ?_
      rw [Finset.prod_mul_distrib]
      dsimp only [term_F, mkF]
      congr 1
      · refine Finset.prod_congr rfl fun sp _ => ?_
        have hE_eq : ∑ i ∈ (Ft sp).1, (2 * i + 1) = 2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2 := (Ft sp).2
        have hcast : ∀ (d : ℕ) (hd : d = 2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)
            (G : StrictPart d), G.1 = (Ft sp).1 →
            (Classical.choose cauchy_cluster_fusion (2 * (c sp).1 + (e_sp sp u + g_sp sp) % 2)
              (g_sp sp) (e_sp sp u) ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ (Ft sp) : K) =
            (Classical.choose cauchy_cluster_fusion d (g_sp sp) (e_sp sp u)
              ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ G : K) := by
          intro d hd G hG; subst hd
          have : G = Ft sp := Subtype.ext hG
          subst this; rfl
        exact hcast _ hE_eq ⟨(Ft sp).1, rfl⟩ rfl
      · refine Finset.prod_congr rfl fun sp _ => ?_
        congr 1; unfold cauchyVerts; congr 1; funext v
        by_cases hv : v = u <;> simp [hv]
    · rw [if_neg hcsum]
      symm
      refine Finset.sum_eq_zero fun F hF => ?_
      exfalso
      obtain ⟨hFg, hc_eq⟩ := Finset.mem_filter.mp hF
      have := (hcOf_sum F hFg).2
      rw [hc_eq] at this
      exact hcsum this

/-! ## Section 4B: Parts (3c), (3d), and top-level `solution` -/

private lemma powerSeries_unit_inv {K : Type} [Field K] (q : Polynomial K) (hq : q.eval 0 ≠ 0) :
    ∃ invQ : PowerSeries K, (q : PowerSeries K) * invQ = 1 := by
  have hu : IsUnit (q : PowerSeries K) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact isUnit_iff_ne_zero.mpr hq
  obtain ⟨u, hu⟩ := hu
  exact ⟨((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K), by rw [← hu, Units.mul_inv]⟩

private lemma powerSeries_inv_unique {K : Type} [CommRing K] {a b c : PowerSeries K}
    (hb : a * b = 1) (hc : a * c = 1) : b = c := by
  calc b = 1 * b := (one_mul b).symm
    _ = (c * a) * b := by rw [mul_comm c a, hc]
    _ = c * (a * b) := by ring
    _ = c := by rw [hb, mul_one]

private lemma twin_sum_zero_of_lt_or_odd {K : Type} [Field K] {m R : ℕ}
    (t : Fin m → K) (E : Fin m → ℕ) (M : ℕ)
    (I : ∀ u : Fin m, StrictPartPow (2 * R) (E u))
    (w : StrictPartPow (2 * R) M)
    (u : Fin m) (E' : ℕ)
    (hbad : E' < (∑ sp : Fin (2 * R), ((∑ i ∈ (I u).1 sp, (2 * i + 1)) +
      (∑ i ∈ w.1 sp, (2 * i + 1))) % 2) ∨ E' % 2 = 1) :
    (∑ F : StrictPartPow (2 * R) E',
      if ∀ r : Fin R,
          (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
        (∏ sp : Fin (2 * R),
          (Classical.choose cauchy_cluster_fusion
            (∑ i ∈ F.1 sp, (2 * i + 1))
            (∑ i ∈ w.1 sp, (2 * i + 1))
            (∑ i ∈ (I u).1 sp, (2 * i + 1))
            ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin (2 * R),
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun v => if v = u then ∑ i ∈ F.1 sp, (2 * i + 1)
                else ∑ i ∈ (I v).1 sp, (2 * i + 1))
              (fun v => if hv : v = u then ⟨F.1 sp, by simp [hv]⟩
                else ⟨(I v).1 sp, by simp [hv]⟩)))
      else 0) = 0 := by
  refine Finset.sum_eq_zero fun F _ => ?_
  split_ifs with htw
  · rcases hbad with hlt | hodd
    · have hex : ∃ sp : Fin (2 * R),
          ((∑ i ∈ F.1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1)) +
           (∑ i ∈ (I u).1 sp, (2 * i + 1))) % 2 = 1 := by
        by_contra hall; push Not at hall
        have hle : ∀ sp : Fin (2 * R),
            ((∑ i ∈ (I u).1 sp, (2 * i + 1)) + (∑ i ∈ w.1 sp, (2 * i + 1))) % 2 ≤
              ∑ i ∈ F.1 sp, (2 * i + 1) := fun sp => by
          have := hall sp; omega
        have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun sp _ => hle sp
        rw [F.2] at hsum_le; omega
      obtain ⟨sp, hsp⟩ := hex
      have hzero := part3b_twoPt_odd_vanish _ _ _ ⟨(I u).1 sp, rfl⟩ ⟨w.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ hsp
      rw [Finset.prod_eq_zero (Finset.mem_univ sp) (by simp [hzero]), zero_mul]
    · exfalso
      let ePair : Fin R × Fin 2 ≃ Fin (2 * R) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
          invFun := fun sp => (⟨sp.1 / 2, by omega⟩, ⟨sp.1 % 2, by omega⟩)
          left_inv := fun ⟨r, b⟩ => Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
          right_inv := fun sp => Fin.ext (by dsimp; omega) }
      have hE'_eq : E' = ∑ r : Fin R,
          ((∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
           (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1))) := by
        trans (∑ sp : Fin (2 * R), ∑ i ∈ F.1 sp, (2 * i + 1))
        · exact F.2.symm
        · rw [← Fintype.sum_equiv ePair _ _ fun _ => rfl, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => by rw [Fin.sum_univ_two]; rfl
      have hmod : ∀ (s : Finset (Fin R)) (f : Fin R → ℕ),
          (∀ r ∈ s, f r % 2 = 0) → (∑ r ∈ s, f r) % 2 = 0 := by
        intro s f hf; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have h1 := hf a (Finset.mem_insert_self _ _)
          have h2 := ih fun r hr => hf r (Finset.mem_insert_of_mem hr)
          omega
      have hev : E' % 2 = 0 := by
        rw [hE'_eq]; exact hmod Finset.univ _ fun r _ => by have := htw r; omega
      omega
  · rfl

private lemma neg_coeff_mul_powExpand_mul {K : Type} [Field K]
    (P : ℕ) (hP : 0 < P) (M_nat : ℕ) (H_u S_A S_B : PowerSeries K) :
    - PowerSeries.coeff M_nat (H_u * (powExpand P hP S_A * S_B)) =
    ∑ kA : Fin (M_nat / P + 1), ∑ kB : Fin (M_nat + 1),
      if P * kA.1 + kB.1 ≤ M_nat then
        (- PowerSeries.coeff (M_nat - (P * kA.1 + kB.1)) H_u) *
        PowerSeries.coeff kA.1 S_A * PowerSeries.coeff kB.1 S_B
      else 0 := by
  rw [PowerSeries.coeff_mul, ← Finset.sum_neg_distrib]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun d K_tot =>
    -(PowerSeries.coeff d H_u * PowerSeries.coeff K_tot (powExpand P hP S_A * S_B)))]
  have hdirect :
      (∑ d ∈ Finset.range (M_nat + 1),
        -(PowerSeries.coeff d H_u * PowerSeries.coeff (M_nat - d) (powExpand P hP S_A * S_B))) =
      ∑ K_tot ∈ Finset.range (M_nat + 1),
        (- PowerSeries.coeff (M_nat - K_tot) H_u) *
          PowerSeries.coeff K_tot (powExpand P hP S_A * S_B) := by
    rw [← Finset.sum_range_reflect (fun d =>
      -(PowerSeries.coeff d H_u * PowerSeries.coeff (M_nat - d) (powExpand P hP S_A * S_B))) (M_nat + 1)]
    refine Finset.sum_congr rfl fun K_tot hK => ?_
    have hK_le : K_tot ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
    have h1 : M_nat + 1 - 1 - K_tot = M_nat - K_tot := by omega
    have h2 : M_nat - (M_nat - K_tot) = K_tot := by omega
    rw [h1, h2]; ring
  rw [hdirect]
  have hinner : ∀ K_tot ∈ Finset.range (M_nat + 1),
      (- PowerSeries.coeff (M_nat - K_tot) H_u) *
        PowerSeries.coeff K_tot (powExpand P hP S_A * S_B) =
      ∑ kA : Fin (M_nat / P + 1), ∑ kB : Fin (M_nat + 1),
        if P * kA.1 + kB.1 = K_tot then
          (- PowerSeries.coeff (M_nat - K_tot) H_u) *
          PowerSeries.coeff kA.1 S_A * PowerSeries.coeff kB.1 S_B
        else 0 := by
    intro K_tot hK
    have hK_le : K_tot ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      (- PowerSeries.coeff (M_nat - K_tot) H_u) *
        (PowerSeries.coeff a (powExpand P hP S_A) * PowerSeries.coeff b S_B))]
    simp_rw [coeff_powExpand]
    have hRHS_kA :
        (∑ kA : Fin (M_nat / P + 1), ∑ kB : Fin (M_nat + 1),
          if P * kA.1 + kB.1 = K_tot then
            (- PowerSeries.coeff (M_nat - K_tot) H_u) *
            PowerSeries.coeff kA.1 S_A * PowerSeries.coeff kB.1 S_B
          else 0) =
        ∑ kA : Fin (M_nat / P + 1),
          if P * kA.1 ≤ K_tot then
            (- PowerSeries.coeff (M_nat - K_tot) H_u) *
            PowerSeries.coeff kA.1 S_A * PowerSeries.coeff (K_tot - P * kA.1) S_B
          else 0 := by
      refine Finset.sum_congr rfl fun kA _ => ?_
      by_cases hle : P * kA.1 ≤ K_tot
      · rw [if_pos hle, Finset.sum_eq_single (⟨K_tot - P * kA.1, by omega⟩ : Fin (M_nat + 1))]
        · rw [if_pos (by dsimp; omega)]
        · intro kB _ hne; rw [if_neg (fun h => hne (Fin.ext (by dsimp; omega)))]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · rw [if_neg hle]
        exact Finset.sum_eq_zero fun kB _ => if_neg (by omega)
    rw [hRHS_kA]
    let fMul : Fin (M_nat / P + 1) → ℕ := fun kA => P * kA.1
    have hfMul_inj : Function.Injective fMul := fun x y h =>
      Fin.ext (Nat.eq_of_mul_eq_mul_left hP h)
    let filtA : Finset (Fin (M_nat / P + 1)) := Finset.univ.filter fun kA => P * kA.1 ≤ K_tot
    have hsub : filtA.image fMul ⊆ Finset.range (K_tot + 1) := by
      intro a ha
      obtain ⟨kA, hkA, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hkA).2)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => hfMul_inj h)]
      rw [← Finset.sum_subset (Finset.subset_univ filtA)]
      · refine Finset.sum_congr rfl fun kA hkA => ?_
        have hle : P * kA.1 ≤ K_tot := (Finset.mem_filter.mp hkA).2
        rw [if_pos hle, if_pos (dvd_mul_right P kA.1), Nat.mul_div_cancel_left _ hP]
        ring
      · intro kA _ hnot
        have hgt : ¬ P * kA.1 ≤ K_tot := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [if_neg hgt]
    · intro a ha hnot
      have ha_le : a ≤ K_tot := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hd : P ∣ a
      · exfalso; apply hnot
        obtain ⟨q, rfl⟩ := hd
        have hq_le : q ≤ M_nat / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; omega)
        exact Finset.mem_image.mpr ⟨⟨q, Nat.lt_succ_of_le hq_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_le⟩, rfl⟩
      · rw [if_neg hd, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun kA _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun kB _ => ?_
  by_cases hle : P * kA.1 + kB.1 ≤ M_nat
  · rw [if_pos hle, Finset.sum_eq_single (P * kA.1 + kB.1)]
    · rw [if_pos rfl]
    · intro K_tot _ hne; rw [if_neg (Ne.symm hne)]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  · rw [if_neg hle]
    exact Finset.sum_eq_zero fun K_tot hK => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
      rw [if_neg (by omega)]

private lemma part3c_reindex_u {K : Type} [Field K]
    (P : ℕ) (hP : 0 < P) (m : ℕ) (ζP ζ : Fin m → K)
    (R R' : ℕ) (E_A : Fin m → ℕ) (M_A : ℕ) (E_B : Fin m → ℕ) (M_B : ℕ)
    (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u)) (w_A : StrictPartPow (2 * R) M_A)
    (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u)) (w_B : StrictPartPow (2 * R') M_B)
    (u : Fin m) (J_max_u : ℤ) (H_u S_A S_B : PowerSeries K)
    (π_A_u δ_A_u π_B_u δ_B_u M_nat : ℕ)
    (hδA_def : δ_A_u = ∑ sp : Fin (2 * R),
      ((∑ i ∈ (I_A u).1 sp, (2 * i + 1)) + (∑ i ∈ w_A.1 sp, (2 * i + 1))) % 2)
    (hδB_def : δ_B_u = ∑ sp' : Fin (2 * R'),
      ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2)
    (hPA1 : 2 * π_A_u + δ_A_u = E_A u + M_A) (hδA_ev : δ_A_u % 2 = 0)
    (hPB1 : 2 * π_B_u + δ_B_u = E_B u + M_B) (hδB_ev : δ_B_u % 2 = 0)
    (hM_eq : (M_nat : ℤ) = (P * π_A_u + π_B_u : ℤ) + J_max_u)
    (hSA : ∀ k : ℕ, PowerSeries.coeff k S_A =
      ∑ F : StrictPartPow (2 * R) (2 * k + δ_A_u),
        if ∀ r : Fin R,
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp : Fin (2 * R),
            (Classical.choose cauchy_cluster_fusion (∑ i ∈ F.1 sp, (2 * i + 1))
              (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
              ⟨(I_A u).1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry ζP)
              (cauchyVerts
                (m := fun w => if w = u then ∑ i ∈ F.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = u then ⟨F.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))
        else 0)
    (hSB : ∀ k : ℕ, PowerSeries.coeff k S_B =
      ∑ F : StrictPartPow (2 * R') (2 * k + δ_B_u),
        if ∀ r : Fin R',
            (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
          (∏ sp' : Fin (2 * R'),
            (Classical.choose cauchy_cluster_fusion (∑ i ∈ F.1 sp', (2 * i + 1))
              (∑ i ∈ w_B.1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
              ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F.1 sp', rfl⟩ : K)) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry ζ)
              (cauchyVerts
                (m := fun w => if w = u then ∑ i ∈ F.1 sp', (2 * i + 1)
                  else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                (fun w => if hw : w = u then ⟨F.1 sp', by simp [hw]⟩
                  else ⟨(I_B w).1 sp', by simp [hw]⟩)))
        else 0) :
    (∑ kA : Fin (M_nat / P + 1), ∑ kB : Fin (M_nat + 1),
      if P * kA.1 + kB.1 ≤ M_nat then
        (- PowerSeries.coeff (M_nat - (P * kA.1 + kB.1)) H_u) *
        PowerSeries.coeff kA.1 S_A * PowerSeries.coeff kB.1 S_B
      else 0) =
    let B_cap : ℕ := Int.toNat ((P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max_u)
    ∑ E'_A : Fin (B_cap / P + 1),
      ∑ E'_B : Fin (B_cap + 1),
        if (P * E'_A.1 + E'_B.1 : ℤ) ≤
              (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
           (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + M_A) + E_B u + M_B) % 2 then
          (- PowerSeries.coeff (Int.toNat (J_max_u - (((P * E'_A.1 + E'_B.1 : ℤ) -
            (P * (E_A u + M_A) + E_B u + M_B : ℤ)) / 2))) H_u) *
          (∑ F_A : StrictPartPow (2 * R) E'_A.1,
            if ∀ r : Fin R,
                (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp : Fin (2 * R),
                (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_A.1 sp, (2 * i + 1))
                  (∑ i ∈ w_A.1 sp, (2 * i + 1)) (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                  ⟨(I_A u).1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
              (∏ sp : Fin (2 * R),
                pfaffianList (cauchyPairEntry ζP)
                  (cauchyVerts
                    (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                      else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                    (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                      else ⟨(I_A w).1 sp, by simp [hw]⟩)))
            else 0) *
          (∑ F_B : StrictPartPow (2 * R') E'_B.1,
            if ∀ r : Fin R',
                (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
              (∏ sp' : Fin (2 * R'),
                (Classical.choose cauchy_cluster_fusion (∑ i ∈ F_B.1 sp', (2 * i + 1))
                  (∑ i ∈ w_B.1 sp', (2 * i + 1)) (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                  ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
              (∏ sp' : Fin (2 * R'),
                pfaffianList (cauchyPairEntry ζ)
                  (cauchyVerts
                    (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                      else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                    (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                      else ⟨(I_B w).1 sp', by simp [hw]⟩)))
            else 0)
        else 0 := by
  have hE_nat : (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max_u =
      2 * (M_nat : ℤ) + (P * δ_A_u + δ_B_u : ℤ) := by
    have h1' : (E_A u + M_A : ℤ) = 2 * (π_A_u : ℤ) + (δ_A_u : ℤ) := by exact_mod_cast hPA1.symm
    have h2' : (E_B u + M_B : ℤ) = 2 * (π_B_u : ℤ) + (δ_B_u : ℤ) := by exact_mod_cast hPB1.symm
    have hs : (P * (E_A u + M_A) + E_B u + M_B : ℤ) =
        (P : ℤ) * (E_A u + M_A : ℤ) + (E_B u + M_B : ℤ) := by ring
    rw [hs, h1', h2', hM_eq]; ring
  let B_cap : ℕ := Int.toNat ((P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max_u)
  have hBcap_eq : B_cap = 2 * M_nat + P * δ_A_u + δ_B_u := by
    have : (B_cap : ℤ) = (2 * M_nat + P * δ_A_u + δ_B_u : ℕ) := by
      dsimp only [B_cap]
      rw [hE_nat, Int.toNat_of_nonneg (by positivity)]
      push_cast; ring
    exact_mod_cast this
  let embA : Fin (M_nat / P + 1) → Fin (B_cap / P + 1) := fun kA =>
    ⟨2 * kA.1 + δ_A_u, by
      have h1 : P * (2 * kA.1 + δ_A_u) ≤ B_cap := by
        have hk : P * kA.1 ≤ M_nat := by
          have := Nat.lt_succ_iff.mp kA.2
          calc P * kA.1 ≤ P * (M_nat / P) := Nat.mul_le_mul_left P this
            _ ≤ M_nat := Nat.mul_div_le M_nat P
        rw [hBcap_eq]; nlinarith
      have h2 : 2 * kA.1 + δ_A_u ≤ B_cap / P := (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact h1)
      omega⟩
  let embB : Fin (M_nat + 1) → Fin (B_cap + 1) := fun kB =>
    ⟨2 * kB.1 + δ_B_u, by have := kB.2; rw [hBcap_eq]; omega⟩
  have hembA_inj : Function.Injective embA := fun x y h => by
    have := congrArg Fin.val h; dsimp only [embA] at this; exact Fin.ext (by omega)
  have hembB_inj : Function.Injective embB := fun x y h => by
    have := congrArg Fin.val h; dsimp only [embB] at this; exact Fin.ext (by omega)
  have hEA_ev : (E_A u + M_A) % 2 = 0 := by omega
  have hEB_ev : (E_B u + M_B) % 2 = 0 := by omega
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embA))]
  · rw [Finset.sum_image (fun _ _ _ _ h => hembA_inj h)]
    refine Finset.sum_congr rfl fun kA _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embB))]
    · rw [Finset.sum_image (fun _ _ _ _ h => hembB_inj h)]
      refine Finset.sum_congr rfl fun kB _ => ?_
      have hcond_iff :
          ((P * (embA kA).1 + (embB kB).1 : ℤ) ≤
              (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max_u ∧
           (P * (embA kA).1 + (embB kB).1) % 2 = (P * (E_A u + M_A) + E_B u + M_B) % 2) ↔
          P * kA.1 + kB.1 ≤ M_nat := by
        dsimp only [embA, embB]
        have hlin' : (P : ℤ) * ((2 * kA.1 + δ_A_u : ℕ) : ℤ) + ((2 * kB.1 + δ_B_u : ℕ) : ℤ) =
            2 * ((P * kA.1 + kB.1 : ℕ) : ℤ) + (P * δ_A_u + δ_B_u : ℤ) := by
          push_cast; ring
        constructor
        · intro ⟨hle, _⟩
          have hle' := le_trans hle (le_of_eq hE_nat)
          rw [hlin'] at hle'; omega
        · intro hle
          refine ⟨by rw [hlin', hE_nat]; omega, ?_⟩
          have h1 : (P * (2 * kA.1 + δ_A_u) + (2 * kB.1 + δ_B_u)) % 2 = 0 := by
            have ha : (2 * kA.1 + δ_A_u) % 2 = 0 := by omega
            have hPa : (P * (2 * kA.1 + δ_A_u)) % 2 = 0 := by rw [Nat.mul_mod, ha, mul_zero, Nat.zero_mod]
            omega
          have h2 : (P * (E_A u + M_A) + E_B u + M_B) % 2 = 0 := by
            have hPa : (P * (E_A u + M_A)) % 2 = 0 := by rw [Nat.mul_mod, hEA_ev, mul_zero, Nat.zero_mod]
            omega
          omega
      by_cases hle : P * kA.1 + kB.1 ≤ M_nat
      · rw [if_pos (hcond_iff.mpr hle), if_pos hle]
        have hJ_idx : Int.toNat (J_max_u - (((P * (embA kA).1 + (embB kB).1 : ℤ) -
            (P * (E_A u + M_A) + E_B u + M_B : ℤ)) / 2)) = M_nat - (P * kA.1 + kB.1) := by
          dsimp only [embA, embB]
          have hdiff' : (P : ℤ) * ((2 * kA.1 + δ_A_u : ℕ) : ℤ) + ((2 * kB.1 + δ_B_u : ℕ) : ℤ) -
              (P * (E_A u + M_A) + E_B u + M_B : ℤ) =
              2 * ((P * kA.1 + kB.1 : ℤ) - (P * π_A_u + π_B_u : ℤ)) := by
            have h1' : (E_A u + M_A : ℤ) = 2 * (π_A_u : ℤ) + (δ_A_u : ℤ) := by exact_mod_cast hPA1.symm
            have h2' : (E_B u + M_B : ℤ) = 2 * (π_B_u : ℤ) + (δ_B_u : ℤ) := by exact_mod_cast hPB1.symm
            have hs : (P * (E_A u + M_A) + E_B u + M_B : ℤ) =
                (P : ℤ) * (E_A u + M_A : ℤ) + (E_B u + M_B : ℤ) := by ring
            rw [hs, h1', h2']; push_cast; ring
          rw [hdiff', Int.mul_ediv_cancel_left _ (by norm_num)]
          have hsub : J_max_u - ((P * kA.1 + kB.1 : ℤ) - (P * π_A_u + π_B_u : ℤ)) =
              ((M_nat - (P * kA.1 + kB.1) : ℕ) : ℤ) := by omega
          rw [hsub]; exact Int.toNat_natCast _
        rw [hJ_idx, hSA kA.1, hSB kB.1]
      · rw [if_neg (mt hcond_iff.mp hle), if_neg hle]
    · intro E'_B _ hnot
      split_ifs with hcond
      · have hbad : E'_B.1 < δ_B_u ∨ E'_B.1 % 2 = 1 := by
          by_contra hok; push Not at hok
          have hEA_ge : δ_A_u ≤ (embA kA).1 := by dsimp only [embA]; omega
          have hP_ge : P * δ_A_u ≤ P * (embA kA).1 := Nat.mul_le_mul_left P hEA_ge
          have hle : (P * (embA kA).1 + E'_B.1 : ℤ) ≤ 2 * (M_nat : ℤ) + (P * δ_A_u + δ_B_u : ℤ) :=
            le_trans hcond.1 (le_of_eq hE_nat)
          have hlt' : (E'_B.1 - δ_B_u) / 2 < M_nat + 1 := by omega
          apply hnot
          exact Finset.mem_image.mpr ⟨⟨(E'_B.1 - δ_B_u) / 2, hlt'⟩, Finset.mem_univ _,
            Fin.ext (by dsimp only [embB]; omega)⟩
        have hbad' : E'_B.1 < (∑ sp' : Fin (2 * R'),
            ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2) ∨
            E'_B.1 % 2 = 1 := by rwa [← hδB_def]
        rw [twin_sum_zero_of_lt_or_odd ζ E_B M_B I_B w_B u E'_B.1 hbad', mul_zero]
      · rfl
  · intro E'_A _ hnot
    refine Finset.sum_eq_zero fun E'_B _ => ?_
    split_ifs with hcond
    · have hbad : E'_A.1 < δ_A_u ∨ E'_A.1 % 2 = 1 ∨ E'_B.1 < δ_B_u := by
        by_contra hok; push Not at hok
        have hle : (P * E'_A.1 + E'_B.1 : ℤ) ≤ 2 * (M_nat : ℤ) + (P * δ_A_u + δ_B_u : ℤ) :=
          le_trans hcond.1 (le_of_eq hE_nat)
        have hP_le : P * ((E'_A.1 - δ_A_u) / 2) ≤ M_nat := by
          have h1 : 2 * ((E'_A.1 - δ_A_u) / 2) + δ_A_u = E'_A.1 := by omega
          have h2 : P * E'_A.1 = 2 * (P * ((E'_A.1 - δ_A_u) / 2)) + P * δ_A_u :=
            calc P * E'_A.1 = P * (2 * ((E'_A.1 - δ_A_u) / 2) + δ_A_u) := congrArg (P * ·) h1.symm
              _ = 2 * (P * ((E'_A.1 - δ_A_u) / 2)) + P * δ_A_u := by ring
          omega
        have hlt : (E'_A.1 - δ_A_u) / 2 < M_nat / P + 1 := by
          have hdiv : (E'_A.1 - δ_A_u) / 2 ≤ M_nat / P :=
            (Nat.le_div_iff_mul_le hP).mpr (by rw [mul_comm]; exact hP_le)
          omega
        apply hnot
        exact Finset.mem_image.mpr ⟨⟨(E'_A.1 - δ_A_u) / 2, hlt⟩, Finset.mem_univ _,
          Fin.ext (by dsimp only [embA]; omega)⟩
      rcases hbad with hA | hA | hB
      · have hA' : E'_A.1 < (∑ sp : Fin (2 * R),
            ((∑ i ∈ (I_A u).1 sp, (2 * i + 1)) + (∑ i ∈ w_A.1 sp, (2 * i + 1))) % 2) ∨
            E'_A.1 % 2 = 1 := Or.inl (by rwa [← hδA_def])
        rw [twin_sum_zero_of_lt_or_odd ζP E_A M_A I_A w_A u E'_A.1 hA', mul_zero, zero_mul]
      · rw [twin_sum_zero_of_lt_or_odd ζP E_A M_A I_A w_A u E'_A.1 (Or.inr hA), mul_zero, zero_mul]
      · have hB' : E'_B.1 < (∑ sp' : Fin (2 * R'),
            ((∑ i ∈ (I_B u).1 sp', (2 * i + 1)) + (∑ i ∈ w_B.1 sp', (2 * i + 1))) % 2) ∨
            E'_B.1 % 2 = 1 := Or.inl (by rwa [← hδB_def])
        rw [twin_sum_zero_of_lt_or_odd ζ E_B M_B I_B w_B u E'_B.1 hB', mul_zero]
    · rfl

private lemma part3c_direct_move (p : ℕ) [Fact (Nat.Prime p)]
    (K : Type) [Field K] [Algebra (ZMod p) K]
    (e_P m : ℕ) (ζ : Fin m → K) (hζ : Function.Injective ζ)
    (ζ_v : K) (hζv : ∀ u : Fin m, ζ u ≠ ζ_v)
    (o_c : Fin m) (seams : Finset (Fin m)) (ho : o_c ∉ seams)
    (L_cut : ℕ) (hL : 1 ≤ L_cut) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let P : ℕ := p ^ e_P
    let J_max : Fin m → ℤ := fun u =>
      if u = o_c then (seams.card * (L_cut - 1) : ℤ)
      else if u ∈ seams then -(L_cut : ℤ) else -1
    ∃ w_res : Fin m → ℤ → K,
      ∀ (R R' : ℕ) (E_A : Fin m → ℕ) (M_A : ℕ) (E_B : Fin m → ℕ) (M_B : ℕ)
        (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
        (w_A : StrictPartPow (2 * R) M_A)
        (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u))
        (w_B : StrictPartPow (2 * R') M_B),
        (∀ (u : Fin m) (r : Fin R),
          (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R,
          (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ (u : Fin m) (r : Fin R'),
          (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R',
          (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∏ sp : Fin (2 * R),
          pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
            (cauchyVerts
              (m := fun w => Fin.lastCases (∑ i ∈ w_A.1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w)
              (fun w => Fin.lastCases
                (motive := fun w => StrictPart (Fin.lastCases
                  (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w))
                ⟨w_A.1 sp, by simp⟩ (fun u => ⟨(I_A u).1 sp, by simp⟩) w))) *
        (∏ sp' : Fin (2 * R'),
          pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
            (cauchyVerts
              (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
                (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
              (fun w => Fin.lastCases
                (motive := fun w => StrictPart (Fin.lastCases
                  (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
                ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) =
        ∑ u : Fin m,
          let B_cap : ℕ := Int.toNat ((P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u)
          ∑ E'_A : Fin (B_cap / P + 1),
            ∑ E'_B : Fin (B_cap + 1),
              if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                    (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u ∧
                 (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + M_A) + E_B u + M_B) % 2 then
                w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                  (P * (E_A u + M_A) + E_B u + M_B : ℤ)) / 2) *
                (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                  if ∀ r : Fin R,
                      (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp : Fin (2 * R),
                      (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                        (∑ i ∈ w_A.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                        ⟨(I_A u).1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin (2 * R),
                      pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                            else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                  else 0) *
                (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                  if ∀ r : Fin R',
                      (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp' : Fin (2 * R'),
                      (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                        (∑ i ∈ w_B.1 sp', (2 * i + 1))
                        (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                        ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                    (∏ sp' : Fin (2 * R'),
                      pfaffianList (cauchyPairEntry ζ)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                            else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                            else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                  else 0)
              else 0 := by
  intro twoPt P J_max
  have hP : 0 < P := pow_pos (Fact.out : Nat.Prime p).pos e_P
  have : CharP K p := charP_of_algebra_zmod p K
  let N_o : ℕ := seams.card * (L_cut - 1) + 1
  let numH : Polynomial K := ∏ s ∈ seams, (Polynomial.X - Polynomial.C (ζ s)) ^ (L_cut - 1)
  have hnumH_mon : numH.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ =>
    (Polynomial.monic_X_sub_C (ζ s)).pow _
  have hnumH_deg : numH.natDegree = seams.card * (L_cut - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C (ζ s)).pow _]
    calc ∑ s ∈ seams, ((Polynomial.X - Polynomial.C (ζ s) : Polynomial K) ^ (L_cut - 1)).natDegree
        = ∑ _s ∈ seams, (L_cut - 1) := Finset.sum_congr rfl fun s _ => by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = seams.card * (L_cut - 1) := by simp
  have hnumH_ev_ne : numH.eval ζ_v ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr (hζv s).symm)
  have hden_oc_ne : (ζ_v - ζ o_c) ^ N_o ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hζv o_c).symm)
  let c_H : K := numH.eval ζ_v / (ζ_v - ζ o_c) ^ N_o
  have hcH_ne : c_H ≠ 0 := div_ne_zero hnumH_ev_ne hden_oc_ne
  -- Local denominator polynomial `denH_u u` (unit at `0`) for each `u : Fin m`
  let denH_u : Fin m → Polynomial K := fun u =>
    if u = o_c then (Polynomial.X + Polynomial.C (ζ u - ζ_v))
    else (Polynomial.X + Polynomial.C (ζ u - ζ_v)) * (Polynomial.X + Polynomial.C (ζ u - ζ o_c)) ^ N_o
  have hdenH_ne0 : ∀ u : Fin m, (denH_u u).eval 0 ≠ 0 := fun u => by
    dsimp only [denH_u]
    split_ifs with hoc
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact sub_ne_zero.mpr (hζv u)
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (hζv u)) (pow_ne_zero _ (sub_ne_zero.mpr fun h => hoc (hζ h)))
  choose invDenH hinvDenH using fun u => powerSeries_unit_inv (denH_u u) (hdenH_ne0 u)
  -- Local numerator polynomial `numH_loc u` (after factoring out `X^(L_cut - 1)` when `u ∈ seams`)
  let numH_loc : Fin m → Polynomial K := fun u =>
    if u ∈ seams then
      ∏ s ∈ seams.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ s)) ^ (L_cut - 1)
    else numH.comp (Polynomial.X + Polynomial.C (ζ u))
  have hnumH_comp : ∀ u : Fin m,
      numH.comp (Polynomial.X + Polynomial.C (ζ u)) =
        (if u ∈ seams then Polynomial.X ^ (L_cut - 1) else 1) * numH_loc u := fun u => by
    dsimp only [numH_loc]
    by_cases hus : u ∈ seams
    · rw [if_pos hus, if_pos hus]
      dsimp only [numH]
      rw [Polynomial.prod_comp, ← Finset.mul_prod_erase _ _ hus]
      congr 1
      · rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
        simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        congr 1; ring
    · rw [if_neg hus, if_neg hus, one_mul]
  let H_loc : Fin m → PowerSeries K := fun u =>
    PowerSeries.C c_H⁻¹ * (numH_loc u : PowerSeries K) * invDenH u
  let w_res : Fin m → ℤ → K := fun u J => - PowerSeries.coeff (Int.toNat (J_max u - J)) (H_loc u)
  refine ⟨w_res, ?_⟩
  intro R R' E_A M_A E_B M_B I_A w_A I_B w_B hIA_tw hwA_tw hIB_tw hwB_tw
  -- Sphere A & Sphere B polynomial clearing + twin-paired Laurent expansions
  let ζP : Fin m → K := fun u => (ζ u) ^ P
  have hζP : Function.Injective ζP := by
    have hcomp : ζP = frobPowHom K p e_P ∘ ζ := funext fun u => (frobPowHom_apply p e_P (ζ u)).symm
    rw [hcomp]
    exact (frobPowHom K p e_P).injective.comp hζ
  obtain ⟨P_A, hPA_deg, hPA_par, hPA_ev, hPA_coeff⟩ :=
    twin_paired_product_laurent_at ζP hζP E_A M_A I_A w_A hIA_tw hwA_tw
  obtain ⟨P_B, hPB_deg, hPB_par, hPB_ev, hPB_coeff⟩ :=
    twin_paired_product_laurent_at ζ hζ E_B M_B I_B w_B hIB_tw hwB_tw
  let eA_sp : Fin (2 * R) → Fin m → ℕ := fun sp u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)
  let gA_sp : Fin (2 * R) → ℕ := fun sp => ∑ i ∈ w_A.1 sp, (2 * i + 1)
  let π_A : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (eA_sp sp u + gA_sp sp) / 2
  let δ_A : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (eA_sp sp u + gA_sp sp) % 2
  let eB_sp : Fin (2 * R') → Fin m → ℕ := fun sp' u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)
  let gB_sp : Fin (2 * R') → ℕ := fun sp' => ∑ i ∈ w_B.1 sp', (2 * i + 1)
  let π_B : Fin m → ℕ := fun u => ∑ sp' : Fin (2 * R'), (eB_sp sp' u + gB_sp sp') / 2
  let δ_B : Fin m → ℕ := fun u => ∑ sp' : Fin (2 * R'), (eB_sp sp' u + gB_sp sp') % 2
  -- Setup `residue_sum_eq_zero` on `a := Fin.snoc ζ ζ_v`
  let a_pts : Fin (m + 1) → K := Fin.snoc ζ ζ_v
  have ha_inj : Function.Injective a_pts := by
    intro x y hxy
    cases x using Fin.lastCases with
    | last =>
      cases y using Fin.lastCases with
      | last => rfl
      | cast u => simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc] at hxy; exact (hζv u hxy.symm).elim
    | cast u =>
      cases y using Fin.lastCases with
      | last => simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc] at hxy; exact (hζv u hxy).elim
      | cast v => simp only [a_pts, Fin.snoc_castSucc] at hxy; rw [hζ hxy]
  let π_all : Fin (m + 1) → ℕ :=
    Fin.lastCases 1 (fun u => P * π_A u + π_B u + if u = o_c then N_o else 0)
  let P_tot : Polynomial K := Polynomial.C c_H⁻¹ * numH * P_A.comp (Polynomial.X ^ P) * P_B
  have hπ_sum : ∑ i : Fin (m + 1), π_all i = 1 + N_o + P * (∑ u : Fin m, π_A u) + ∑ u : Fin m, π_B u := by
    rw [Fin.sum_univ_castSucc]
    simp only [π_all, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hoc_sum : ∑ u : Fin m, (if u = o_c then N_o else 0) = N_o := by simp
    rw [hoc_sum]; ring
  have hPtot_deg : P_tot = 0 ∨ P_tot.natDegree + 2 ≤ ∑ i : Fin (m + 1), π_all i := by
    by_cases h0 : P_tot = 0
    · exact Or.inl h0
    · right
      have hPA_ne : P_A ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have hPB_ne : P_B ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have hPA_d : P_A.natDegree ≤ ∑ u : Fin m, π_A u := hPA_deg.resolve_left hPA_ne
      have hPB_d : P_B.natDegree ≤ ∑ u : Fin m, π_B u := hPB_deg.resolve_left hPB_ne
      have hcomp_d : (P_A.comp (Polynomial.X ^ P)).natDegree ≤ P * ∑ u : Fin m, π_A u := by
        have h1 := Polynomial.natDegree_comp_le (p := P_A) (q := Polynomial.X ^ P)
        rw [Polynomial.natDegree_X_pow] at h1
        calc (P_A.comp (Polynomial.X ^ P)).natDegree ≤ P_A.natDegree * P := h1
          _ = P * P_A.natDegree := mul_comm _ _
          _ ≤ P * ∑ u : Fin m, π_A u := Nat.mul_le_mul_left P hPA_d
      have h1 := Polynomial.natDegree_mul_le (p := Polynomial.C c_H⁻¹ * numH * P_A.comp (Polynomial.X ^ P)) (q := P_B)
      have h2 := Polynomial.natDegree_mul_le (p := Polynomial.C c_H⁻¹ * numH) (q := P_A.comp (Polynomial.X ^ P))
      have h3 := Polynomial.natDegree_C_mul_le c_H⁻¹ numH
      dsimp only [P_tot, N_o] at h1 hπ_sum ⊢
      omega
  -- Construct `invD_all i` for each `i : Fin (m + 1)`
  have hD_ne0 : ∀ i : Fin (m + 1),
      (∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (a_pts i - a_pts j)) ^ (π_all j) :
        Polynomial K).eval 0 ≠ 0 := fun i => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hj).symm (ha_inj h))
  choose invD_all hinvD_all using fun i => powerSeries_unit_inv _ (hD_ne0 i)
  have hres0 := residue_sum_eq_zero a_pts ha_inj π_all P_tot hPtot_deg invD_all hinvD_all
  rw [Fin.sum_univ_castSucc] at hres0
  -- Identify the `Fin.last m` term with `LHS`!
  have hlast_eq :
      (if π_all (Fin.last m) = 0 then (0 : K)
       else PowerSeries.coeff (π_all (Fin.last m) - 1)
         (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts (Fin.last m))) : Polynomial K) : PowerSeries K) *
           invD_all (Fin.last m))) =
      (∏ sp : Fin (2 * R),
        pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ w_A.1 sp, (2 * i + 1))
              (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ w_A.1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w))
              ⟨w_A.1 sp, by simp⟩ (fun u => ⟨(I_A u).1 sp, by simp⟩) w))) *
      (∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
              (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ w_B.1 sp', (2 * i + 1))
                (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
              ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) := by
    have hπ_last : π_all (Fin.last m) = 1 := by simp [π_all]
    have ha_last : a_pts (Fin.last m) = ζ_v := by simp [a_pts]
    rw [hπ_last, if_neg one_ne_zero, Nat.sub_self, ha_last, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    have hinv0 : (PowerSeries.constantCoeff) (invD_all (Fin.last m)) =
        ((∏ j ∈ Finset.univ.erase (Fin.last m),
          (Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts j)) ^ (π_all j) :
            Polynomial K).eval 0)⁻¹ := by
      have h1 := congrArg PowerSeries.constantCoeff (hinvD_all (Fin.last m))
      rw [map_mul, map_one, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [hinv0]
    -- Compute `D_last.eval 0`
    have her_last : Finset.univ.erase (Fin.last m) = Finset.univ.image Fin.castSucc := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      cases x using Fin.lastCases with
      | last => simp
      | cast u => exact ⟨fun _ => ⟨u, rfl⟩, fun _ => (Fin.castSucc_lt_last u).ne⟩
    have hD_last_val :
        (∏ j ∈ Finset.univ.erase (Fin.last m),
          (Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts j)) ^ (π_all j) :
            Polynomial K).eval 0 =
        (ζ_v - ζ o_c) ^ N_o *
        (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ (π_A u)) *
        (∏ u : Fin m, (ζ_v - ζ u) ^ (π_B u)) := by
      rw [her_last, Polynomial.eval_prod, Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
      have hterm : ∀ u : Fin m,
          ((Polynomial.X + Polynomial.C (a_pts (Fin.last m) - a_pts u.castSucc)) ^ (π_all u.castSucc) :
            Polynomial K).eval 0 =
          ((ζ_v - ζ u) ^ (if u = o_c then N_o else 0)) *
          ((ζ_v ^ P - ζP u) ^ (π_A u)) *
          ((ζ_v - ζ u) ^ (π_B u)) := fun u => by
        simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
          zero_add, a_pts, Fin.snoc_last, Fin.snoc_castSucc, π_all, Fin.lastCases_castSucc]
        rw [pow_add, pow_add, pow_mul]
        have hfrob : (ζ_v - ζ u) ^ P = ζ_v ^ P - ζP u := by
          have h := map_sub (frobPowHom K p e_P) ζ_v (ζ u)
          simpa only [frobPowHom_apply] using h
        rw [hfrob]; ring
      simp_rw [hterm, Finset.prod_mul_distrib]
      congr 2
      rw [Finset.prod_eq_single o_c]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    rw [hD_last_val]
    have hPA_ev' := hPA_ev (ζ_v ^ P) (fun u => by
      have h := (frobPowHom K p e_P).injective.ne (hζv u)
      simpa only [frobPowHom_apply] using h)
    have hPB_ev' := hPB_ev ζ_v hζv
    have hPtot_ev : P_tot.eval ζ_v =
        c_H⁻¹ * numH.eval ζ_v * P_A.eval (ζ_v ^ P) * P_B.eval ζ_v := by
      dsimp only [P_tot]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_pow,
        Polynomial.eval_X]
    rw [hPtot_ev, hPA_ev', hPB_ev']
    have hA_ne : (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ (π_A u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (sub_ne_zero.mpr (by
        have h := (frobPowHom K p e_P).injective.ne (hζv u).symm
        simpa only [frobPowHom_apply] using h))
    have hB_ne : (∏ u : Fin m, (ζ_v - ζ u) ^ (π_B u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ => pow_ne_zero _ (sub_ne_zero.mpr (hζv u).symm)
    have hcancel_cH : c_H⁻¹ * numH.eval ζ_v * ((ζ_v - ζ o_c) ^ N_o)⁻¹ = 1 := by
      dsimp only [c_H]
      field_simp [hnumH_ev_ne, hden_oc_ne]
    rw [mul_inv, mul_inv]
    calc _ = (c_H⁻¹ * numH.eval ζ_v * ((ζ_v - ζ o_c) ^ N_o)⁻¹) *
            ((∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_A u) * (∏ u : Fin m, (ζ_v ^ P - ζP u) ^ π_A u)⁻¹) *
            ((∏ u : Fin m, (ζ_v - ζ u) ^ π_B u) * (∏ u : Fin m, (ζ_v - ζ u) ^ π_B u)⁻¹) *
            ((∏ sp : Fin (2 * R), pfaffianList (cauchyPairEntry (Fin.snoc ζP (ζ_v ^ P))) _) *
             (∏ sp' : Fin (2 * R'), pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v)) _)) := by ring
      _ = _ := by
            rw [hcancel_cH, mul_inv_cancel₀ hA_ne, mul_inv_cancel₀ hB_ne, one_mul, one_mul, one_mul]
  -- From `hres0`, `LHS = ∑ u : Fin m, - (Res at Fin.castSucc u)`!
  have hLHS_eq_neg_sum :
      (∏ sp : Fin (2 * R),
        pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ w_A.1 sp, (2 * i + 1))
              (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ w_A.1 sp, (2 * i + 1))
                (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w))
              ⟨w_A.1 sp, by simp⟩ (fun u => ⟨(I_A u).1 sp, by simp⟩) w))) *
      (∏ sp' : Fin (2 * R'),
        pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
          (cauchyVerts
            (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
              (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
            (fun w => Fin.lastCases
              (motive := fun w => StrictPart (Fin.lastCases
                (∑ i ∈ w_B.1 sp', (2 * i + 1))
                (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
              ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) =
      ∑ u : Fin m,
        - (if π_all u.castSucc = 0 then (0 : K)
           else PowerSeries.coeff (π_all u.castSucc - 1)
             (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts u.castSucc)) : Polynomial K) :
               PowerSeries K) * invD_all u.castSucc)) := by
    rw [← hlast_eq, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_right hres0
  rw [hLHS_eq_neg_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  -- Match `- (Res at u)` with the `(E'_A, E'_B)` sum at `u`!
  have hDA_ne0 : (∏ v ∈ Finset.univ.erase u,
      (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v) : Polynomial K).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (hζP h))
  have hDB_ne0 : (∏ v ∈ Finset.univ.erase u,
      (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) : Polynomial K).eval 0 ≠ 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (hζ h))
  obtain ⟨invDA, hinvDA⟩ := powerSeries_unit_inv _ hDA_ne0
  obtain ⟨invDB, hinvDB⟩ := powerSeries_unit_inv _ hDB_ne0
  let S_A : PowerSeries K :=
    ((P_A.comp (Polynomial.X + Polynomial.C (ζP u)) : Polynomial K) : PowerSeries K) * invDA
  let S_B : PowerSeries K :=
    ((P_B.comp (Polynomial.X + Polynomial.C (ζ u)) : Polynomial K) : PowerSeries K) * invDB
  -- Factor `invD_all u.castSucc = invDenH u * powExpand P hP invDA * invDB`!
  have hD_factor :
      ((∏ j ∈ Finset.univ.erase u.castSucc,
          (Polynomial.X + Polynomial.C (a_pts u.castSucc - a_pts j)) ^ (π_all j) :
          Polynomial K) : PowerSeries K) =
      (denH_u u : PowerSeries K) *
      powExpand P hP ((∏ v ∈ Finset.univ.erase u,
        (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v) : Polynomial K) : PowerSeries K) *
      ((∏ v ∈ Finset.univ.erase u,
        (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) : Polynomial K) : PowerSeries K) := by
    have hlast_mem : Fin.last m ∈ Finset.univ.erase u.castSucc :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last u).ne', Finset.mem_univ _⟩
    have her_u : (Finset.univ.erase u.castSucc).erase (Fin.last m) =
        (Finset.univ.erase u).image Fin.castSucc := by
      ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
      cases x using Fin.lastCases with
      | last => simp
      | cast v =>
        constructor
        · rintro ⟨_, hne⟩; exact ⟨v, fun h => hne (congrArg Fin.castSucc h), rfl⟩
        · rintro ⟨v', hne, heq⟩
          have hv : v' = v := Fin.castSucc_injective m heq; subst hv
          exact ⟨(Fin.castSucc_lt_last v').ne, fun h => hne (Fin.castSucc_injective m h)⟩
    have hpoly_split :
        (∏ j ∈ Finset.univ.erase u.castSucc,
          (Polynomial.X + Polynomial.C (a_pts u.castSucc - a_pts j)) ^ (π_all j) : Polynomial K) =
        denH_u u *
        ((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v)).comp
          (Polynomial.X ^ P)) *
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v)) := by
      rw [← Finset.mul_prod_erase _ _ hlast_mem, her_u,
          Finset.prod_image (fun _ _ _ _ h => Fin.castSucc_injective m h)]
      simp only [a_pts, Fin.snoc_last, Fin.snoc_castSucc, π_all, Fin.lastCases_last,
        Fin.lastCases_castSucc, pow_one]
      have hterm : ∀ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^
            (P * π_A v + π_B v + if v = o_c then N_o else 0) =
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (if v = o_c then N_o else 0) *
          (((Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v)).comp (Polynomial.X ^ P)) *
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) := fun v _ => by
        rw [pow_add, pow_add, pow_mul, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.C_comp, poly_comp_add_pow_charP p e_P (ζ u - ζ v)]
        have hfrob : (ζ u - ζ v) ^ P = ζP u - ζP v := by
          have h := map_sub (frobPowHom K p e_P) (ζ u) (ζ v)
          simpa only [frobPowHom_apply] using h
        rw [hfrob]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Polynomial.prod_comp]
      have hoc_fac : ∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (if v = o_c then N_o else 0) =
          if u = o_c then 1 else (Polynomial.X + Polynomial.C (ζ u - ζ o_c)) ^ N_o := by
        by_cases huo : u = o_c
        · rw [if_pos huo]
          exact Finset.prod_eq_one fun v hv => by
            have hne : v ≠ o_c := by rw [← huo]; exact Finset.ne_of_mem_erase hv
            simp [hne]
        · rw [if_neg huo, Finset.prod_eq_single o_c]
          · simp
          · intro v _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm huo, Finset.mem_univ _⟩)).elim
      rw [hoc_fac]
      dsimp only [denH_u]
      split_ifs <;> ring
    rw [hpoly_split, powExpand_poly P hP]
    push_cast; rfl
  have hinv_u : invD_all u.castSucc = invDenH u * powExpand P hP invDA * invDB := by
    apply powerSeries_inv_unique (hinvD_all u.castSucc)
    rw [hD_factor]
    have hA_inv : powExpand P hP ((∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v) : Polynomial K) : PowerSeries K) *
        powExpand P hP invDA = 1 := by
      rw [← powExpand_mul, hinvDA, powExpand_one]
    calc _ = ((denH_u u : PowerSeries K) * invDenH u) *
            (powExpand P hP ((∏ v ∈ Finset.univ.erase u,
                (Polynomial.X + Polynomial.C (ζP u - ζP v)) ^ (π_A v) : Polynomial K) : PowerSeries K) *
              powExpand P hP invDA) *
            (((∏ v ∈ Finset.univ.erase u,
                (Polynomial.X + Polynomial.C (ζ u - ζ v)) ^ (π_B v) : Polynomial K) : PowerSeries K) *
              invDB) := by ring
      _ = 1 := by rw [hinvDenH u, hA_inv, hinvDB, one_mul, one_mul]
  have hprod_ps :
      (((P_tot.comp (Polynomial.X + Polynomial.C (a_pts u.castSucc)) : Polynomial K) : PowerSeries K) *
        invD_all u.castSucc) =
      (if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1) *
      (H_loc u * (powExpand P hP S_A * S_B)) := by
    have ha_u : a_pts u.castSucc = ζ u := by simp [a_pts]
    rw [ha_u, hinv_u]
    dsimp only [P_tot, H_loc, S_A, S_B]
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
        hnumH_comp u]
    push_cast
    rw [powExpand_comp_shift_charP p e_P P_A (ζ u), powExpand_mul]
    split_ifs <;> push_cast <;> ring
  rw [hprod_ps]
  -- Compare with the `(E'_A, E'_B)` sum on RHS!
  let M_int : ℤ := (P * π_A u + π_B u : ℤ) + J_max u
  have hE_rel : (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u =
      2 * M_int + (P * δ_A u + δ_B u : ℤ) := by
    have h1 : 2 * π_A u + δ_A u = E_A u + M_A := (hPA_par u).1
    have h2 : 2 * π_B u + δ_B u = E_B u + M_B := (hPB_par u).1
    have h1' : (E_A u + M_A : ℤ) = 2 * (π_A u : ℤ) + (δ_A u : ℤ) := by exact_mod_cast h1.symm
    have h2' : (E_B u + M_B : ℤ) = 2 * (π_B u : ℤ) + (δ_B u : ℤ) := by exact_mod_cast h2.symm
    have hsplit : (P * (E_A u + M_A) + E_B u + M_B : ℤ) =
        (P : ℤ) * (E_A u + M_A : ℤ) + (E_B u + M_B : ℤ) := by ring
    dsimp only [M_int]
    rw [hsplit, h1', h2']; ring
  by_cases hM_neg : M_int < 0
  · -- Negative `M_int`: both sides are `0`!
    have hLHS0 : -(if π_all u.castSucc = 0 then (0 : K)
        else PowerSeries.coeff (π_all u.castSucc - 1)
          ((if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1) *
            (H_loc u * (powExpand P hP S_A * S_B)))) = 0 := by
      have hu_not_oc : u ≠ o_c := by
        intro hoc; subst hoc; dsimp only [M_int, J_max] at hM_neg; rw [if_pos rfl] at hM_neg
        have hnn : (0 : ℤ) ≤ (seams.card : ℤ) * ((L_cut : ℤ) - 1) :=
          mul_nonneg (Int.natCast_nonneg _) (by omega)
        have hi : (0 : ℤ) ≤ (P : ℤ) * (π_A u : ℤ) :=
          mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        omega
      by_cases hus : u ∈ seams
      · have hlt_L : P * π_A u + π_B u < L_cut := by
          dsimp only [M_int, J_max] at hM_neg; rw [if_neg hu_not_oc, if_pos hus] at hM_neg; omega
        have hπu : π_all u.castSucc = P * π_A u + π_B u := by simp [π_all, hu_not_oc]
        rw [hπu, if_pos hus]
        split_ifs with h0
        · simp
        · rw [PowerSeries.coeff_mul]
          have hsum0 : ∑ x ∈ Finset.antidiagonal (P * π_A u + π_B u - 1),
              PowerSeries.coeff x.1 ((PowerSeries.X : PowerSeries K) ^ (L_cut - 1)) *
                PowerSeries.coeff x.2 (H_loc u * (powExpand P hP S_A * S_B)) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have := Finset.mem_antidiagonal.mp hx
              rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
          rw [hsum0, neg_zero]
      · have h0 : P * π_A u + π_B u = 0 := by
          dsimp only [M_int, J_max] at hM_neg; rw [if_neg hu_not_oc, if_neg hus] at hM_neg; omega
        have hπu : π_all u.castSucc = 0 := by simp [π_all, hu_not_oc, h0]
        rw [hπu, if_pos rfl, neg_zero]
    rw [hLHS0]
    symm
    refine Finset.sum_eq_zero fun E'_A _ => Finset.sum_eq_zero fun E'_B _ => ?_
    split_ifs with hcond
    · have hlt_sum : P * E'_A.1 + E'_B.1 < P * δ_A u + δ_B u := by omega
      have hbad : E'_A.1 < δ_A u ∨ E'_B.1 < δ_B u := by
        by_contra hall; push Not at hall
        have := Nat.mul_le_mul_left P hall.1; omega
      rcases hbad with hA | hB
      · rw [twin_sum_zero_of_lt_or_odd ζP E_A M_A I_A w_A u E'_A.1 (Or.inl hA), mul_zero, zero_mul]
      · rw [twin_sum_zero_of_lt_or_odd ζ E_B M_B I_B w_B u E'_B.1 (Or.inl hB), mul_zero]
    · rfl
  · -- Nonnegative `M_int`: both sides match via `(kA, kB) ↦ (2 * kA + δ_A u, 2 * kB + δ_B u)`!
    have hM_nonneg : 0 ≤ M_int := by omega
    let M_nat : ℕ := Int.toNat M_int
    have hM_eq : (M_nat : ℤ) = M_int := Int.toNat_of_nonneg hM_nonneg
    have hres_simp :
        -(if π_all u.castSucc = 0 then (0 : K)
          else PowerSeries.coeff (π_all u.castSucc - 1)
            ((if u ∈ seams then (PowerSeries.X : PowerSeries K) ^ (L_cut - 1) else 1) *
              (H_loc u * (powExpand P hP S_A * S_B)))) =
        - PowerSeries.coeff M_nat (H_loc u * (powExpand P hP S_A * S_B)) := by
      by_cases huo : u = o_c
      · have hnot_s : u ∉ seams := huo ▸ ho
        have hπu : π_all u.castSucc = M_nat + 1 := by
          simp only [π_all, Fin.lastCases_castSucc, if_pos huo]
          dsimp only [M_int, J_max] at hM_eq
          rw [if_pos huo] at hM_eq
          have hN : (N_o : ℤ) = (seams.card : ℤ) * ((L_cut : ℤ) - 1) + 1 := by
            dsimp only [N_o]
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one]
          omega
        rw [hπu, if_neg (by omega), if_neg hnot_s, one_mul, Nat.add_sub_cancel]
      · by_cases hus : u ∈ seams
        · have hπu : π_all u.castSucc = M_nat + L_cut := by
            simp only [π_all, Fin.lastCases_castSucc, if_neg huo, add_zero]
            dsimp only [M_int, J_max] at hM_eq
            rw [if_neg huo, if_pos hus] at hM_eq; omega
          rw [hπu, if_neg (by omega), if_pos hus]
          have hsub : M_nat + L_cut - 1 = (L_cut - 1) + M_nat := by omega
          rw [hsub, PowerSeries.coeff_mul, Finset.sum_eq_single (L_cut - 1, M_nat)]
          · simp
          · rintro ⟨a, b⟩ hab hne
            have := Finset.mem_antidiagonal.mp hab
            rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne (Prod.ext h (by omega))), zero_mul]
          · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
        · have hπu : π_all u.castSucc = M_nat + 1 := by
            simp only [π_all, Fin.lastCases_castSucc, if_neg huo, add_zero]
            dsimp only [M_int, J_max] at hM_eq
            rw [if_neg huo, if_neg hus] at hM_eq; omega
          rw [hπu, if_neg (by omega), if_neg hus, one_mul, Nat.add_sub_cancel]
    rw [hres_simp, neg_coeff_mul_powExpand_mul P hP M_nat (H_loc u) S_A S_B]
    exact part3c_reindex_u P hP m ζP ζ R R' E_A M_A E_B M_B I_A w_A I_B w_B u (J_max u)
      (H_loc u) S_A S_B (π_A u) (δ_A u) (π_B u) (δ_B u) M_nat rfl rfl
      (hPA_par u).1 (hPA_par u).2 (hPB_par u).1 (hPB_par u).2 hM_eq
      (fun k => hPA_coeff u invDA hinvDA k) (fun k => hPB_coeff u invDB hinvDB k)

private lemma part3d_seam_arrival (K : Type) [Field K] (m : ℕ)
    (t : Fin m → K) (ht : Function.Injective t)
    (e_arr o_c : Fin m) (hne : o_c ≠ e_arr)
    (seams : Finset (Fin m)) (he : e_arr ∈ seams) (ho : o_c ∉ seams)
    (L_A : ℕ) (hL : 1 ≤ L_A) (J_0 : ℕ) :
    let twoPt := Classical.choose cauchy_cluster_fusion
    let J_max_arr : Fin m → ℤ := fun u =>
      if u = o_c then (seams.card * (L_A - 1) : ℤ)
      else if u ∈ seams then -(L_A : ℤ) else -1
    ∃ w_arr : Fin m → ℤ → K,
      ∀ (R : ℕ) (E_A : Fin m → ℕ) (M_y : ℕ)
        (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
        (y : StrictPartPow (2 * R) M_y),
        (∀ (u : Fin m) (r : Fin R),
          (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        (∀ r : Fin R,
          (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
          (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
        let E_old : ℕ := E_A e_arr + M_y + 2 * J_0
        (∑ a : StrictPartPow (2 * R) E_old,
          (∏ sp : Fin (2 * R),
            (twoPt (∑ i ∈ a.1 sp, (2 * i + 1))
              (∑ i ∈ y.1 sp, (2 * i + 1))
              (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
              ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                  else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
        ∑ u : Fin m,
          let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
          ∑ E'_A : Fin (B_cap + 1),
            if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
               E'_A.1 % 2 = (E_A u + M_y) % 2 then
              w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
              (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                if ∀ r : Fin R,
                    (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                    (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                  (∏ sp : Fin (2 * R),
                    (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                      (∑ i ∈ y.1 sp, (2 * i + 1))
                      (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                      ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                  (∏ sp : Fin (2 * R),
                    pfaffianList (cauchyPairEntry t)
                      (cauchyVerts
                        (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                          else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                        (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                          else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                else 0)
            else 0 := by
  intro twoPt J_max_arr
  let N_o : ℕ := seams.card * (L_A - 1) + 1
  have hcard_pos : 1 ≤ seams.card := Finset.one_le_card.mpr ⟨e_arr, he⟩
  let Q_K : Polynomial K := ∏ s ∈ seams.erase e_arr, (Polynomial.X - Polynomial.C (t s)) ^ (L_A - 1)
  have hQK_mon : Q_K.Monic := Polynomial.monic_prod_of_monic _ _ fun s _ =>
    (Polynomial.monic_X_sub_C (t s)).pow _
  have hQK_deg : Q_K.natDegree = (seams.card - 1) * (L_A - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun s _ => (Polynomial.monic_X_sub_C (t s)).pow _]
    calc ∑ s ∈ seams.erase e_arr, ((Polynomial.X - Polynomial.C (t s) : Polynomial K) ^ (L_A - 1)).natDegree
        = ∑ _s ∈ seams.erase e_arr, (L_A - 1) := Finset.sum_congr rfl fun s _ => by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = (seams.erase e_arr).card * (L_A - 1) := by simp
      _ = (seams.card - 1) * (L_A - 1) := by rw [Finset.card_erase_of_mem he]
  let D_K : Polynomial K := (Polynomial.X - Polynomial.C (t o_c)) ^ N_o
  -- Truncated inverse `A_w` of `Q_K(t e_arr + w)` into `D_K(t e_arr + w)` mod `w^(J_0 + L_A)`
  have hQK_ev0 : (Q_K.comp (Polynomial.X + Polynomial.C (t e_arr))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun s hs => by
      simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hs).symm (ht h))
  have hDK_ev0 : (D_K.comp (Polynomial.X + Polynomial.C (t e_arr))).eval 0 ≠ 0 := by
    rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    simp only [D_K, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (ht h.symm))
  obtain ⟨invQK, hinvQK⟩ := powerSeries_unit_inv _ hQK_ev0
  obtain ⟨invDK, hinvDK⟩ := powerSeries_unit_inv _ hDK_ev0
  let T_ser : PowerSeries K :=
    ((D_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invQK
  let A_w : Polynomial K :=
    ∑ j ∈ Finset.range (J_0 + L_A), Polynomial.C (PowerSeries.coeff j T_ser) * Polynomial.X ^ j
  have hAw_deg : A_w = 0 ∨ A_w.natDegree ≤ J_0 + L_A - 1 := by
    by_cases h0 : A_w = 0
    · exact Or.inl h0
    · right
      have hlt : A_w.natDegree < J_0 + L_A :=
        natDegree_sum_lt_of_forall_lt _ _ _ (by omega) fun j hj => by
          have hj_lt := Finset.mem_range.mp hj
          have h1 := Polynomial.natDegree_C_mul_le (PowerSeries.coeff j T_ser) (Polynomial.X ^ j)
          rw [Polynomial.natDegree_X_pow] at h1; omega
      omega
  let tail_R : PowerSeries K :=
    PowerSeries.mk fun n => PowerSeries.coeff (n + (J_0 + L_A)) ((A_w : PowerSeries K) - T_ser)
  have hAw_sub : (A_w : PowerSeries K) - T_ser = (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * tail_R := by
    ext n
    rw [PowerSeries.coeff_mul]
    by_cases hn : n < J_0 + L_A
    · have hRHS0 : ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 ((PowerSeries.X : PowerSeries K) ^ (J_0 + L_A)) *
            PowerSeries.coeff p.2 tail_R = 0 :=
        Finset.sum_eq_zero fun p hp => by
          have := Finset.mem_antidiagonal.mp hp
          rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
      rw [hRHS0, map_sub, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single n]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn)).elim
    · have hge : J_0 + L_A ≤ n := by omega
      rw [Finset.sum_eq_single (J_0 + L_A, n - (J_0 + L_A))]
      · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, one_mul, tail_R, PowerSeries.coeff_mk]
        have : n - (J_0 + L_A) + (J_0 + L_A) = n := by omega
        rw [this]
      · rintro ⟨a, b⟩ hab hne'
        have := Finset.mem_antidiagonal.mp hab
        rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr (by omega))).elim
  let B_tail : PowerSeries K :=
    tail_R * ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK
  have hAw_inv :
      (A_w : PowerSeries K) *
        ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK =
      1 + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail := by
    have hAw_eq : (A_w : PowerSeries K) = T_ser + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * tail_R := by
      rw [add_comm]; exact eq_add_of_sub_eq hAw_sub
    rw [hAw_eq, add_mul, add_mul]
    have h1 : T_ser * ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK = 1 := by
      dsimp only [T_ser]
      calc _ = (((D_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK) *
              (((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invQK) := by ring
        _ = 1 := by rw [hinvDK, hinvQK, mul_one]
    rw [h1]; dsimp only [B_tail]; ring
  let numK : Polynomial K := A_w.comp (Polynomial.X - Polynomial.C (t e_arr)) * Q_K
  have hnumK_deg : numK = 0 ∨ numK.natDegree ≤ J_0 + N_o - 1 := by
    by_cases h0 : numK = 0
    · exact Or.inl h0
    · right
      have hAw_ne : A_w ≠ 0 := fun h => h0 (by simp [numK, h])
      have hAw_d := hAw_deg.resolve_left hAw_ne
      have hcomp_d : (A_w.comp (Polynomial.X - Polynomial.C (t e_arr))).natDegree ≤ J_0 + L_A - 1 := by
        have h1 := Polynomial.natDegree_comp_le (p := A_w) (q := Polynomial.X - Polynomial.C (t e_arr))
        rw [Polynomial.natDegree_X_sub_C, mul_one] at h1; omega
      have hmul_d := Polynomial.natDegree_mul_le (p := A_w.comp (Polynomial.X - Polynomial.C (t e_arr))) (q := Q_K)
      have hN_split : (L_A - 1) + (seams.card - 1) * (L_A - 1) = seams.card * (L_A - 1) := by
        calc (L_A - 1) + (seams.card - 1) * (L_A - 1)
            = (1 + (seams.card - 1)) * (L_A - 1) := by ring
          _ = seams.card * (L_A - 1) := by rw [Nat.add_sub_of_le hcard_pos]
      dsimp only [numK, N_o] at hmul_d ⊢
      omega
  -- Local kernel power series `K_loc u` at every `u : Fin m`
  let denK_u : Fin m → Polynomial K := fun u =>
    if u = e_arr then (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o
    else if u = o_c then (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1)
    else (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1) *
         (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o
  have hdenK_ne0 : ∀ u : Fin m, (denK_u u).eval 0 ≠ 0 := fun u => by
    dsimp only [denK_u]
    split_ifs with heu hoc
    · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => hne (by rw [← heu]; exact (ht h).symm))
    · simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => heu (ht h))
    · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, zero_add]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr fun h => heu (ht h)))
        (pow_ne_zero _ (sub_ne_zero.mpr fun h => hoc (ht h)))
  choose invDenK hinvDenK using fun u => powerSeries_unit_inv (denK_u u) (hdenK_ne0 u)
  let QK_loc : Fin m → Polynomial K := fun u =>
    if u ∈ seams.erase e_arr then
      ∏ s ∈ (seams.erase e_arr).erase u, (Polynomial.X + Polynomial.C (t u - t s)) ^ (L_A - 1)
    else Q_K.comp (Polynomial.X + Polynomial.C (t u))
  have hQK_comp : ∀ u : Fin m,
      Q_K.comp (Polynomial.X + Polynomial.C (t u)) =
        (if u ∈ seams.erase e_arr then Polynomial.X ^ (L_A - 1) else 1) * QK_loc u := fun u => by
    dsimp only [QK_loc]
    by_cases hus : u ∈ seams.erase e_arr
    · rw [if_pos hus, if_pos hus]
      dsimp only [Q_K]
      rw [Polynomial.prod_comp, ← Finset.mul_prod_erase _ _ hus]
      congr 1
      · rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]; simp
      · refine Finset.prod_congr rfl fun s _ => ?_
        rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
        congr 1; ring
    · rw [if_neg hus, if_neg hus, one_mul]
  let K_loc : Fin m → PowerSeries K := fun u =>
    if u = e_arr then B_tail
    else (((A_w.comp (Polynomial.X + Polynomial.C (t u - t e_arr)) * QK_loc u : Polynomial K) :
      PowerSeries K) * invDenK u)
  let w_arr : Fin m → ℤ → K := fun u J => - PowerSeries.coeff (Int.toNat (J_max_arr u - J)) (K_loc u)
  refine ⟨w_arr, ?_⟩
  intro R E_A M_y I_A y hIA_tw hy_tw E_old
  obtain ⟨P_A, hPA_deg, hPA_par, _, hPA_coeff⟩ :=
    twin_paired_product_laurent_at t ht E_A M_y I_A y hIA_tw hy_tw
  let eA_sp : Fin (2 * R) → Fin m → ℕ := fun sp u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)
  let gA_sp : Fin (2 * R) → ℕ := fun sp => ∑ i ∈ y.1 sp, (2 * i + 1)
  let π_A : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (eA_sp sp u + gA_sp sp) / 2
  let δ_A : Fin m → ℕ := fun u => ∑ sp : Fin (2 * R), (eA_sp sp u + gA_sp sp) % 2
  -- Setup `residue_sum_eq_zero` on `t : Fin m → K`
  let π_all : Fin m → ℕ := fun u =>
    π_A u + (if u = e_arr then J_0 + 1 else 0) + (if u = o_c then N_o else 0)
  let P_tot : Polynomial K := numK * P_A
  have hπ_sum : ∑ u : Fin m, π_all u = (J_0 + 1) + N_o + ∑ u : Fin m, π_A u := by
    simp only [π_all, Finset.sum_add_distrib]
    have h1 : ∑ u : Fin m, (if u = e_arr then J_0 + 1 else 0) = J_0 + 1 := by simp
    have h2 : ∑ u : Fin m, (if u = o_c then N_o else 0) = N_o := by simp
    rw [h1, h2]; ring
  have hPtot_deg : P_tot = 0 ∨ P_tot.natDegree + 2 ≤ ∑ u : Fin m, π_all u := by
    by_cases h0 : P_tot = 0
    · exact Or.inl h0
    · right
      have hnum_ne : numK ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have hPA_ne : P_A ≠ 0 := fun h => h0 (by simp [P_tot, h])
      have h1 := hnumK_deg.resolve_left hnum_ne
      have h2 : P_A.natDegree ≤ ∑ u : Fin m, π_A u := hPA_deg.resolve_left hPA_ne
      have h3 := Polynomial.natDegree_mul_le (p := numK) (q := P_A)
      dsimp only [P_tot, N_o] at h3 hπ_sum ⊢
      omega
  have hD_ne0 : ∀ u : Fin m,
      (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) :
        Polynomial K).eval 0 ≠ 0 := fun u => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
  choose invD_all hinvD_all using fun u => powerSeries_unit_inv _ (hD_ne0 u)
  have hres0 := residue_sum_eq_zero t ht π_all P_tot hPtot_deg invD_all hinvD_all
  -- Define `invDA u` and `S_A u` at every `u : Fin m`
  have hDA_ne0 : ∀ u : Fin m, (∏ v ∈ Finset.univ.erase u,
      (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) : Polynomial K).eval 0 ≠ 0 := fun u => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v hv => by
      simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact pow_ne_zero _ (sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hv).symm (ht h))
  choose invDA hinvDA using fun u => powerSeries_unit_inv _ (hDA_ne0 u)
  let S_A : Fin m → PowerSeries K := fun u =>
    ((P_A.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invDA u
  have hinv_u : ∀ u : Fin m, invD_all u = invDenK u * invDA u := fun u => by
    apply powerSeries_inv_unique (hinvD_all u)
    have hpoly_eq :
        (∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) : Polynomial K) =
        denK_u u * ∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) := by
      have hterm : ∀ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_all v) =
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = e_arr then J_0 + 1 else 0) *
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = o_c then N_o else 0) *
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) := fun v _ => by
        dsimp only [π_all]; rw [pow_add, pow_add]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hf1 : ∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = e_arr then J_0 + 1 else 0) =
          if u = e_arr then 1 else (Polynomial.X + Polynomial.C (t u - t e_arr)) ^ (J_0 + 1) := by
        by_cases hu : u = e_arr
        · rw [if_pos hu]; exact Finset.prod_eq_one fun v hv => by
            have : v ≠ e_arr := by rw [← hu]; exact Finset.ne_of_mem_erase hv
            simp [this]
        · rw [if_neg hu, Finset.prod_eq_single e_arr]
          · simp
          · intro v _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ _⟩)).elim
      have hf2 : ∏ v ∈ Finset.univ.erase u,
          (Polynomial.X + Polynomial.C (t u - t v)) ^ (if v = o_c then N_o else 0) =
          if u = o_c then 1 else (Polynomial.X + Polynomial.C (t u - t o_c)) ^ N_o := by
        by_cases hu : u = o_c
        · rw [if_pos hu]; exact Finset.prod_eq_one fun v hv => by
            have : v ≠ o_c := by rw [← hu]; exact Finset.ne_of_mem_erase hv
            simp [this]
        · rw [if_neg hu, Finset.prod_eq_single o_c]
          · simp
          · intro v _ hne'; simp [hne']
          · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ _⟩)).elim
      rw [hf1, hf2]
      dsimp only [denK_u]
      by_cases hue : u = e_arr
      · have huo : u ≠ o_c := by rw [hue]; exact hne.symm
        rw [if_pos hue, if_neg huo, if_pos hue, one_mul]
      · by_cases huo : u = o_c
        · rw [if_neg hue, if_pos huo, if_neg hue, if_pos huo, mul_one]
        · rw [if_neg hue, if_neg huo, if_neg hue, if_neg huo]
    rw [hpoly_eq, Polynomial.coe_mul]
    calc _ = ((denK_u u : PowerSeries K) * invDenK u) *
            (((∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (t u - t v)) ^ (π_A v) :
              Polynomial K) : PowerSeries K) * invDA u) := by ring
      _ = 1 := by rw [hinvDenK u, hinvDA u, mul_one]
  -- Evaluate the residue at `e_arr` (splits into `LHS + bounce-back`) and at every `u ≠ e_arr`!
  have hLHS_eq_coeff :
      (∑ a : StrictPartPow (2 * R) E_old,
        (∏ sp : Fin (2 * R),
          (twoPt (∑ i ∈ a.1 sp, (2 * i + 1))
            (∑ i ∈ y.1 sp, (2 * i + 1))
            (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
            ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
        (∏ sp : Fin (2 * R),
          pfaffianList (cauchyPairEntry t)
            (cauchyVerts
              (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
              (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
      PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) := by
    have hEold_eq : 2 * (π_A e_arr + J_0) + δ_A e_arr = E_old := by
      have h1 : 2 * π_A e_arr + δ_A e_arr = E_A e_arr + M_y := (hPA_par e_arr).1
      dsimp only [E_old]; omega
    have hc := hPA_coeff e_arr (invDA e_arr) (hinvDA e_arr) (π_A e_arr + J_0)
    dsimp only [S_A]; rw [hc]
    -- Cast `2 * (π_A e_arr + J_0) + δ_A e_arr` to `E_old` and drop the twin-parity `if` via `part3b_twoPt_odd_vanish`
    have hcast : ∀ (d : ℕ) (hd : d = E_old),
        (∑ a : StrictPartPow (2 * R) E_old,
          (∏ sp : Fin (2 * R),
            (twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (gA_sp sp) (eA_sp sp e_arr)
              ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry t)
              (cauchyVerts
                (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1) else eA_sp sp w)
                (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                  else ⟨(I_A w).1 sp, by simp [hw, eA_sp]⟩)))) =
        ∑ F : StrictPartPow (2 * R) d,
          if ∀ r : Fin R,
              (∑ i ∈ F.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
              (∑ i ∈ F.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
            (∏ sp : Fin (2 * R),
              (twoPt (∑ i ∈ F.1 sp, (2 * i + 1)) (gA_sp sp) (eA_sp sp e_arr)
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin (2 * R),
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ F.1 sp, (2 * i + 1) else eA_sp sp w)
                  (fun w => if hw : w = e_arr then ⟨F.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw, eA_sp]⟩)))
          else 0 := by
      intro d hd; subst hd
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs with htw
      · rfl
      · push Not at htw
        obtain ⟨r, hr⟩ := htw
        have hI := hIA_tw e_arr r; have hy := hy_tw r
        have hodd : ((∑ i ∈ a.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) +
              gA_sp ⟨2 * r.1, by omega⟩ + eA_sp ⟨2 * r.1, by omega⟩ e_arr) % 2 = 1 ∨
            ((∑ i ∈ a.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) +
              gA_sp ⟨2 * r.1 + 1, by omega⟩ + eA_sp ⟨2 * r.1 + 1, by omega⟩ e_arr) % 2 = 1 := by
          dsimp only [eA_sp, gA_sp]; omega
        rcases hodd with h0 | h1
        · have hz := part3b_twoPt_odd_vanish _ _ _ ⟨(I_A e_arr).1 ⟨2 * r.1, by omega⟩, rfl⟩
            ⟨y.1 ⟨2 * r.1, by omega⟩, rfl⟩ ⟨a.1 ⟨2 * r.1, by omega⟩, rfl⟩ h0
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1, by omega⟩)
            (by dsimp only [twoPt]; rw [hz, Int.cast_zero]), zero_mul]
        · have hz := part3b_twoPt_odd_vanish _ _ _ ⟨(I_A e_arr).1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩
            ⟨y.1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩ ⟨a.1 ⟨2 * r.1 + 1, by omega⟩, rfl⟩ h1
          rw [Finset.prod_eq_zero (Finset.mem_univ ⟨2 * r.1 + 1, by omega⟩)
            (by dsimp only [twoPt]; rw [hz, Int.cast_zero]), zero_mul]
    exact hcast (2 * (π_A e_arr + J_0) + δ_A e_arr) hEold_eq
  -- For EVERY `u : Fin m`, relate the residue at `u` to the RHS term at `u` (plus `LHS` at `u = e_arr`)!
  have hterm_u : ∀ u : Fin m,
      (if π_all u = 0 then (0 : K)
       else PowerSeries.coeff (π_all u - 1)
         (((P_tot.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_all u)) =
      (if u = e_arr then PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) else 0) -
      (let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
       ∑ E'_A : Fin (B_cap + 1),
         if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
            E'_A.1 % 2 = (E_A u + M_y) % 2 then
           w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
           (∑ F_A : StrictPartPow (2 * R) E'_A.1,
             if ∀ r : Fin R,
                 (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                 (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
               (∏ sp : Fin (2 * R),
                 (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                   (∑ i ∈ y.1 sp, (2 * i + 1))
                   (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                   ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
               (∏ sp : Fin (2 * R),
                 pfaffianList (cauchyPairEntry t)
                   (cauchyVerts
                     (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                       else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                     (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                       else ⟨(I_A w).1 sp, by simp [hw]⟩)))
             else 0)
         else 0) := by
    intro u
    -- Express the RHS sum via `K_loc u * S_A u`!
    let M_int : ℤ := (π_A u : ℤ) + J_max_arr u
    have hE_rel : (E_A u + M_y : ℤ) + 2 * J_max_arr u = 2 * M_int + (δ_A u : ℤ) := by
      have h1 : 2 * π_A u + δ_A u = E_A u + M_y := (hPA_par u).1
      dsimp only [M_int]; omega
    have hRHS_eq :
        (let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
         ∑ E'_A : Fin (B_cap + 1),
           if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
              E'_A.1 % 2 = (E_A u + M_y) % 2 then
             w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
             (∑ F_A : StrictPartPow (2 * R) E'_A.1,
               if ∀ r : Fin R,
                   (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                   (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                 (∏ sp : Fin (2 * R),
                   (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                     (∑ i ∈ y.1 sp, (2 * i + 1))
                     (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                     ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                 (∏ sp : Fin (2 * R),
                   pfaffianList (cauchyPairEntry t)
                     (cauchyVerts
                       (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                         else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                       (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                         else ⟨(I_A w).1 sp, by simp [hw]⟩)))
               else 0)
           else 0) =
        if M_int < 0 then 0 else - PowerSeries.coeff (Int.toNat M_int) (K_loc u * S_A u) := by
      by_cases hMn : M_int < 0
      · rw [if_pos hMn]
        refine Finset.sum_eq_zero fun E'_A _ => ?_
        split_ifs with hcond
        · have hlt : E'_A.1 < δ_A u := by omega
          rw [twin_sum_zero_of_lt_or_odd t E_A M_y I_A y u E'_A.1 (Or.inl hlt), mul_zero]
        · rfl
      · rw [if_neg hMn]
        have hM_nn : 0 ≤ M_int := by omega
        let M_nat : ℕ := Int.toNat M_int
        have hM_eq : (M_nat : ℤ) = M_int := Int.toNat_of_nonneg hM_nn
        have hE_nat : (E_A u + M_y : ℤ) + 2 * J_max_arr u = 2 * (M_nat : ℤ) + (δ_A u : ℤ) := by
          rw [hE_rel, hM_eq]
        let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
        have hBcap : B_cap = 2 * M_nat + δ_A u := by
          have : (B_cap : ℤ) = (2 * M_nat + δ_A u : ℕ) := by
            dsimp only [B_cap]; rw [hE_nat, Int.toNat_of_nonneg (by positivity)]; push_cast; ring
          exact_mod_cast this
        let emb : Fin (M_nat + 1) → Fin (B_cap + 1) := fun kA =>
          ⟨2 * kA.1 + δ_A u, by have := kA.2; rw [hBcap]; omega⟩
        have hemb_inj : Function.Injective emb := fun x y h => by
          have := congrArg Fin.val h; dsimp only [emb] at this; exact Fin.ext (by omega)
        rw [PowerSeries.coeff_mul, ← Finset.sum_neg_distrib,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
              -(PowerSeries.coeff a (K_loc u) * PowerSeries.coeff b (S_A u)))]
        -- Reindex `∑ kA : Fin (M_nat + 1)` via reflection `b ↦ M_nat - b`
        have hrefl_sum :
            (∑ x ∈ Finset.range (M_nat + 1),
              -(PowerSeries.coeff x (K_loc u) * PowerSeries.coeff (M_nat - x) (S_A u))) =
            ∑ kA : Fin (M_nat + 1),
              (- PowerSeries.coeff (M_nat - kA.1) (K_loc u)) * PowerSeries.coeff kA.1 (S_A u) := by
          rw [Fin.sum_univ_eq_sum_range (fun kA =>
            (- PowerSeries.coeff (M_nat - kA) (K_loc u)) * PowerSeries.coeff kA (S_A u))]
          rw [← Finset.sum_range_reflect (fun x =>
            -(PowerSeries.coeff x (K_loc u) * PowerSeries.coeff (M_nat - x) (S_A u))) (M_nat + 1)]
          refine Finset.sum_congr rfl fun kA hk => ?_
          have hk_le : kA ≤ M_nat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub1 : M_nat + 1 - 1 - kA = M_nat - kA := by omega
          have hsub2 : M_nat - (M_nat - kA) = kA := by omega
          rw [hsub1, hsub2]; ring
        rw [hrefl_sum]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
          refine Finset.sum_congr rfl fun kA _ => ?_
          have hδ_ev : δ_A u % 2 = 0 := (hPA_par u).2
          have hPA1 : 2 * π_A u + δ_A u = E_A u + M_y := (hPA_par u).1
          have hE_ev : (E_A u + M_y) % 2 = 0 := by omega
          have hcond_ok : ((emb kA).1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
              (emb kA).1 % 2 = (E_A u + M_y) % 2 := by
            have hk_le : kA.1 ≤ M_nat := Nat.lt_succ_iff.mp kA.2
            dsimp only [emb]
            rw [hE_nat]
            refine ⟨by push_cast; omega, by omega⟩
          rw [if_pos hcond_ok]
          have hJ_idx : Int.toNat (J_max_arr u - (((emb kA).1 : ℤ) - (E_A u + M_y : ℤ)) / 2) =
              M_nat - kA.1 := by
            have h1' : (E_A u + M_y : ℤ) = 2 * (π_A u : ℤ) + (δ_A u : ℤ) := by exact_mod_cast hPA1.symm
            dsimp only [emb]
            have hdiff : ((2 * kA.1 + δ_A u : ℕ) : ℤ) - (E_A u + M_y : ℤ) =
                2 * ((kA.1 : ℤ) - (π_A u : ℤ)) := by rw [h1']; push_cast; ring
            rw [hdiff, Int.mul_ediv_cancel_left _ (by norm_num)]
            have hsub : J_max_arr u - ((kA.1 : ℤ) - (π_A u : ℤ)) = ((M_nat - kA.1 : ℕ) : ℤ) := by
              have hk_le : kA.1 ≤ M_nat := Nat.lt_succ_iff.mp kA.2
              dsimp only [M_int] at hM_eq; omega
            rw [hsub]; exact Int.toNat_natCast _
          dsimp only [w_arr]
          rw [hJ_idx, hPA_coeff u (invDA u) (hinvDA u) kA.1]
        · intro E'_A _ hnot
          split_ifs with hcond
          · have hbad : E'_A.1 < δ_A u ∨ E'_A.1 % 2 = 1 := by
              by_contra hok; push Not at hok
              have hδ_ev : δ_A u % 2 = 0 := (hPA_par u).2
              have hle : (E'_A.1 : ℤ) ≤ 2 * (M_nat : ℤ) + (δ_A u : ℤ) :=
                le_trans hcond.1 (le_of_eq hE_nat)
              have hlt : (E'_A.1 - δ_A u) / 2 < M_nat + 1 := by omega
              apply hnot
              exact Finset.mem_image.mpr ⟨⟨(E'_A.1 - δ_A u) / 2, hlt⟩, Finset.mem_univ _,
                Fin.ext (by dsimp only [emb]; omega)⟩
            rw [twin_sum_zero_of_lt_or_odd t E_A M_y I_A y u E'_A.1 hbad, mul_zero]
          · rfl
    rw [hRHS_eq]
    -- Now compute the LHS residue at `u`!
    by_cases hue : u = e_arr
    · subst u
      have huo : e_arr ≠ o_c := hne.symm
      have hπe : π_all e_arr = π_A e_arr + J_0 + 1 := by simp only [π_all, if_neg huo, ite_true]; omega
      rw [hπe, if_neg (by omega), if_pos rfl, Nat.add_sub_cancel]
      have hps_e :
          (((P_tot.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) *
            invD_all e_arr) =
          (1 + (PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail) * S_A e_arr := by
        rw [hinv_u e_arr]
        have hden_eq : denK_u e_arr = D_K.comp (Polynomial.X + Polynomial.C (t e_arr)) := by
          dsimp only [denK_u, D_K]
          rw [if_pos rfl, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
          congr 1; ring
        have hinv_dk : invDenK e_arr = invDK :=
          powerSeries_inv_unique (by rw [← hden_eq]; exact hinvDenK e_arr) hinvDK
        rw [hinv_dk]
        dsimp only [P_tot, numK, S_A]
        rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.sub_comp,
            Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X]
        push_cast
        calc _ = ((A_w : PowerSeries K) *
                  ((Q_K.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) * invDK) *
                (((P_A.comp (Polynomial.X + Polynomial.C (t e_arr)) : Polynomial K) : PowerSeries K) *
                  invDA e_arr) := by ring
          _ = _ := by rw [hAw_inv]
      rw [hps_e, add_mul, one_mul, map_add]
      have hJ_e : J_max_arr e_arr = -(L_A : ℤ) := by dsimp only [J_max_arr]; rw [if_neg huo, if_pos he]
      by_cases hMn : M_int < 0
      · rw [if_pos hMn, sub_zero]
        have hlt : π_A e_arr < L_A := by dsimp only [M_int] at hMn; rw [hJ_e] at hMn; omega
        have h0 : PowerSeries.coeff (π_A e_arr + J_0)
            ((PowerSeries.X : PowerSeries K) ^ (J_0 + L_A) * B_tail * S_A e_arr) = 0 := by
          rw [mul_assoc, PowerSeries.coeff_mul]
          exact Finset.sum_eq_zero fun p hp => by
            have := Finset.mem_antidiagonal.mp hp
            rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
        rw [h0, add_zero]
      · rw [if_neg hMn, sub_neg_eq_add]
        have hge : L_A ≤ π_A e_arr := by dsimp only [M_int] at hMn; rw [hJ_e] at hMn; omega
        have hM_eq : Int.toNat M_int = π_A e_arr - L_A := by
          dsimp only [M_int]; rw [hJ_e]; omega
        rw [hM_eq]
        congr 1
        have hadd : π_A e_arr + J_0 = (J_0 + L_A) + (π_A e_arr - L_A) := by omega
        rw [hadd, mul_assoc, PowerSeries.coeff_mul, Finset.sum_eq_single (J_0 + L_A, π_A e_arr - L_A)]
        · simp [K_loc]
        · rintro ⟨a, b⟩ hab hne'
          have := Finset.mem_antidiagonal.mp hab
          rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
        · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    · -- `u ≠ e_arr`
      rw [if_neg hue, zero_sub]
      have hps_u :
          (((P_tot.comp (Polynomial.X + Polynomial.C (t u)) : Polynomial K) : PowerSeries K) * invD_all u) =
          (if u ∈ seams.erase e_arr then (PowerSeries.X : PowerSeries K) ^ (L_A - 1) else 1) *
          (K_loc u * S_A u) := by
        rw [hinv_u u]
        dsimp only [P_tot, numK, K_loc, S_A]
        rw [if_neg hue, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc,
            Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, hQK_comp u]
        have hshift_sub : (Polynomial.X + Polynomial.C (t u) - Polynomial.C (t e_arr) : Polynomial K) =
            Polynomial.X + Polynomial.C (t u - t e_arr) := by rw [map_sub]; ring
        rw [hshift_sub]
        push_cast
        split_ifs <;> push_cast <;> ring
      rw [hps_u]
      by_cases hMn : M_int < 0
      · rw [if_pos hMn, neg_zero]
        have huo : u ≠ o_c := by
          intro hoc; subst hoc; dsimp only [M_int, J_max_arr] at hMn; rw [if_pos rfl] at hMn
          have hnn : (0 : ℤ) ≤ (seams.card : ℤ) * ((L_A : ℤ) - 1) :=
            mul_nonneg (Int.natCast_nonneg _) (by omega)
          omega
        have hπu : π_all u = π_A u := by simp [π_all, hue, huo]
        rw [hπu]
        by_cases hus : u ∈ seams.erase e_arr
        · have hlt : π_A u < L_A := by
            dsimp only [M_int, J_max_arr] at hMn
            rw [if_neg huo, if_pos (Finset.mem_of_mem_erase hus)] at hMn; omega
          rw [if_pos hus]
          split_ifs with h0
          · rfl
          · rw [PowerSeries.coeff_mul]
            exact Finset.sum_eq_zero fun p hp => by
              have := Finset.mem_antidiagonal.mp hp
              rw [PowerSeries.coeff_X_pow, if_neg (by omega), zero_mul]
        · have hnot_s : u ∉ seams := fun hs => hus (Finset.mem_erase.mpr ⟨hue, hs⟩)
          have h0 : π_A u = 0 := by
            dsimp only [M_int, J_max_arr] at hMn; rw [if_neg huo, if_neg hnot_s] at hMn; omega
          rw [h0, if_pos rfl]
      · rw [if_neg hMn, neg_neg]
        have hM_nn : 0 ≤ M_int := by omega
        let M_nat : ℕ := Int.toNat M_int
        have hM_eq : (M_nat : ℤ) = M_int := Int.toNat_of_nonneg hM_nn
        by_cases huo : u = o_c
        · have hnot_se : u ∉ seams.erase e_arr := fun h => ho (huo ▸ Finset.mem_of_mem_erase h)
          have hπu : π_all u = M_nat + 1 := by
            simp only [π_all, if_neg hue, if_pos huo, add_zero]
            dsimp only [M_int, J_max_arr] at hM_eq; rw [if_pos huo] at hM_eq
            have hN : (N_o : ℤ) = (seams.card : ℤ) * ((L_A : ℤ) - 1) + 1 := by
              dsimp only [N_o]
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hL, Nat.cast_one]
            omega
          rw [hπu, if_neg (by omega), if_neg hnot_se, one_mul, Nat.add_sub_cancel]
        · by_cases hus : u ∈ seams.erase e_arr
          · have hπu : π_all u = M_nat + L_A := by
              simp only [π_all, if_neg hue, if_neg huo, add_zero]
              dsimp only [M_int, J_max_arr] at hM_eq
              rw [if_neg huo, if_pos (Finset.mem_of_mem_erase hus)] at hM_eq; omega
            rw [hπu, if_neg (by omega), if_pos hus]
            have hsub : M_nat + L_A - 1 = (L_A - 1) + M_nat := by omega
            rw [hsub, PowerSeries.coeff_mul, Finset.sum_eq_single (L_A - 1, M_nat)]
            · simp; rfl
            · rintro ⟨a, b⟩ hab hne'
              have := Finset.mem_antidiagonal.mp hab
              rw [PowerSeries.coeff_X_pow, if_neg (fun h => hne' (Prod.ext h (by omega))), zero_mul]
            · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
          · have hnot_s : u ∉ seams := fun hs => hus (Finset.mem_erase.mpr ⟨hue, hs⟩)
            have hπu : π_all u = M_nat + 1 := by
              simp only [π_all, if_neg hue, if_neg huo, add_zero]
              dsimp only [M_int, J_max_arr] at hM_eq; rw [if_neg huo, if_neg hnot_s] at hM_eq; omega
            rw [hπu, if_neg (by omega), if_neg hus, one_mul, Nat.add_sub_cancel]
  -- Sum `hterm_u` over `u : Fin m` using `hres0`!
  simp_rw [hterm_u, Finset.sum_sub_distrib] at hres0
  have hsum_lhs : (∑ u : Fin m, if u = e_arr then PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) else 0) =
      PowerSeries.coeff (π_A e_arr + J_0) (S_A e_arr) := by simp
  rw [hsum_lhs] at hres0
  rw [hLHS_eq_coeff]
  exact sub_eq_zero.mp hres0

end SimpleOmega94.LocalConcStep3

open SimpleOmega94 in
theorem solution :
    let twoPt := Classical.choose cauchy_cluster_fusion
    -- (3a) Constant-size finite extension `k₁ / ZMod p` with nonvanishing Schur-type Pfaffian on `ξ`
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (s ν : ℕ),
      ∃ (k₁ : Type) (_instF : Field k₁) (_instFin : Fintype k₁) (_instAlg : Algebra (ZMod p) k₁)
        (z : Fin s → k₁) (ξ : Fin ν → k₁),
        Module.finrank (ZMod p) k₁ ≤ Nat.log p (s + ν ^ 3 * 2 ^ ν + ν + 3) + 2 ∧
        ∀ e_P : ℕ,
          let P := p ^ e_P
          Function.Injective (Fin.append (fun i => (z i) ^ P) (fun κ => (ξ κ) ^ P)) ∧
          ∀ T : Finset (Fin ν), T.card % 2 = 0 →
            pfaffianList (cauchyPairEntry (fun κ => (ξ κ) ^ P))
              ((T.sort (· ≤ ·)).map fun κ => (κ, 0)) ≠ 0) ∧
    -- (3b) Parity vanishing of two-point fusion over `ℤ`
    (∀ (e' g e : ℕ) (a : StrictPart e) (x : StrictPart g) (b : StrictPart e'),
      (e' + g + e) % 2 = 1 → twoPt e' g e a x b = 0) ∧
    -- (3c) Twin-paired coupled `(A, B)` char-`p` Frobenius residue motion (kernel `H(s)`)
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type) [Field K] [Algebra (ZMod p) K]
        (e_P m : ℕ) (ζ : Fin m → K) (_hζ : Function.Injective ζ)
        (ζ_v : K) (_hζv : ∀ u : Fin m, ζ u ≠ ζ_v)
        (o_c : Fin m) (seams : Finset (Fin m)) (_ho : o_c ∉ seams)
        (L_cut : ℕ) (_hL : 1 ≤ L_cut),
      let P : ℕ := p ^ e_P
      let J_max : Fin m → ℤ := fun u =>
        if u = o_c then (seams.card * (L_cut - 1) : ℤ)
        else if u ∈ seams then -(L_cut : ℤ) else -1
      ∃ w_res : Fin m → ℤ → K,
        ∀ (R R' : ℕ) (E_A : Fin m → ℕ) (M_A : ℕ) (E_B : Fin m → ℕ) (M_B : ℕ)
          (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
          (w_A : StrictPartPow (2 * R) M_A)
          (I_B : ∀ u : Fin m, StrictPartPow (2 * R') (E_B u))
          (w_B : StrictPartPow (2 * R') M_B),
          (∀ (u : Fin m) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ w_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ (u : Fin m) (r : Fin R'),
            (∑ i ∈ (I_B u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_B u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R',
            (∑ i ∈ w_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ w_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∏ sp : Fin (2 * R),
            pfaffianList (cauchyPairEntry (Fin.snoc (fun w => (ζ w) ^ P) (ζ_v ^ P)))
              (cauchyVerts
                (m := fun w => Fin.lastCases (∑ i ∈ w_A.1 sp, (2 * i + 1))
                  (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w)
                (fun w => Fin.lastCases
                  (motive := fun w => StrictPart (Fin.lastCases
                    (∑ i ∈ w_A.1 sp, (2 * i + 1))
                    (fun u => ∑ i ∈ (I_A u).1 sp, (2 * i + 1)) w))
                  ⟨w_A.1 sp, by simp⟩ (fun u => ⟨(I_A u).1 sp, by simp⟩) w))) *
          (∏ sp' : Fin (2 * R'),
            pfaffianList (cauchyPairEntry (Fin.snoc ζ ζ_v))
              (cauchyVerts
                (m := fun w => Fin.lastCases (∑ i ∈ w_B.1 sp', (2 * i + 1))
                  (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w)
                (fun w => Fin.lastCases
                  (motive := fun w => StrictPart (Fin.lastCases
                    (∑ i ∈ w_B.1 sp', (2 * i + 1))
                    (fun u => ∑ i ∈ (I_B u).1 sp', (2 * i + 1)) w))
                  ⟨w_B.1 sp', by simp⟩ (fun u => ⟨(I_B u).1 sp', by simp⟩) w))) =
          ∑ u : Fin m,
            let B_cap : ℕ := Int.toNat ((P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u)
            ∑ E'_A : Fin (B_cap / P + 1),
              ∑ E'_B : Fin (B_cap + 1),
                if (P * E'_A.1 + E'_B.1 : ℤ) ≤
                      (P * (E_A u + M_A) + E_B u + M_B : ℤ) + 2 * J_max u ∧
                   (P * E'_A.1 + E'_B.1) % 2 = (P * (E_A u + M_A) + E_B u + M_B) % 2 then
                  w_res u (((P * E'_A.1 + E'_B.1 : ℤ) -
                    (P * (E_A u + M_A) + E_B u + M_B : ℤ)) / 2) *
                  (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                    if ∀ r : Fin R,
                        (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp : Fin (2 * R),
                        (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                          (∑ i ∈ w_A.1 sp, (2 * i + 1))
                          (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                          ⟨(I_A u).1 sp, rfl⟩ ⟨w_A.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                      (∏ sp : Fin (2 * R),
                        pfaffianList (cauchyPairEntry (fun w => (ζ w) ^ P))
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                              else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                              else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                    else 0) *
                  (∑ F_B : StrictPartPow (2 * R') E'_B.1,
                    if ∀ r : Fin R',
                        (∑ i ∈ F_B.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                        (∑ i ∈ F_B.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                      (∏ sp' : Fin (2 * R'),
                        (twoPt (∑ i ∈ F_B.1 sp', (2 * i + 1))
                          (∑ i ∈ w_B.1 sp', (2 * i + 1))
                          (∑ i ∈ (I_B u).1 sp', (2 * i + 1))
                          ⟨(I_B u).1 sp', rfl⟩ ⟨w_B.1 sp', rfl⟩ ⟨F_B.1 sp', rfl⟩ : K)) *
                      (∏ sp' : Fin (2 * R'),
                        pfaffianList (cauchyPairEntry ζ)
                          (cauchyVerts
                            (m := fun w => if w = u then ∑ i ∈ F_B.1 sp', (2 * i + 1)
                              else ∑ i ∈ (I_B w).1 sp', (2 * i + 1))
                            (fun w => if hw : w = u then ⟨F_B.1 sp', by simp [hw]⟩
                              else ⟨(I_B w).1 sp', by simp [hw]⟩)))
                    else 0)
                else 0) ∧
    -- (3d) Twin-paired seam arrival motion (kernel `K(t)`) over any field `K`
    (∀ (K : Type) [Field K] (m : ℕ) (t : Fin m → K) (_ht : Function.Injective t)
        (e_arr o_c : Fin m) (_hne : o_c ≠ e_arr)
        (seams : Finset (Fin m)) (_he : e_arr ∈ seams) (_ho : o_c ∉ seams)
        (L_A : ℕ) (_hL : 1 ≤ L_A) (J_0 : ℕ),
      let J_max_arr : Fin m → ℤ := fun u =>
        if u = o_c then (seams.card * (L_A - 1) : ℤ)
        else if u ∈ seams then -(L_A : ℤ) else -1
      ∃ w_arr : Fin m → ℤ → K,
        ∀ (R : ℕ) (E_A : Fin m → ℕ) (M_y : ℕ)
          (I_A : ∀ u : Fin m, StrictPartPow (2 * R) (E_A u))
          (y : StrictPartPow (2 * R) M_y),
          (∀ (u : Fin m) (r : Fin R),
            (∑ i ∈ (I_A u).1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ (I_A u).1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          (∀ r : Fin R,
            (∑ i ∈ y.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
            (∑ i ∈ y.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2) →
          let E_old : ℕ := E_A e_arr + M_y + 2 * J_0
          (∑ a : StrictPartPow (2 * R) E_old,
            (∏ sp : Fin (2 * R),
              (twoPt (∑ i ∈ a.1 sp, (2 * i + 1))
                (∑ i ∈ y.1 sp, (2 * i + 1))
                (∑ i ∈ (I_A e_arr).1 sp, (2 * i + 1))
                ⟨(I_A e_arr).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩ : K)) *
            (∏ sp : Fin (2 * R),
              pfaffianList (cauchyPairEntry t)
                (cauchyVerts
                  (m := fun w => if w = e_arr then ∑ i ∈ a.1 sp, (2 * i + 1)
                    else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                  (fun w => if hw : w = e_arr then ⟨a.1 sp, by simp [hw]⟩
                    else ⟨(I_A w).1 sp, by simp [hw]⟩)))) =
          ∑ u : Fin m,
            let B_cap : ℕ := Int.toNat ((E_A u + M_y : ℤ) + 2 * J_max_arr u)
            ∑ E'_A : Fin (B_cap + 1),
              if (E'_A.1 : ℤ) ≤ (E_A u + M_y : ℤ) + 2 * J_max_arr u ∧
                 E'_A.1 % 2 = (E_A u + M_y) % 2 then
                w_arr u (((E'_A.1 : ℤ) - (E_A u + M_y : ℤ)) / 2) *
                (∑ F_A : StrictPartPow (2 * R) E'_A.1,
                  if ∀ r : Fin R,
                      (∑ i ∈ F_A.1 ⟨2 * r.1, by omega⟩, (2 * i + 1)) % 2 =
                      (∑ i ∈ F_A.1 ⟨2 * r.1 + 1, by omega⟩, (2 * i + 1)) % 2 then
                    (∏ sp : Fin (2 * R),
                      (twoPt (∑ i ∈ F_A.1 sp, (2 * i + 1))
                        (∑ i ∈ y.1 sp, (2 * i + 1))
                        (∑ i ∈ (I_A u).1 sp, (2 * i + 1))
                        ⟨(I_A u).1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨F_A.1 sp, rfl⟩ : K)) *
                    (∏ sp : Fin (2 * R),
                      pfaffianList (cauchyPairEntry t)
                        (cauchyVerts
                          (m := fun w => if w = u then ∑ i ∈ F_A.1 sp, (2 * i + 1)
                            else ∑ i ∈ (I_A w).1 sp, (2 * i + 1))
                          (fun w => if hw : w = u then ⟨F_A.1 sp, by simp [hw]⟩
                            else ⟨(I_A w).1 sp, by simp [hw]⟩)))
                  else 0)
              else 0) :=
  ⟨SimpleOmega94.LocalConcStep3.part3a_schur_field,
   SimpleOmega94.LocalConcStep3.part3b_twoPt_odd_vanish,
   fun p _ K _ _ e_P m ζ hζ ζ_v hζv o_c seams ho L_cut hL =>
     SimpleOmega94.LocalConcStep3.part3c_direct_move p K e_P m ζ hζ ζ_v hζv o_c seams ho L_cut hL,
   fun K _ m t ht e_arr o_c hne seams he ho L_A hL J_0 =>
     SimpleOmega94.LocalConcStep3.part3d_seam_arrival K m t ht e_arr o_c hne seams he ho L_A hL J_0⟩

