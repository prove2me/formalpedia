-- Prove2me | solution 1 for SimpleOmega94.local_conc_step1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T14:07:15.004335+00:00
-- url     : https://prove2.me/submissions/cd1a5afb-473b-4811-b38e-694d09e783bd

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing
import Theorems.hex_e9.hex_c6.Thm_SimpleOmega94_cauchy_cluster_fusion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.LocalConcStep1

/-! ## Section 1: Pfaffian algebra and Step 1 (Seam transposition over `ℤ`) -/

section Step1

/-- Ordered sublist of `v : Fin n → α` at indices in `S : Finset (Fin n)`. -/
private def sublistVec {α : Type} {n : ℕ} (v : Fin n → α) (S : Finset (Fin n)) : List α :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map v

/-- Shuffle inversion count: pairs `(a ∈ S, b ∉ S)` with `b < a`. -/
private def subsetInv {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ a ∈ S, (Sᶜ.filter (fun b => b < a)).card

/-- Restriction of `S : Finset (Fin (n + 1))` to `Fin n` via `Fin.succ`. -/
private def tailSet {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  S.preimage Fin.succ (Fin.succ_injective n).injOn

/-- Restriction of `S : Finset (Fin (n + 1))` to `Fin n` via `j.succAbove`. -/
private def eraseSet {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Fin n) :=
  S.preimage j.succAbove (Fin.succAbove_right_injective).injOn

private lemma mem_tailSet {n : ℕ} {S : Finset (Fin (n + 1))} {i : Fin n} :
    i ∈ tailSet S ↔ i.succ ∈ S := Finset.mem_preimage

private lemma mem_eraseSet {n : ℕ} {S : Finset (Fin (n + 1))} {j : Fin (n + 1)} {i : Fin n} :
    i ∈ eraseSet S j ↔ j.succAbove i ∈ S := Finset.mem_preimage

private lemma tailSet_compl {n : ℕ} (S : Finset (Fin (n + 1))) :
    tailSet Sᶜ = (tailSet S)ᶜ := by ext i; simp [mem_tailSet]

private lemma eraseSet_compl {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    eraseSet Sᶜ j = (eraseSet S j)ᶜ := by ext i; simp [mem_eraseSet]

private lemma sublistVec_succ {α : Type} {n : ℕ} (v : Fin (n + 1) → α)
    (S : Finset (Fin (n + 1))) :
    sublistVec v S =
      if (0 : Fin (n + 1)) ∈ S then v 0 :: sublistVec (v ∘ Fin.succ) (tailSet S)
      else sublistVec (v ∘ Fin.succ) (tailSet S) := by
  unfold sublistVec
  rw [List.finRange_succ]
  simp only [List.filter_cons, decide_eq_true_eq]
  have hfn : ((fun i : Fin (n + 1) => decide (i ∈ S)) ∘ Fin.succ) =
      (fun i : Fin n => decide (i ∈ tailSet S)) := by
    funext i; simp [mem_tailSet]
  split_ifs with h0
  · simp only [List.map_cons]; congr 1
    rw [List.filter_map, List.map_map, hfn]
  · rw [List.filter_map, List.map_map, hfn]

private lemma card_tailSet {n : ℕ} (S : Finset (Fin (n + 1))) :
    S.card = (if (0 : Fin (n + 1)) ∈ S then 1 else 0) + (tailSet S).card := by
  have himg : S.erase 0 = (tailSet S).image Fin.succ := by
    ext x; simp only [Finset.mem_erase, Finset.mem_image, mem_tailSet]
    constructor
    · rintro ⟨hx0, hxS⟩
      exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hxS, Fin.succ_pred x hx0⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succ_ne_zero i, hi⟩
  have h1 : (S.erase 0).card = (tailSet S).card := by
    rw [himg, Finset.card_image_of_injective _ (Fin.succ_injective _)]
  by_cases h0 : (0 : Fin (n + 1)) ∈ S
  · rw [if_pos h0, ← h1]; have := Finset.card_erase_add_one h0; omega
  · rw [if_neg h0, zero_add, ← h1, Finset.erase_eq_of_notMem h0]

private lemma sublistVec_length {α : Type} {n : ℕ} (v : Fin n → α) (S : Finset (Fin n)) :
    (sublistVec v S).length = S.card := by
  induction n with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    subst hS; rfl
  | succ n ih =>
    rw [sublistVec_succ, card_tailSet]
    split_ifs <;> simp [ih, add_comm]

private lemma sublistVec_eraseIdx {α : Type} {n : ℕ} (v : Fin (n + 1) → α)
    (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) (hj : j ∉ S) :
    sublistVec v S = sublistVec (v ∘ j.succAbove) (eraseSet S j) := by
  unfold sublistVec
  have h1 : ((List.finRange (n + 1)).filter (fun i => decide (i ∈ S))) =
      ((List.finRange n).filter (fun i => decide (i ∈ eraseSet S j))).map j.succAbove := by
    have h_er : (List.finRange (n + 1)).eraseIdx j.1 = (List.finRange n).map j.succAbove := by
      apply List.ext_getElem
      · simp [List.length_eraseIdx, j.2]
      · intro k hk1 hk2
        simp only [List.getElem_eraseIdx, List.getElem_finRange, List.getElem_map]
        ext; simp only [Fin.succAbove]
        split_ifs with h1 h2 <;> simp [Fin.lt_def, Fin.castSucc] at * <;> omega
    have h_filt : (List.finRange (n + 1)).filter (fun i => decide (i ∈ S)) =
        ((List.finRange (n + 1)).eraseIdx j.1).filter (fun i => decide (i ∈ S)) := by
      have hsplit := List.take_append_drop j.1 (List.finRange (n + 1))
      have hdrop : (List.finRange (n + 1)).drop j.1 =
          j :: (List.finRange (n + 1)).drop (j.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [j.2])]; simp
      have herase : (List.finRange (n + 1)).eraseIdx j.1 =
          (List.finRange (n + 1)).take j.1 ++ (List.finRange (n + 1)).drop (j.1 + 1) :=
        List.eraseIdx_eq_take_drop_succ _ _
      conv_lhs => rw [← hsplit, hdrop]
      rw [herase, List.filter_append, List.filter_append, List.filter_cons]
      simp [hj]
    rw [h_filt, h_er, List.filter_map]
    congr 1; congr 1; funext i; simp [mem_eraseSet]
  rw [h1, List.map_map]

private lemma subsetInv_succ_notMem {n : ℕ} (S : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∉ S) :
    subsetInv S = subsetInv (tailSet S) + (tailSet S).card := by
  unfold subsetInv
  have hS : S = (tailSet S).image Fin.succ := by
    ext x; simp only [Finset.mem_image, mem_tailSet]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
      exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hx, Fin.succ_pred x hx0⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  conv_lhs => rw [hS, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective n h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : (Finset.image Fin.succ (tailSet S))ᶜ.filter (fun b => b < i.succ) =
      insert (0 : Fin (n + 1)) (((tailSet S)ᶜ.filter (fun b => b < i)).image Fin.succ) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_insert, Finset.mem_image,
      Finset.mem_image]
    constructor
    · rintro ⟨hxS, hxlt⟩
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · refine Or.inr ⟨x.pred hx0, ⟨?_, ?_⟩, Fin.succ_pred x hx0⟩
        · intro hmem; apply hxS; exact ⟨x.pred hx0, hmem, Fin.succ_pred x hx0⟩
        · exact Fin.lt_def.mpr (by
            have hlt := Fin.lt_def.mp hxlt
            have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
            simp only [Fin.val_pred, Fin.val_succ] at hlt ⊢; omega)
    · rintro (rfl | ⟨b, ⟨hb, hblt⟩, rfl⟩)
      · exact ⟨by simp [Fin.succ_ne_zero], Fin.succ_pos i⟩
      · exact ⟨by rintro ⟨c, hc, hce⟩; exact hb ((Fin.succ_injective n hce) ▸ hc),
          Fin.succ_lt_succ_iff.mpr hblt⟩
  rw [hfilt, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
    Finset.card_image_of_injective _ (Fin.succ_injective n)]

private lemma subsetInv_succ_mem {n : ℕ} (S : Finset (Fin (n + 1)))
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    subsetInv S = subsetInv (tailSet S) := by
  unfold subsetInv
  rw [← Finset.add_sum_erase _ _ h0]
  have h0_zero : (Sᶜ.filter (fun b => b < (0 : Fin (n + 1)))).card = 0 := by simp
  rw [h0_zero, zero_add]
  have herase : S.erase 0 = (tailSet S).image Fin.succ := by
    ext x; simp only [Finset.mem_erase, Finset.mem_image, mem_tailSet]
    constructor
    · rintro ⟨hx0, hxS⟩
      exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hxS, Fin.succ_pred x hx0⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succ_ne_zero i, hi⟩
  rw [herase, Finset.sum_image (fun _ _ _ _ h => Fin.succ_injective n h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : Sᶜ.filter (fun b => b < i.succ) =
      ((tailSet S)ᶜ.filter (fun b => b < i)).image Fin.succ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, mem_tailSet]
    constructor
    · rintro ⟨hxS, hxlt⟩
      have hx0 : x ≠ 0 := fun h => hxS (h ▸ h0)
      refine ⟨x.pred hx0, ⟨by simpa [Fin.succ_pred] using hxS, ?_⟩, Fin.succ_pred x hx0⟩
      exact Fin.lt_def.mpr (by
        have h1 := Fin.lt_def.mp hxlt
        have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h => hx0 (Fin.ext h))
        simp only [Fin.val_pred, Fin.val_succ] at h1 ⊢; omega)
    · rintro ⟨b, ⟨hb, hblt⟩, rfl⟩
      exact ⟨hb, Fin.succ_lt_succ_iff.mpr hblt⟩
  rw [hfilt, Finset.card_image_of_injective _ (Fin.succ_injective n)]

private lemma subsetInv_erase_mem {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1))
    (hj : j ∈ S) :
    subsetInv S = subsetInv (eraseSet S j) + (Sᶜ.filter (fun b => b < j)).card := by
  unfold subsetInv
  rw [← Finset.add_sum_erase _ _ hj, add_comm]
  congr 1
  have her : S.erase j = (eraseSet S j).image j.succAbove := by
    ext x; simp only [Finset.mem_erase, Finset.mem_image, mem_eraseSet]
    constructor
    · rintro ⟨hxj, hxS⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨i, hxS, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succAbove_ne j i, hi⟩
  rw [her, Finset.sum_image (fun _ _ _ _ h => Fin.succAbove_right_injective h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilt : Sᶜ.filter (fun b => b < j.succAbove i) =
      ((eraseSet S j)ᶜ.filter (fun b => b < i)).image j.succAbove := by
    ext x; simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_image, mem_eraseSet]
    constructor
    · rintro ⟨hxS, hxlt⟩
      have hxj : x ≠ j := fun h => hxS (h ▸ hj)
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hxj
      exact ⟨b, ⟨hxS, (Fin.succAbove_lt_succAbove_iff (p := j)).mp hxlt⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hblt⟩, rfl⟩
      exact ⟨hb, (Fin.succAbove_lt_succAbove_iff (p := j)).mpr hblt⟩
  rw [hfilt, Finset.card_image_of_injective _ Fin.succAbove_right_injective]

/-! ### Clean `List.ofFn`-based Pfaffian identities -/

private lemma pfaffianList_odd {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ l : List α, l.length % 2 = 1 → pfaffianList M l = 0 := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro hodd
    cases l with
    | nil => simp at hn; omega
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [pfaffianList]
        apply Finset.sum_eq_zero; intro j _
        have hj : j.1 < (b :: tl).length := j.2
        have hn2 : 2 ≤ n := by simp at hn; omega
        have hlen : ((b :: tl).eraseIdx j.1).length = n - 2 := by
          simp only [List.length_eraseIdx, List.length_cons] at hn hj ⊢
          rw [if_pos hj]; omega
        rw [ih (n - 2) (by omega) _ hlen (by omega), mul_zero]

private lemma pfaffianList_neg {α R : Type} [CommRing R] (M : α → α → R) :
    ∀ l : List α, pfaffianList (fun x y => - M x y) l =
      (-1 : R) ^ (l.length / 2) * pfaffianList M l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil =>
      have : n = 0 := by simpa using hn.symm
      subst this; simp [pfaffianList]
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [pfaffianList, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        have hj : j.1 < (b :: tl).length := j.2
        have hn2 : 2 ≤ n := by simp at hn; omega
        have hlen : ((b :: tl).eraseIdx j.1).length = n - 2 := by
          simp only [List.length_eraseIdx, List.length_cons] at hn hj ⊢
          rw [if_pos hj]; omega
        rw [ih (n - 2) (by omega) _ hlen]
        have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]; ring

private lemma pfaffianList_map_ringHom {α R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : α → α → R) :
    ∀ l : List α, φ (pfaffianList M l) = pfaffianList (fun x y => φ (M x y)) l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [pfaffianList]
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [pfaffianList, map_sum, map_mul, map_pow, map_neg, map_one]
        apply Finset.sum_congr rfl; intro j _
        have hj : j.1 < (b :: tl).length := j.2
        have hn2 : 2 ≤ n := by simp at hn; omega
        have hlen : ((b :: tl).eraseIdx j.1).length = n - 2 := by
          simp only [List.length_eraseIdx, List.length_cons] at hn hj ⊢
          rw [if_pos hj]; omega
        rw [ih (n - 2) (by omega) _ hlen]

private lemma pfaffianList_congr {α R : Type} [CommRing R] {M₁ M₂ : α → α → R}
    (l : List α) (h : ∀ x ∈ l, ∀ y ∈ l, M₁ x y = M₂ x y) :
    pfaffianList M₁ l = pfaffianList M₂ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [pfaffianList]
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [pfaffianList]
        apply Finset.sum_congr rfl; intro j _
        have hmem_j : (b :: tl).get j ∈ a :: b :: tl :=
          List.mem_cons_of_mem a (List.get_mem (b :: tl) j)
        have hM := h a List.mem_cons_self _ hmem_j
        have hj : j.1 < (b :: tl).length := j.2
        have hn2 : 2 ≤ n := by simp at hn; omega
        have hlen : ((b :: tl).eraseIdx j.1).length = n - 2 := by
          simp only [List.length_eraseIdx, List.length_cons] at hn hj ⊢
          rw [if_pos hj]; omega
        have hsub : ∀ x ∈ (b :: tl).eraseIdx j.1, ∀ y ∈ (b :: tl).eraseIdx j.1,
            M₁ x y = M₂ x y := fun x hx y hy =>
          h x (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hx))
            y (List.mem_cons_of_mem a (List.mem_of_mem_eraseIdx hy))
        rw [hM, ih (n - 2) (by omega) _ hsub hlen]

private lemma pfaffianList_map {α β R : Type} [CommRing R] (M : β → β → R) (φ : α → β) :
    ∀ l : List α, pfaffianList M (l.map φ) = pfaffianList (fun x y => M (φ x) (φ y)) l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [pfaffianList]
    | cons a rest =>
      cases rest with
      | nil => simp [pfaffianList]
      | cons b tl =>
        simp only [List.map_cons, pfaffianList]
        refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun j => ?_
        have hget : (φ b :: tl.map φ).get j = φ ((b :: tl).get (finCongr (by simp) j)) := by
          simp only [List.get_eq_getElem]
          have h1 : (φ b :: tl.map φ)[j.1]'j.2 = ((b :: tl).map φ)[j.1]'(by simpa using j.2) := rfl
          rw [h1, List.getElem_map]; rfl
        rw [hget]
        congr 1
        have h2 : (φ b :: tl.map φ).eraseIdx j.1 = ((b :: tl).eraseIdx j.1).map φ :=
          List.eraseIdx_map φ (b :: tl) j.1
        rw [h2]
        have hj : j.1 < (b :: tl).length := by simpa using j.2
        have hn2 : 2 ≤ n := by simp at hn; omega
        have hlen : ((b :: tl).eraseIdx j.1).length = n - 2 := by
          simp only [List.length_eraseIdx, List.length_cons] at hn hj ⊢
          rw [if_pos hj]; omega
        exact ih (n - 2) (by omega) _ hlen

/-- Core one-step expansion of `pfaffianList M (List.ofFn f)` for `f : Fin (m + 2) → α`. -/
private lemma pfaffianList_ofFn_add2 {α R : Type} [CommRing R] (M : α → α → R)
    {m : ℕ} (f : Fin (m + 2) → α) :
    pfaffianList M (List.ofFn f) =
      ∑ j : Fin (m + 1), (-1 : R) ^ j.1 * M (f 0) (f j.succ) *
        pfaffianList M (List.ofFn (fun k : Fin m => f (j.succAbove k).succ)) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp only [pfaffianList]
  have h1 : f (0 : Fin (m + 1)).succ :: List.ofFn (fun i : Fin m => f i.succ.succ) =
      List.ofFn (fun i : Fin (m + 1) => f i.succ) := (List.ofFn_succ (f := fun i : Fin (m + 1) => f i.succ)).symm
  have hlen : (f (0 : Fin (m + 1)).succ :: List.ofFn (fun i : Fin m => f i.succ.succ)).length = m + 1 := by
    simp
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
  let j' : Fin (m + 1) := finCongr hlen j
  have hget : (f (0 : Fin (m + 1)).succ :: List.ofFn (fun i : Fin m => f i.succ.succ)).get j = f j'.succ := by
    simp only [List.get_eq_getElem]
    have h0 : (f (0 : Fin (m + 1)).succ :: List.ofFn (fun i : Fin m => f i.succ.succ))[j.1]'j.2 =
        (List.ofFn (fun i : Fin (m + 1) => f i.succ))[j'.1]'(by simp [j'.2]) := by
      simp only [h1]; rfl
    rw [h0, List.getElem_ofFn]
  have her : (f (0 : Fin (m + 1)).succ :: List.ofFn (fun i : Fin m => f i.succ.succ)).eraseIdx j.1 =
      List.ofFn (fun k : Fin m => f (j'.succAbove k).succ) := by
    rw [show j.1 = j'.1 from rfl, h1]
    apply List.ext_getElem
    · simp [List.length_eraseIdx, j'.2]
    · intro k hk1 hk2
      simp only [List.getElem_eraseIdx, List.getElem_ofFn]
      split_ifs with hlt
      · exact congrArg (fun x : Fin (m + 1) => f x.succ)
          (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
      · exact congrArg (fun x : Fin (m + 1) => f x.succ)
          (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
  rw [hget, her]; rfl

/-- Helper: `List.ofFn (fun i => i) = List.finRange n`. -/
private lemma ofFn_id_eq_finRange (n : ℕ) : List.ofFn (id : Fin n → Fin n) = List.finRange n := by
  apply List.ext_getElem <;> simp

/-- Multilinearity of `pfaffianList` under `M_new i j = ∑ a b, c i a * c j b * M a b`. -/
private lemma pfaffianList_multilinearity {β R : Type} [CommRing R] [Fintype β]
    (M : β → β → R) :
    ∀ (n : ℕ) (c : Fin n → β → R),
      pfaffianList (fun i j : Fin n => ∑ a : β, ∑ b : β, c i a * c j b * M a b)
        (List.finRange n) =
      ∑ f : Fin n → β, (∏ i : Fin n, c i (f i)) * pfaffianList M (List.ofFn f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c
    match n with
    | 0 => simp [pfaffianList]
    | 1 =>
      have h1 : List.finRange 1 = [0] := by decide
      rw [h1]; simp [pfaffianList]
    | m + 2 =>
      let M' : Fin (m + 2) → Fin (m + 2) → R :=
        fun i j => ∑ a : β, ∑ b : β, c i a * c j b * M a b
      change pfaffianList M' (List.finRange (m + 2)) = _
      rw [← ofFn_id_eq_finRange, pfaffianList_ofFn_add2]
      have hLHS : ∀ j : Fin (m + 1),
          pfaffianList M' (List.ofFn (fun k : Fin m => (j.succAbove k).succ)) =
            ∑ g : Fin m → β, (∏ k : Fin m, c (j.succAbove k).succ (g k)) *
              pfaffianList M (List.ofFn g) := by
        intro j
        have hmap : List.ofFn (fun k : Fin m => (j.succAbove k).succ) =
            (List.finRange m).map (fun k => (j.succAbove k).succ) := by
          rw [List.ofFn_eq_map]
        rw [hmap, pfaffianList_map]
        exact ih m (by omega) (fun k => c (j.succAbove k).succ)
      simp_rw [id_eq, hLHS]
      symm
      simp_rw [pfaffianList_ofFn_add2 M, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let e : (Fin (m + 2) → β) ≃ β × β × (Fin m → β) :=
        { toFun := fun f => (f 0, f j.succ, fun k => f (j.succAbove k).succ)
          invFun := fun ⟨a, b, g⟩ => Fin.cases a (j.insertNth b g)
          left_inv := fun f => by
            funext i
            refine Fin.cases (by simp) (fun i' => ?_) i
            simp only [Fin.cases_succ]
            by_cases hij : i' = j
            · subst hij; simp
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simp
          right_inv := fun ⟨a, b, g⟩ => by
            simp only [Fin.cases_zero, Fin.cases_succ, Fin.insertNth_apply_same, Prod.mk.injEq,
              true_and]
            funext k; simp }
      rw [Fintype.sum_equiv e
        (fun f : Fin (m + 2) → β =>
          (∏ i : Fin (m + 2), c i (f i)) * ((-1 : R) ^ j.1 * M (f 0) (f j.succ) *
            pfaffianList M (List.ofFn fun k : Fin m => f (j.succAbove k).succ)))
        (fun x => (∏ i : Fin (m + 2), c i (e.symm x i)) * ((-1 : R) ^ j.1 * M (e.symm x 0) (e.symm x j.succ) *
            pfaffianList M (List.ofFn fun k : Fin m => e.symm x (j.succAbove k).succ)))
        (fun f => by rw [e.symm_apply_apply])]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hRHS_exp :
          (∑ g : Fin m → β, (-1 : R) ^ j.1 * M' 0 j.succ *
            ((∏ k : Fin m, c (j.succAbove k).succ (g k)) * pfaffianList M (List.ofFn g))) =
          ∑ a : β, ∑ b : β, ∑ g : Fin m → β,
            (-1 : R) ^ j.1 * (c 0 a * c j.succ b * M a b) *
              ((∏ k : Fin m, c (j.succAbove k).succ (g k)) * pfaffianList M (List.ofFn g)) := by
        have h1 : ∀ g : Fin m → β,
            (-1 : R) ^ j.1 * M' 0 j.succ *
              ((∏ k : Fin m, c (j.succAbove k).succ (g k)) * pfaffianList M (List.ofFn g)) =
            ∑ a : β, ∑ b : β,
              (-1 : R) ^ j.1 * (c 0 a * c j.succ b * M a b) *
                ((∏ k : Fin m, c (j.succAbove k).succ (g k)) * pfaffianList M (List.ofFn g)) := by
          intro g; dsimp only [M']
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hRHS_exp]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun g _ => ?_
      have hprod : (∏ i : Fin (m + 2), c i (e.symm (a, b, g) i)) =
          c 0 a * c j.succ b * ∏ k : Fin m, c (j.succAbove k).succ (g k) := by
        rw [Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_symm_mk, Fin.cases_zero, Fin.cases_succ]
        rw [Fin.prod_univ_succAbove _ j]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
      have h0 : e.symm (a, b, g) 0 = a := rfl
      have h1 : e.symm (a, b, g) j.succ = b := by simp [e]
      have hg : (fun k : Fin m => e.symm (a, b, g) (j.succAbove k).succ) = g := by
        funext k; simp [e]
      rw [hprod, h0, h1, hg]; ring

/-- Two-level expansion of `pfaffianList M (x :: y :: List.ofFn tl)` on `tl : Fin m → α`. -/
private lemma pfaffianList_expand2 {α R : Type} [CommRing R] (M : α → α → R)
    {m : ℕ} (x y : α) (tl : Fin m → α) :
    pfaffianList M (x :: y :: List.ofFn tl) =
      M x y * pfaffianList M (List.ofFn tl) +
      ∑ k : Fin m, ∑ l : Fin m,
        if _hlt : l.1 < k.1 then
          (-1 : R) ^ (k.1 + 1 + l.1) * M x (tl k) * M y (tl l) *
            pfaffianList M (((List.ofFn tl).eraseIdx k.1).eraseIdx l.1)
        else if _hgt : k.1 < l.1 then
          (-1 : R) ^ (k.1 + l.1) * M x (tl k) * M y (tl l) *
            pfaffianList M (((List.ofFn tl).eraseIdx k.1).eraseIdx (l.1 - 1))
        else 0 := by
  let f : Fin (m + 2) → α := Fin.cases x (Fin.cases y tl)
  have hf : List.ofFn f = x :: y :: List.ofFn tl := by
    rw [List.ofFn_succ, List.ofFn_succ]; rfl
  rw [← hf, pfaffianList_ofFn_add2, Fin.sum_univ_succ]
  simp only [f, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, pow_zero, one_mul]
  have htail0 : (fun k : Fin m => Fin.cases y tl ((0 : Fin (m + 1)).succAbove k)) = tl := by
    funext k; simp
  rw [htail0]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    -- Expand pfaffianList M (List.ofFn (fun i => Fin.cases y tl (k.succ.succAbove i)))
    have hfun : (fun i : Fin (m' + 1) => Fin.cases y tl (k.succ.succAbove i)) =
        Fin.cases y (fun r : Fin m' => tl (k.succAbove r)) := by
      funext i; refine Fin.cases ?_ (fun r => ?_) i
      · simp [Fin.succAbove]
      · simp only [Fin.cases_succ]
        have hsa : k.succ.succAbove r.succ = (k.succAbove r).succ := by
          ext; simp only [Fin.succAbove, Fin.val_succ, Fin.lt_def, Fin.castSucc]
          split_ifs <;> simp at * <;> omega
        rw [hsa, Fin.cases_succ]
    rw [hfun]
    cases m' with
    | zero =>
      simp only [List.ofFn_succ, List.ofFn_zero, pfaffianList, mul_zero]
      symm; apply Finset.sum_eq_zero; intro l _
      have : k.1 = l.1 := by omega
      simp
    | succ m'' =>
      let g : Fin (m'' + 2) → α := Fin.cases y (fun r : Fin (m'' + 1) => tl (k.succAbove r))
      change (-1 : R) ^ k.succ.1 * M x (tl k) * pfaffianList M (List.ofFn g) = _
      rw [pfaffianList_ofFn_add2 M g, Finset.mul_sum]
      symm
      rw [Fin.sum_univ_succAbove _ k]
      simp only [lt_irrefl, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hg0 : g 0 = y := rfl
      have hgr : g r.succ = tl (k.succAbove r) := rfl
      have hsub_er : ∀ (i : Fin (m'' + 2)) (j : Fin (m'' + 1)),
          List.ofFn (fun s : Fin m'' => tl (i.succAbove (j.succAbove s))) =
          ((List.ofFn tl).eraseIdx i.1).eraseIdx j.1 := by
        intro i j
        have her1 : (List.ofFn tl).eraseIdx i.1 = List.ofFn (fun u : Fin (m'' + 1) => tl (i.succAbove u)) := by
          apply List.ext_getElem
          · simp [List.length_eraseIdx, i.2]
          · intro s hs1 hs2
            simp only [List.getElem_eraseIdx, List.getElem_ofFn]
            split_ifs with hlt
            · exact congrArg tl (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
            · exact congrArg tl (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
        rw [her1]
        apply List.ext_getElem
        · simp [List.length_eraseIdx, j.2]
        · intro s hs1 hs2
          simp only [List.getElem_eraseIdx, List.getElem_ofFn]
          split_ifs with hlt
          · exact congrArg (fun u => tl (i.succAbove u)) (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
          · exact congrArg (fun u => tl (i.succAbove u)) (by ext; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hlt])
      have hrem : List.ofFn (fun s : Fin m'' => g (r.succAbove s).succ) =
          ((List.ofFn tl).eraseIdx k.1).eraseIdx r.1 := hsub_er k r
      rw [hg0, hgr, hrem]
      by_cases hrk : r.1 < k.1
      · have hval : (k.succAbove r).1 = r.1 := by
          simp [Fin.succAbove, Fin.lt_def, hrk]
        rw [dif_pos (by omega), hval, Fin.val_succ, pow_add]; ring
      · have hval : (k.succAbove r).1 = r.1 + 1 := by
          simp [Fin.succAbove, Fin.lt_def, hrk]
        rw [dif_neg (by omega), dif_pos (by omega), hval, Nat.add_sub_cancel, Fin.val_succ]
        have hexp : (-1 : R) ^ (k.1 + (r.1 + 1)) = (-1 : R) ^ (k.1 + 1) * (-1 : R) ^ r.1 := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]; ring

private lemma eraseIdx_comm {α : Type} (l : List α) (i j : ℕ) (hij : i < j) (hj : j < l.length) :
    (l.eraseIdx j).eraseIdx i = (l.eraseIdx i).eraseIdx (j - 1) := by
  have hi : i < l.length := by omega
  apply List.ext_getElem
  · simp only [List.length_eraseIdx, if_pos hj, if_pos hi, if_pos (by omega : i < l.length - 1),
      if_pos (by omega : j - 1 < l.length - 1)]
  · intro r hr1 hr2
    simp only [List.getElem_eraseIdx]
    split_ifs <;> congr 1 <;> omega

/-- Swapping the first two elements negates the Pfaffian of an alternating matrix. -/
private lemma pfaffianList_swap_head {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (a b : α) (tl : List α) :
    pfaffianList M (a :: b :: tl) = - pfaffianList M (b :: a :: tl) := by
  have htl : tl = List.ofFn tl.get := by apply List.ext_getElem <;> simp
  rw [htl, pfaffianList_expand2 M a b tl.get, pfaffianList_expand2 M b a tl.get, hskew b a]
  rw [neg_add, neg_mul]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlt : l.1 < k.1
  · have hngt : ¬ (k.1 < l.1) := by omega
    simp only [dif_pos hlt, dif_neg hngt]
    rw [eraseIdx_comm (List.ofFn tl.get) l.1 k.1 hlt (by simp [k.2]),
      show k.1 + 1 + l.1 = (l.1 + k.1) + 1 by omega, pow_succ]; ring
  · by_cases hgt : k.1 < l.1
    · simp only [dif_neg hlt, dif_pos hgt]
      rw [← eraseIdx_comm (List.ofFn tl.get) k.1 l.1 hgt (by simp [l.2]),
        show l.1 + 1 + k.1 = (k.1 + l.1) + 1 by omega, pow_succ]; ring
    · simp only [dif_neg hlt, dif_neg hgt, neg_zero]

/-- Equal adjacent head elements give Pfaffian `0` (works in any characteristic). -/
private lemma pfaffianList_dup_head {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) (a : α) (tl : List α) :
    pfaffianList M (a :: a :: tl) = 0 := by
  have htl : tl = List.ofFn tl.get := by apply List.ext_getElem <;> simp
  rw [htl, pfaffianList_expand2 M a a tl.get, hdiag a, zero_mul, zero_add]
  let F : Fin tl.length → Fin tl.length → R := fun k l =>
    if hlt : l.1 < k.1 then
      (-1 : R) ^ (k.1 + 1 + l.1) * M a (tl.get k) * M a (tl.get l) *
        pfaffianList M (((List.ofFn tl.get).eraseIdx k.1).eraseIdx l.1)
    else if hgt : k.1 < l.1 then
      (-1 : R) ^ (k.1 + l.1) * M a (tl.get k) * M a (tl.get l) *
        pfaffianList M (((List.ofFn tl.get).eraseIdx k.1).eraseIdx (l.1 - 1))
    else 0
  have hanti : ∀ k l, F k l = - F l k := by
    intro k l; dsimp only [F]
    by_cases hlt : l.1 < k.1
    · rw [dif_pos hlt, dif_neg (by omega), dif_pos hlt,
        eraseIdx_comm (List.ofFn tl.get) l.1 k.1 hlt (by simp [k.2])]
      rw [show k.1 + 1 + l.1 = (l.1 + k.1) + 1 by omega, pow_succ]; ring
    · by_cases hgt : k.1 < l.1
      · rw [dif_neg hlt, dif_pos hgt, dif_pos hgt,
          ← eraseIdx_comm (List.ofFn tl.get) k.1 l.1 hgt (by simp [l.2])]
        rw [show l.1 + 1 + k.1 = (k.1 + l.1) + 1 by omega, pow_succ]; ring
      · rw [dif_neg hlt, dif_neg hgt, dif_neg hgt, dif_neg hlt, neg_zero]
  change ∑ k : Fin tl.length, ∑ l : Fin tl.length, F k l = 0
  have hsplit : (∑ k : Fin tl.length, ∑ l : Fin tl.length, F k l) =
      (∑ k : Fin tl.length, ∑ l ∈ Finset.univ.filter (fun l : Fin tl.length => l.1 < k.1), F k l) +
      (∑ k : Fin tl.length, ∑ l ∈ Finset.univ.filter (fun l : Fin tl.length => k.1 < l.1), F k l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdisj : Disjoint (Finset.univ.filter (fun l : Fin tl.length => l.1 < k.1))
        (Finset.univ.filter (fun l : Fin tl.length => k.1 < l.1)) := by
      rw [Finset.disjoint_filter]; intro l _ h1 h2; omega
    rw [← Finset.sum_union hdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hl
    dsimp only [F]; rw [dif_neg hl.1, dif_neg hl.2]
  rw [hsplit]
  have hswap :
      (∑ k : Fin tl.length, ∑ l ∈ Finset.univ.filter (fun l : Fin tl.length => k.1 < l.1), F k l) =
      - (∑ k : Fin tl.length, ∑ l ∈ Finset.univ.filter (fun l : Fin tl.length => l.1 < k.1), F k l) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k.1 < l.1
    · rw [if_pos h, if_pos h, hanti k l]
    · rw [if_neg h, if_neg h]; ring
  rw [hswap, add_neg_cancel]

/-- Swapping two adjacent elements anywhere in `l` negates the Pfaffian. -/
private lemma pfaffianList_swap_adj {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (pre : List α) (a b : α) (post : List α) :
    pfaffianList M (pre ++ a :: b :: post) = - pfaffianList M (pre ++ b :: a :: post) := by
  induction hn : pre.length using Nat.strong_induction_on generalizing pre post with
  | _ n ih =>
    cases pre with
    | nil => exact pfaffianList_swap_head hskew a b post
    | cons x rest =>
      let L1 := rest ++ a :: b :: post
      let L2 := rest ++ b :: a :: post
      let m := rest.length
      let k := m + post.length
      let f1 : Fin (k + 3) → α := fun i =>
        if h0 : i.1 = 0 then x else L1[i.1 - 1]'(by simp [L1, m, k]; omega)
      let f2 : Fin (k + 3) → α := fun i =>
        if h0 : i.1 = 0 then x else L2[i.1 - 1]'(by simp [L2, m, k]; omega)
      have hf1 : List.ofFn f1 = (x :: rest) ++ a :: b :: post := by
        apply List.ext_getElem
        · simp [k, m]; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp [f1]
          | succ i' =>
            simp only [List.getElem_ofFn, f1, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            rfl
      have hf2 : List.ofFn f2 = (x :: rest) ++ b :: a :: post := by
        apply List.ext_getElem
        · simp [k, m]; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp [f2]
          | succ i' =>
            simp only [List.getElem_ofFn, f2, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
            rfl
      rw [← hf1, ← hf2, pfaffianList_ofFn_add2 M f1, pfaffianList_ofFn_add2 M f2,
        ← Finset.sum_neg_distrib]
      let idxA : Fin (k + 2) := ⟨m, by omega⟩
      let idxB : Fin (k + 2) := ⟨m + 1, by omega⟩
      refine Fintype.sum_equiv (Equiv.swap idxA idxB) _ _ fun j => ?_
      have hfn_er1 : List.ofFn (fun r : Fin (k + 1) => f1 (j.succAbove r).succ) = L1.eraseIdx j.1 := by
        have hlenL1 : L1.length = k + 2 := by simp [L1, m, k]; omega
        apply List.ext_getElem
        · simp [List.length_eraseIdx, hlenL1]
        · intro r hr1 hr2
          simp only [List.getElem_ofFn, f1, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_eraseIdx]
          have hrk : r < k + 1 := by simpa using hr1
          have hval : (j.succAbove ⟨r, hrk⟩).1 = if r < j.1 then r else r + 1 := by
            simp only [Fin.succAbove]
            split_ifs with h1 <;> simp [Fin.lt_def, Fin.castSucc] at h1 ⊢ <;> omega
          generalize_proofs hp1 hp2
          simp only [hval]; split_ifs <;> rfl
      have hfn_er2 : List.ofFn (fun r : Fin (k + 1) => f2 ((Equiv.swap idxA idxB j).succAbove r).succ) =
          L2.eraseIdx (Equiv.swap idxA idxB j).1 := by
        have hlenL2 : L2.length = k + 2 := by simp [L2, m, k]; omega
        apply List.ext_getElem
        · simp [List.length_eraseIdx, hlenL2]
        · intro r hr1 hr2
          simp only [List.getElem_ofFn, f2, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceDIte, Nat.add_sub_cancel, List.getElem_eraseIdx]
          have hrk : r < k + 1 := by simpa using hr1
          have hval : ((Equiv.swap idxA idxB j).succAbove ⟨r, hrk⟩).1 =
              if r < (Equiv.swap idxA idxB j).1 then r else r + 1 := by
            simp only [Fin.succAbove]
            split_ifs with h1 <;> simp [Fin.lt_def, Fin.castSucc] at h1 ⊢ <;> omega
          generalize_proofs hp1 hp2
          simp only [hval]; split_ifs <;> rfl
      have hf10 : f1 0 = x := rfl
      have hf20 : f2 0 = x := rfl
      have hf1j : f1 j.succ = L1[j.1]'(by simp [L1, m, k]; omega) := by simp [f1]
      have hf2j : f2 (Equiv.swap idxA idxB j).succ =
          L2[(Equiv.swap idxA idxB j).1]'(by simp [L2, m, k]; omega) := by simp [f2]
      rw [hfn_er1, hfn_er2, hf10, hf20, hf1j, hf2j]
      by_cases hja : j = idxA
      · subst hja
        have hs : Equiv.swap idxA idxB idxA = idxB := Equiv.swap_apply_left _ _
        simp only [hs, idxA, idxB]
        have hg1 : L1[m]'(by simp [L1, m]) = a := by simp [L1, m, List.getElem_append_right]
        have hg2 : L2[m + 1]'(by simp [L2, m]) = a := by simp [L2, m, List.getElem_append_right]
        have he1 : L1.eraseIdx m = rest ++ b :: post := by
          simp [L1, m, List.eraseIdx_append_of_length_le]
        have he2 : L2.eraseIdx (m + 1) = rest ++ b :: post := by
          simp [L2, m, List.eraseIdx_append_of_length_le]
        rw [hg1, hg2, he1, he2, pow_succ]; ring
      · by_cases hjb : j = idxB
        · subst hjb
          have hs : Equiv.swap idxA idxB idxB = idxA := Equiv.swap_apply_right _ _
          simp only [hs, idxA, idxB]
          have hg1 : L1[m + 1]'(by simp [L1, m]) = b := by simp [L1, m, List.getElem_append_right]
          have hg2 : L2[m]'(by simp [L2, m]) = b := by simp [L2, m, List.getElem_append_right]
          have he1 : L1.eraseIdx (m + 1) = rest ++ a :: post := by
            simp [L1, m, List.eraseIdx_append_of_length_le]
          have he2 : L2.eraseIdx m = rest ++ a :: post := by
            simp [L2, m, List.eraseIdx_append_of_length_le]
          rw [hg1, hg2, he1, he2, pow_succ]; ring
        · have hs : Equiv.swap idxA idxB j = j := Equiv.swap_apply_of_ne_of_ne hja hjb
          simp only [hs]
          have hjne1 : j.1 ≠ m := fun h => hja (Fin.ext h)
          have hjne2 : j.1 ≠ m + 1 := fun h => hjb (Fin.ext h)
          by_cases hjlt : j.1 < m
          · have hg1 : L1[j.1]'(by simp [L1, m, k]; omega) = rest[j.1]'hjlt := by
              simp [L1, List.getElem_append_left hjlt]
            have hg2 : L2[j.1]'(by simp [L2, m, k]; omega) = rest[j.1]'hjlt := by
              simp [L2, List.getElem_append_left hjlt]
            have he1 : L1.eraseIdx j.1 = rest.eraseIdx j.1 ++ a :: b :: post :=
              List.eraseIdx_append_of_lt_length hjlt _
            have he2 : L2.eraseIdx j.1 = rest.eraseIdx j.1 ++ b :: a :: post :=
              List.eraseIdx_append_of_lt_length hjlt _
            rw [hg1, hg2, he1, he2]
            have hle : (rest.eraseIdx j.1).length = n - 2 := by
              simp only [List.length_eraseIdx, List.length_cons] at hn ⊢
              rw [if_pos hjlt]; omega
            have hn2 : 2 ≤ n := by simp at hn; omega
            rw [ih (n - 2) (by omega) _ _ hle]; ring
          · have hjgt : m + 2 ≤ j.1 := by omega
            have hpos_p : j.1 - m - 2 < post.length := by omega
            have hg1 : L1[j.1]'(by simp [L1, m, k]; omega) = post[j.1 - m - 2]'hpos_p := by
              simp only [L1]
              rw [List.getElem_append_right (by omega : rest.length ≤ j.1)]
              have hk' : j.1 - rest.length = (j.1 - m - 2) + 2 := by omega
              generalize_proofs hp1; simp only [hk']; rfl
            have hg2 : L2[j.1]'(by simp [L2, m, k]; omega) = post[j.1 - m - 2]'hpos_p := by
              simp only [L2]
              rw [List.getElem_append_right (by omega : rest.length ≤ j.1)]
              have hk' : j.1 - rest.length = (j.1 - m - 2) + 2 := by omega
              generalize_proofs hp1; simp only [hk']; rfl
            have he1 : L1.eraseIdx j.1 = rest ++ a :: b :: post.eraseIdx (j.1 - m - 2) := by
              simp only [L1]
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have hk' : j.1 - rest.length = (j.1 - m - 2) + 2 := by omega
              rw [hk']; rfl
            have he2 : L2.eraseIdx j.1 = rest ++ b :: a :: post.eraseIdx (j.1 - m - 2) := by
              simp only [L2]
              rw [List.eraseIdx_append_of_length_le (by omega)]
              have hk' : j.1 - rest.length = (j.1 - m - 2) + 2 := by omega
              rw [hk']; rfl
            rw [hg1, hg2, he1, he2]
            have hlr : rest.length = n - 1 := by simp at hn; omega
            have hn1 : 1 ≤ n := by simp at hn; omega
            rw [ih (n - 1) (by omega) _ _ hlr]; ring

/-- Moving one element left across `p2` multiplies Pfaffian by `(-1) ^ p2.length`. -/
private lemma pfaffianList_move_left {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (p1 p2 : List α) (a : α) (q : List α) :
    pfaffianList M (p1 ++ p2 ++ a :: q) =
      (-1 : R) ^ p2.length * pfaffianList M (p1 ++ a :: p2 ++ q) := by
  induction p2 generalizing p1 with
  | nil => simp
  | cons y ry ih =>
    rw [show p1 ++ (y :: ry) ++ a :: q = (p1 ++ [y]) ++ ry ++ a :: q by simp [List.append_assoc]]
    rw [ih (p1 ++ [y])]
    rw [show (p1 ++ [y]) ++ a :: ry ++ q = p1 ++ y :: a :: (ry ++ q) by simp [List.append_assoc]]
    rw [pfaffianList_swap_adj hskew p1 y a (ry ++ q)]
    rw [show p1 ++ a :: y :: (ry ++ q) = p1 ++ a :: (y :: ry) ++ q by simp [List.append_assoc]]
    simp only [List.length_cons, pow_succ]; ring

/-- Swapping two adjacent blocks in the middle multiplies Pfaffian by `(-1) ^ (u.length * v.length)`. -/
private lemma pfaffianList_swap_blocks_mid {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (p u v q : List α) :
    pfaffianList M (p ++ u ++ v ++ q) =
      (-1 : R) ^ (u.length * v.length) * pfaffianList M (p ++ v ++ u ++ q) := by
  induction v generalizing p with
  | nil => simp
  | cons b r ih =>
    rw [show p ++ u ++ (b :: r) ++ q = p ++ u ++ b :: (r ++ q) by simp [List.append_assoc]]
    rw [pfaffianList_move_left hskew p u b (r ++ q)]
    rw [show p ++ b :: u ++ (r ++ q) = (p ++ [b]) ++ u ++ r ++ q by simp [List.append_assoc]]
    rw [ih (p ++ [b])]
    rw [show (p ++ [b]) ++ r ++ u ++ q = p ++ (b :: r) ++ u ++ q by simp [List.append_assoc]]
    simp only [List.length_cons, mul_add, mul_one, pow_add]; ring

/-- Swapping two blocks `u ++ v` to `v ++ u` multiplies Pfaffian by `(-1) ^ (u.length * v.length)`. -/
private lemma pfaffianList_append_comm {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (u v : List α) :
    pfaffianList M (u ++ v) = (-1 : R) ^ (u.length * v.length) * pfaffianList M (v ++ u) := by
  simpa using pfaffianList_swap_blocks_mid hskew [] u v []

/-- Helper splitting `List.ofFn u` at two indices `i < j`. -/
private lemma ofFn_split2 {α : Type} {n : ℕ} (u : Fin n → α) {i j : Fin n} (hlt : i < j) :
    List.ofFn u = (List.ofFn u).take i.1 ++ u i ::
      ((List.ofFn u).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
      u j :: (List.ofFn u).drop (j.1 + 1) := by
  have hi : i.1 < (List.ofFn u).length := by simp
  have hlt2 : j.1 - i.1 - 1 < ((List.ofFn u).drop (i.1 + 1)).length := by
    simp; have := Fin.lt_def.mp hlt; omega
  have hs1 := List.take_append_drop i.1 (List.ofFn u)
  have hd1 : (List.ofFn u).drop i.1 = u i :: (List.ofFn u).drop (i.1 + 1) := by
    rw [List.drop_eq_getElem_cons hi]; simp
  have hs2 := List.take_append_drop (j.1 - i.1 - 1) ((List.ofFn u).drop (i.1 + 1))
  have hd2 : ((List.ofFn u).drop (i.1 + 1)).drop (j.1 - i.1 - 1) =
      u j :: (List.ofFn u).drop (j.1 + 1) := by
    rw [List.drop_eq_getElem_cons hlt2, List.getElem_drop, List.drop_drop]
    have hidx : i.1 + 1 + (j.1 - i.1 - 1) = j.1 := by have := Fin.lt_def.mp hlt; omega
    have hidx2 : i.1 + 1 + (j.1 - i.1 - 1 + 1) = j.1 + 1 := by omega
    simp [hidx, hidx2]
  calc List.ofFn u = (List.ofFn u).take i.1 ++ (List.ofFn u).drop i.1 := hs1.symm
    _ = (List.ofFn u).take i.1 ++ u i :: (List.ofFn u).drop (i.1 + 1) := by rw [hd1]
    _ = (List.ofFn u).take i.1 ++ u i ::
          (((List.ofFn u).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
           ((List.ofFn u).drop (i.1 + 1)).drop (j.1 - i.1 - 1)) := by rw [hs2]
    _ = (List.ofFn u).take i.1 ++ u i ::
          (((List.ofFn u).drop (i.1 + 1)).take (j.1 - i.1 - 1) ++
           u j :: (List.ofFn u).drop (j.1 + 1)) := by rw [hd2]
    _ = _ := by simp [List.append_assoc]

/-- Equal elements anywhere in `List.ofFn f` give Pfaffian `0` (in any characteristic). -/
private lemma pfaffianList_dup_ofFn {α R : Type} [CommRing R] {M : α → α → R}
    (hdiag : ∀ x, M x x = 0) (hskew : ∀ x y, M y x = - M x y)
    {n : ℕ} (f : Fin n → α) {i j : Fin n} (hij : i ≠ j) (heq : f i = f j) :
    pfaffianList M (List.ofFn f) = 0 := by
  wlog hlt : i < j generalizing i j
  · exact this hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  rw [ofFn_split2 f hlt, ← heq]
  set p1 := (List.ofFn f).take i.1
  set mid := ((List.ofFn f).drop (i.1 + 1)).take (j.1 - i.1 - 1)
  set post := (List.ofFn f).drop (j.1 + 1)
  rw [show p1 ++ f i :: mid ++ f i :: post = (p1 ++ [f i]) ++ mid ++ f i :: post by simp [List.append_assoc]]
  rw [pfaffianList_move_left hskew (p1 ++ [f i]) mid (f i) post]
  rw [show (p1 ++ [f i]) ++ f i :: mid ++ post = p1 ++ ([f i, f i] ++ (mid ++ post)) by simp [List.append_assoc]]
  rw [pfaffianList_append_comm hskew p1 ([f i, f i] ++ (mid ++ post))]
  rw [show ([f i, f i] ++ (mid ++ post)) ++ p1 = f i :: f i :: (mid ++ post ++ p1) by simp [List.append_assoc]]
  rw [pfaffianList_dup_head hdiag (f i), mul_zero, mul_zero]

/-- Permuting a list multiplies Pfaffian by `Equiv.Perm.sign σ`. -/
private lemma pfaffianList_perm {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) {n : ℕ} (v : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    pfaffianList M (List.ofFn (v ∘ σ)) = (Equiv.Perm.sign σ : R) * pfaffianList M (List.ofFn v) := by
  have hswap : ∀ (w : Fin n → α) (i j : Fin n), i ≠ j →
      pfaffianList M (List.ofFn (w ∘ Equiv.swap i j)) = - pfaffianList M (List.ofFn w) := by
    intro w i j hij
    wlog hlt : i < j generalizing i j
    · rw [Equiv.swap_comm]; exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    let w' := w ∘ Equiv.swap i j
    have ht : (List.ofFn w').take i.1 = (List.ofFn w).take i.1 := by
      apply List.ext_getElem <;> simp only [List.length_take, List.length_ofFn]
      intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_ofFn, w', Function.comp_apply]
      have hki : k < i.1 := (lt_min_iff.mp hk1).1
      have h1 : (⟨k, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨k, by omega⟩ : Fin n) ≠ j := fun h => by
        have h1' := congrArg Fin.val h; have hlt' := Fin.lt_def.mp hlt; simp at h1'; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hm : ((List.ofFn w').drop (i.1 + 1)).take (j.1 - i.1 - 1) =
        ((List.ofFn w).drop (i.1 + 1)).take (j.1 - i.1 - 1) := by
      apply List.ext_getElem <;> simp only [List.length_take, List.length_drop, List.length_ofFn]
      intro k hk1 hk2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, w', Function.comp_apply]
      have hklt : k < j.1 - i.1 - 1 := (lt_min_iff.mp hk1).1
      have h1 : (⟨i.1 + 1 + k, by omega⟩ : Fin n) ≠ i := fun h => by have := congrArg Fin.val h; simp at this; omega
      have h2 : (⟨i.1 + 1 + k, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hd : (List.ofFn w').drop (j.1 + 1) = (List.ofFn w).drop (j.1 + 1) := by
      apply List.ext_getElem <;> simp only [List.length_drop, List.length_ofFn]
      intro k hk1 hk2
      simp only [List.getElem_drop, List.getElem_ofFn, w', Function.comp_apply]
      have h1 : (⟨j.1 + 1 + k, by omega⟩ : Fin n) ≠ i := fun h => by
        have h1' := congrArg Fin.val h; have hlt' := Fin.lt_def.mp hlt; simp at h1'; omega
      have h2 : (⟨j.1 + 1 + k, by omega⟩ : Fin n) ≠ j := fun h => by have := congrArg Fin.val h; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    change pfaffianList M (List.ofFn w') = - pfaffianList M (List.ofFn w)
    rw [ofFn_split2 w' hlt, ofFn_split2 w hlt, ht, hm, hd]
    have hwi : w' i = w j := by simp [w']
    have hwj : w' j = w i := by simp [w']
    rw [hwi, hwj]
    set p1 := (List.ofFn w).take i.1
    set mid := ((List.ofFn w).drop (i.1 + 1)).take (j.1 - i.1 - 1)
    set post := (List.ofFn w).drop (j.1 + 1)
    rw [show p1 ++ w j :: mid ++ w i :: post = (p1 ++ [w j]) ++ mid ++ w i :: post by simp [List.append_assoc]]
    rw [pfaffianList_move_left hskew (p1 ++ [w j]) mid (w i) post]
    rw [show (p1 ++ [w j]) ++ w i :: mid ++ post = p1 ++ w j :: w i :: (mid ++ post) by simp [List.append_assoc]]
    rw [pfaffianList_swap_adj hskew p1 (w j) (w i) (mid ++ post)]
    rw [show p1 ++ w i :: w j :: (mid ++ post) = (p1 ++ [w i]) ++ w j :: mid ++ post by simp [List.append_assoc]]
    have hback := pfaffianList_move_left hskew (p1 ++ [w i]) mid (w j) post
    rw [show (p1 ++ [w i]) ++ mid ++ w j :: post = p1 ++ w i :: mid ++ w j :: post by simp [List.append_assoc]] at hback
    rw [hback]; ring
  induction σ using Equiv.Perm.swap_induction_on generalizing v with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hcomp : v ∘ (Equiv.swap x y * f) = (v ∘ Equiv.swap x y) ∘ f := rfl
    rw [hcomp, ih (v ∘ Equiv.swap x y), hswap v x y hxy, map_mul, Equiv.Perm.sign_swap hxy]
    simp

/-- Permuting a middle block multiplies Pfaffian by `Equiv.Perm.sign σ`. -/
private lemma pfaffianList_perm_mid {α R : Type} [CommRing R] {M : α → α → R}
    (hskew : ∀ x y, M y x = - M x y) (p q : List α) {d : ℕ} (v : Fin d → α) (σ : Equiv.Perm (Fin d)) :
    pfaffianList M (p ++ List.ofFn (v ∘ σ) ++ q) =
      (Equiv.Perm.sign σ : R) * pfaffianList M (p ++ List.ofFn v ++ q) := by
  have h1 := pfaffianList_swap_blocks_mid hskew [] p (List.ofFn (v ∘ σ)) q
  have h2 := pfaffianList_swap_blocks_mid hskew [] p (List.ofFn v) q
  simp only [List.nil_append, List.length_ofFn] at h1 h2
  rw [h1, h2]
  let m := (p ++ q).length
  have h3 : ∀ (w : Fin d → α),
      List.ofFn w ++ p ++ q =
        List.ofFn (Fin.append w (fun i : Fin m => (p ++ q).get i)) := by
    intro w
    apply List.ext_getElem
    · simp [m]
    · intro k hk1 hk2
      simp only [List.getElem_ofFn]
      by_cases hlt : k < d
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
        simp [Fin.append, Fin.addCases, hlt]
      · have hk1' : k < (List.ofFn w ++ (p ++ q)).length := by simpa [List.append_assoc] using hk1
        have hrew : (List.ofFn w ++ p ++ q)[k]'hk1 = (List.ofFn w ++ (p ++ q))[k]'hk1' := by
          simp [List.append_assoc]
        rw [hrew, List.getElem_append_right (by simp; omega)]
        simp [Fin.append, Fin.addCases, hlt, List.get_eq_getElem]
  rw [h3 (v ∘ σ), h3 v]
  let liftP : Equiv.Perm (Fin d) → Equiv.Perm (Fin (d + m)) := fun τ =>
    { toFun := Fin.addCases (fun i => Fin.castAdd m (τ i)) (fun j => Fin.natAdd d j)
      invFun := Fin.addCases (fun i => Fin.castAdd m (τ.symm i)) (fun j => Fin.natAdd d j)
      left_inv := fun k => by refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
      right_inv := fun k => by refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp }
  have happ : Fin.append (v ∘ σ) (fun i : Fin m => (p ++ q).get i) =
      (Fin.append v (fun i : Fin m => (p ++ q).get i)) ∘ liftP σ := by
    funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [liftP, Fin.append]
  have hcast_inj : ∀ a b : Fin d, Fin.castAdd m a = Fin.castAdd m b → a = b := fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  have hsign : Equiv.Perm.sign (liftP σ) = Equiv.Perm.sign σ := by
    clear h1 h2 h3 happ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      have : liftP 1 = 1 := by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [liftP]
      rw [this]; simp
    | swap_mul f x y hxy ih =>
      have hmul : liftP (Equiv.swap x y * f) =
          Equiv.swap (Fin.castAdd m x) (Fin.castAdd m y) * liftP f := by
        ext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp only [liftP, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
            Fin.addCases_left]
          by_cases h1 : f i = x
          · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : f i = y
            · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne
                  (fun h => h1 (hcast_inj _ _ h))
                  (fun h => h2 (hcast_inj _ _ h))]
        · simp only [liftP, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
            Fin.addCases_right]
          rw [Equiv.swap_apply_of_ne_of_ne
            (fun h => by have := congrArg Fin.val h; simp at this; omega)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)]
      have hne' : Fin.castAdd m x ≠ Fin.castAdd m y := fun h => hxy (hcast_inj _ _ h)
      rw [hmul, map_mul, map_mul, Equiv.Perm.sign_swap hne', Equiv.Perm.sign_swap hxy, ih]
  rw [happ, pfaffianList_perm hskew _ (liftP σ), hsign]; ring

/-- Summand in the block Laplace expansion of `pfaffianList M (List.ofFn u ++ List.ofFn v)`. -/
private def blockExpandTerm {α R : Type} [CommRing R] (M : α → α → R)
    {n m : ℕ} (u : Fin n → α) (v : Fin m → α) (S : Finset (Fin n)) : R :=
  (-1 : R) ^ subsetInv S *
    pfaffianList M (sublistVec u S) *
    if hcard : Sᶜ.card = m then
      (-1 : R) ^ (m * (m - 1) / 2) *
        Matrix.det (Matrix.of fun r c : Fin m =>
          M ((sublistVec u Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) (v c))
    else 0

/-- Expansion of `blockExpandTerm` at `insert 0 (S'.image Fin.succ)` over `k ∈ S'`. -/
private lemma blockExpandTerm_insert0 {α R : Type} [CommRing R] (M : α → α → R)
    {n'' m : ℕ} (u : Fin (n'' + 2) → α) (v : Fin m → α) (S' : Finset (Fin (n'' + 1))) :
    blockExpandTerm M u v (insert (0 : Fin (n'' + 2)) (S'.image Fin.succ)) =
      ∑ k ∈ S', (-1 : R) ^ k.1 * M (u 0) (u k.succ) *
        blockExpandTerm M ((u ∘ Fin.succ) ∘ k.succAbove) v (eraseSet S' k) := by
  set S0 : Finset (Fin (n'' + 2)) := insert 0 (S'.image Fin.succ)
  have h0_in : (0 : Fin (n'' + 2)) ∈ S0 := Finset.mem_insert_self _ _
  have htail : tailSet S0 = S' := by
    ext i; simp [S0, mem_tailSet, Fin.succ_ne_zero, (Fin.succ_injective (n'' + 1)).eq_iff]
  unfold blockExpandTerm
  rw [subsetInv_succ_mem S0 h0_in, htail, sublistVec_succ u S0, if_pos h0_in, htail]
  have hcompl_eq : sublistVec u S0ᶜ = sublistVec (u ∘ Fin.succ) S'ᶜ := by
    rw [sublistVec_succ, if_neg (by simp [h0_in]), tailSet_compl, htail]
  have hcard_eq : S0ᶜ.card = S'ᶜ.card := by
    rw [← sublistVec_length u, ← sublistVec_length (u ∘ Fin.succ), hcompl_eq]
  let idxList : List (Fin (n'' + 1)) :=
    (List.finRange (n'' + 1)).filter (fun i => decide (i ∈ S'))
  have hidx_len : idxList.length = S'.card := by
    have := sublistVec_length (u ∘ Fin.succ) S'
    simpa [sublistVec, idxList] using this
  have hidx_nodup : idxList.Nodup := (List.nodup_finRange _).filter _
  have hidx_mem : ∀ k, k ∈ idxList ↔ k ∈ S' := fun k => by simp [idxList]
  cases hSc : S'.card with
  | zero =>
    have hS'0 : S' = ∅ := Finset.card_eq_zero.mp hSc
    subst hS'0
    have hsub0 : sublistVec (u ∘ Fin.succ) (∅ : Finset (Fin (n'' + 1))) = [] := by simp [sublistVec]
    rw [hsub0]; simp [pfaffianList]
  | succ d' =>
    let fS : Fin (d' + 2) → α := Fin.cases (u 0) (fun j : Fin (d' + 1) =>
      u (idxList[j.1]'(by omega)).succ)
    have hfS : u 0 :: sublistVec (u ∘ Fin.succ) S' = List.ofFn fS := by
      apply List.ext_getElem
      · simp [sublistVec_length, hSc]
      · intro r hr1 hr2
        cases r with
        | zero => simp [fS]
        | succ r' =>
          simp only [List.getElem_cons_succ, List.getElem_ofFn, fS, sublistVec, idxList,
            List.getElem_map, Function.comp_apply]
          have hsucc : (⟨r' + 1, by simpa using hr2⟩ : Fin (d' + 2)) =
              Fin.succ ⟨r', by simpa [sublistVec_length, hSc] using hr1⟩ := rfl
          rw [hsucc, Fin.cases_succ]
    rw [hfS, pfaffianList_ofFn_add2 M fS, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij
      (fun (j : Fin (d' + 1)) _ => idxList[j.1]'(by omega))
      (fun j _ => (hidx_mem _).mp (List.getElem_mem _))
      (fun j1 _ j2 _ h => Fin.ext ((List.Nodup.getElem_inj_iff hidx_nodup).mp h))
      (fun k hk => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hidx_mem k).mpr hk)
        exact ⟨⟨i, by omega⟩, Finset.mem_univ _, hget⟩)
      (fun j _ => ?_)
    set k : Fin (n'' + 1) := idxList[j.1]'(by omega)
    have hkS : k ∈ S' := (hidx_mem _).mp (List.getElem_mem _)
    have hfS0 : fS 0 = u 0 := rfl
    have hfSj : fS j.succ = u k.succ := rfl
    have her_a : List.ofFn (fun r : Fin d' => fS (j.succAbove r).succ) =
        sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k) := by
      have h1 : List.ofFn (fun r : Fin d' => fS (j.succAbove r).succ) =
          (idxList.eraseIdx j.1).map (u ∘ Fin.succ) := by
        apply List.ext_getElem
        · simp [List.length_eraseIdx, hidx_len, hSc]; have := j.2; omega
        · intro r hr1 hr2
          simp only [List.getElem_ofFn, fS, Fin.cases_succ, List.getElem_map,
            List.getElem_eraseIdx, Function.comp_apply]
          have hr' : r < d' := by simpa using hr1
          have hval : (j.succAbove ⟨r, hr'⟩).1 = if r < j.1 then r else r + 1 := by
            simp only [Fin.succAbove]
            split_ifs with hlt <;> simp [Fin.lt_def, Fin.castSucc] at hlt ⊢ <;> omega
          generalize_proofs hp1 hp2
          simp only [hval]; split_ifs <;> rfl
      have h2 : idxList.eraseIdx j.1 =
          (List.finRange (n'' + 1)).filter (fun i => decide (i ∈ S'.erase k)) := by
        have hsplit := List.take_append_drop j.1 idxList
        have hdrop : idxList.drop j.1 = k :: idxList.drop (j.1 + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]
        have her := List.eraseIdx_eq_take_drop_succ idxList j.1
        have hfilt_er : idxList.filter (fun i => decide (i ≠ k)) = idxList.eraseIdx j.1 := by
          conv_lhs => rw [← hsplit, hdrop]
          rw [her, List.filter_append, List.filter_cons]
          simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · rw [List.filter_eq_self]; intro x hx
            obtain ⟨i, hi, hgx⟩ := List.getElem_of_mem hx
            simp only [List.length_take, lt_min_iff] at hi
            rw [List.getElem_take] at hgx
            simp only [decide_eq_true_eq]
            intro hxk
            have := (List.Nodup.getElem_inj_iff hidx_nodup).mp (hgx.trans hxk); omega
          · rw [List.filter_eq_self]; intro x hx
            obtain ⟨i, hi, hgx⟩ := List.getElem_of_mem hx
            rw [List.getElem_drop] at hgx
            simp only [decide_eq_true_eq]
            intro hxk
            have := (List.Nodup.getElem_inj_iff hidx_nodup).mp (hgx.trans hxk); omega
        rw [← hfilt_er]
        simp only [idxList, List.filter_filter]
        congr 1; funext x; by_cases hx : x = k <;> simp [hx]
      rw [h1, h2]
      have hsub_er := sublistVec_eraseIdx (u ∘ Fin.succ) (S'.erase k) k (Finset.notMem_erase k S')
      have her_set : eraseSet (S'.erase k) k = eraseSet S' k := by
        ext i; simp [mem_eraseSet, Fin.succAbove_ne]
      rw [her_set] at hsub_er; exact hsub_er
    have hcompl_er : sublistVec (u ∘ Fin.succ) S'ᶜ =
        sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k)ᶜ := by
      rw [← eraseSet_compl]
      exact sublistVec_eraseIdx (u ∘ Fin.succ) S'ᶜ k (by simp [hkS])
    have hcard_er : S'ᶜ.card = (eraseSet S' k)ᶜ.card := by
      rw [← sublistVec_length (u ∘ Fin.succ), ← sublistVec_length ((u ∘ Fin.succ) ∘ k.succAbove),
        hcompl_er]
    have hj_add : j.1 + (S'ᶜ.filter (fun b => b < k)).card = k.1 := by
      have hS'_lt : (S'.filter (fun b => b < k)).card = j.1 := by
        have hsorted : idxList.Pairwise (· < ·) := (List.pairwise_lt_finRange (n'' + 1)).filter _
        have himg : (idxList.take j.1).toFinset = S'.filter (fun b => b < k) := by
          ext x; simp only [List.mem_toFinset, Finset.mem_filter]
          constructor
          · intro hx
            obtain ⟨i, hi, hgx⟩ := List.getElem_of_mem hx
            simp only [List.length_take, lt_min_iff] at hi
            rw [List.getElem_take] at hgx
            refine ⟨(hidx_mem x).mp (hgx ▸ List.getElem_mem _), ?_⟩
            rw [← hgx]
            exact List.pairwise_iff_getElem.mp hsorted i j.1 (by omega) (by omega) hi.1
          · rintro ⟨hxS, hxlt⟩
            obtain ⟨i, hi, hgx⟩ := List.getElem_of_mem ((hidx_mem x).mpr hxS)
            have hij : i < j.1 := by
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact lt_irrefl _ (hgx.symm ▸ hxlt)
              · exact lt_asymm hxlt (hgx ▸ List.pairwise_iff_getElem.mp hsorted j.1 i (by omega) hi hgt)
            have hmem : idxList[i]'hi ∈ idxList.take j.1 := by
              rw [← List.getElem_take (i := i) (j := j.1) (h := by simp; omega)]
              exact List.getElem_mem _
            exact hgx ▸ hmem
        rw [← himg, List.toFinset_card_of_nodup hidx_nodup.take, List.length_take,
          min_eq_left (by omega)]
      have htot : (S'.filter (fun b => b < k)).card + (S'ᶜ.filter (fun b => b < k)).card =
          (Finset.univ.filter (fun b : Fin (n'' + 1) => b < k)).card := by
        have hdisj : Disjoint (S'.filter (fun b => b < k)) (S'ᶜ.filter (fun b => b < k)) :=
          Finset.disjoint_left.mpr fun x h1 h2 => by
            simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2; exact h2.1 h1.1
        rw [← Finset.card_union_of_disjoint hdisj]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
          Finset.mem_univ, true_and]; tauto
      have hfin_lt : (Finset.univ.filter (fun b : Fin (n'' + 1) => b < k)).card = k.1 := by
        have himg : (Finset.univ.filter (fun b : Fin (n'' + 1) => b < k)) =
            (Finset.range k.1).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro h; exact ⟨x.1, Fin.lt_def.mp h, rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Fin.lt_def.mpr ha
        rw [himg, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      omega
    rw [hfS0, hfSj, her_a, subsetInv_erase_mem S' k hkS]
    have hsign : (-1 : R) ^ (subsetInv (eraseSet S' k) + (S'ᶜ.filter (fun b => b < k)).card) *
        (-1 : R) ^ j.1 = (-1 : R) ^ k.1 * (-1 : R) ^ subsetInv (eraseSet S' k) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hif_eq :
        (if hcard : S0ᶜ.card = m then
          (-1 : R) ^ (m * (m - 1) / 2) *
            Matrix.det (Matrix.of fun r c : Fin m =>
              M ((sublistVec u S0ᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) (v c))
        else (0 : R)) =
        (if hcard : (eraseSet S' k)ᶜ.card = m then
          (-1 : R) ^ (m * (m - 1) / 2) *
            Matrix.det (Matrix.of fun r c : Fin m =>
              M ((sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k)ᶜ)[r.1]'(by
                rw [sublistVec_length, hcard]; exact r.2)) (v c))
        else (0 : R)) := by
      by_cases hc : (eraseSet S' k)ᶜ.card = m
      · rw [dif_pos (by omega), dif_pos hc]
        congr 2; ext r c; simp only [Matrix.of_apply]
        congr 1; simp only [hcompl_eq, hcompl_er]
      · rw [dif_neg (by omega), dif_neg hc]
    rw [hif_eq]
    set D : R := if hcard : (eraseSet S' k)ᶜ.card = m then
      (-1 : R) ^ (m * (m - 1) / 2) *
        Matrix.det (Matrix.of fun r c : Fin m =>
          M ((sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k)ᶜ)[r.1]'(by
            rw [sublistVec_length, hcard]; exact r.2)) (v c))
    else 0
    calc (-1 : R) ^ (subsetInv (eraseSet S' k) + (S'ᶜ.filter (fun b => b < k)).card) *
          ((-1 : R) ^ j.1 * M (u 0) (u k.succ) *
            pfaffianList M (sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k))) * D
        = ((-1 : R) ^ (subsetInv (eraseSet S' k) + (S'ᶜ.filter (fun b => b < k)).card) *
            (-1 : R) ^ j.1) * M (u 0) (u k.succ) *
          pfaffianList M (sublistVec ((u ∘ Fin.succ) ∘ k.succAbove) (eraseSet S' k)) * D := by ring
      _ = _ := by rw [hsign]; ring

/-- Part 1 (`0 ∈ S`) of the inductive step for `pfaffianList_block_expand`. -/
private lemma blockExpand_part1 {α R : Type} [CommRing R] (M : α → α → R)
    {n' m nm : ℕ} (u : Fin (n' + 1) → α) (v : Fin m → α)
    (hn'm : n' + m = nm + 1)
    (ih : ∀ n0 < n' + 1, ∀ (m0 : ℕ) (u0 : Fin n0 → α) (v0 : Fin m0 → α),
      (∀ i j, M (v0 i) (v0 j) = 0) →
      pfaffianList M (List.ofFn u0 ++ List.ofFn v0) =
        ∑ S : Finset (Fin n0), blockExpandTerm M u0 v0 S)
    (hvv : ∀ i j, M (v i) (v j) = 0) :
    let uv : Fin (nm + 2) → α := fun i =>
      if h0 : i.1 = 0 then u 0
      else if h1 : i.1 - 1 < n' then u ⟨i.1, by omega⟩
      else v ⟨i.1 - 1 - n', by omega⟩
    (∑ k : Fin n',
      (-1 : R) ^ (Fin.castAdd m k).1 *
        M (uv 0) (uv (finCongr hn'm (Fin.castAdd m k)).succ) *
        pfaffianList M (List.ofFn (fun r : Fin nm =>
          uv ((finCongr hn'm (Fin.castAdd m k)).succAbove r).succ))) =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∈ S),
      blockExpandTerm M u v S := by
  intro uv
  let e0 : Finset (Fin n') ≃ { S : Finset (Fin (n' + 1)) // (0 : Fin (n' + 1)) ∈ S } :=
    { toFun := fun S' => ⟨insert 0 (S'.image Fin.succ), Finset.mem_insert_self _ _⟩
      invFun := fun S => tailSet S.1
      left_inv := fun S' => by
        ext i; simp [mem_tailSet, Fin.succ_ne_zero, (Fin.succ_injective n').eq_iff]
      right_inv := fun ⟨S, h0⟩ => by
        ext x; simp only [Finset.mem_insert, Finset.mem_image, mem_tailSet]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩); exact h0; exact hi
        · intro hx
          by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨x.pred hx0, by simpa [Fin.succ_pred] using hx, Fin.succ_pred x hx0⟩ }
  have hRHS_eq :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∈ S),
        blockExpandTerm M u v S) =
      ∑ S' : Finset (Fin n'), blockExpandTerm M u v (insert 0 (S'.image Fin.succ)) := by
    symm
    refine Finset.sum_bij (fun S' _ => (e0 S').1)
      (fun S' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e0 S').2⟩)
      (fun _ _ _ _ h => e0.injective (Subtype.ext h))
      (fun S hS => ⟨e0.symm ⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _,
        by simp⟩)
      (fun _ _ => rfl)
  rw [hRHS_eq]
  cases n' with
  | zero =>
    rw [Fin.sum_univ_zero]
    have huniv0 : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv0, Finset.sum_singleton]
    unfold blockExpandTerm
    rw [pfaffianList_odd M _ (by rw [sublistVec_length]; simp [Finset.card_singleton])]; ring
  | succ n'' =>
    have hLHS1 :
        (∑ k : Fin (n'' + 1),
          (-1 : R) ^ (Fin.castAdd m k).1 *
            M (uv 0) (uv (finCongr hn'm (Fin.castAdd m k)).succ) *
            pfaffianList M (List.ofFn (fun r : Fin nm =>
              uv ((finCongr hn'm (Fin.castAdd m k)).succAbove r).succ))) =
        ∑ k : Fin (n'' + 1), ∑ T : Finset (Fin n''),
          (-1 : R) ^ k.1 * M (u 0) (u k.succ) *
            blockExpandTerm M ((u ∘ Fin.succ) ∘ k.succAbove) v T := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h0 : uv 0 = u 0 := rfl
      have hk : uv (finCongr hn'm (Fin.castAdd m k)).succ = u k.succ := by
        simp only [uv, Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, k.2]
        rfl
      have hrem : List.ofFn (fun r : Fin nm =>
            uv ((finCongr hn'm (Fin.castAdd m k)).succAbove r).succ) =
          List.ofFn ((u ∘ Fin.succ) ∘ k.succAbove) ++ List.ofFn v := by
        apply List.ext_getElem
        · simp; omega
        · intro r hr1 hr2
          have hr_nm : r < nm := by simpa using hr1
          simp only [List.getElem_ofFn, uv, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          have hval : ((finCongr hn'm (Fin.castAdd m k)).succAbove ⟨r, hr_nm⟩).1 =
              if r < k.1 then r else r + 1 := by
            simp only [Fin.succAbove]
            split_ifs with hlt <;> simp [Fin.lt_def, Fin.castSucc] at hlt ⊢ <;> omega
          by_cases hrn : r < n''
          · rw [List.getElem_append_left (by simp [hrn]), List.getElem_ofFn]
            have hlt_n : ((finCongr hn'm (Fin.castAdd m k)).succAbove ⟨r, hr_nm⟩).1 < n'' + 1 := by
              rw [hval]; split_ifs <;> omega
            rw [dif_pos hlt_n]
            congr 1; ext
            simp only [Fin.val_succ, hval]
            by_cases hrk : r < k.1
            · simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hrk]
            · simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hrk]
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hge_n : ¬ (((finCongr hn'm (Fin.castAdd m k)).succAbove ⟨r, hr_nm⟩).1 < n'' + 1) := by
              rw [hval]; split_ifs <;> omega
            rw [dif_neg hge_n]
            congr 1; ext
            simp only [hval, List.length_ofFn, if_neg (by omega : ¬ (r < k.1))]; omega
      rw [h0, hk, hrem, ih n'' (by omega) m ((u ∘ Fin.succ) ∘ k.succAbove) v hvv,
        Fin.val_castAdd, Finset.mul_sum]
    rw [hLHS1]
    have hstep : ∀ S' : Finset (Fin (n'' + 1)),
        blockExpandTerm M u v (insert 0 (S'.image Fin.succ)) =
        ∑ k : Fin (n'' + 1), if k ∈ S' then (-1 : R) ^ k.1 * M (u 0) (u k.succ) *
          blockExpandTerm M ((u ∘ Fin.succ) ∘ k.succAbove) v (eraseSet S' k) else 0 := by
      intro S'; rw [blockExpandTerm_insert0, ← Finset.sum_filter]
      congr 1; ext k; simp
    simp_rw [hstep]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    let ek : Finset (Fin n'') ≃ { S' : Finset (Fin (n'' + 1)) // k ∈ S' } :=
      { toFun := fun T => ⟨insert k (T.image k.succAbove), Finset.mem_insert_self _ _⟩
        invFun := fun S' => eraseSet S'.1 k
        left_inv := fun T => by
          ext i; simp [mem_eraseSet, Fin.succAbove_ne, Fin.succAbove_right_injective.eq_iff]
        right_inv := fun ⟨S', hk⟩ => by
          ext x; simp only [Finset.mem_insert, Finset.mem_image, mem_eraseSet]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩); exact hk; exact hi
          · intro hx
            by_cases hxk : x = k
            · exact Or.inl hxk
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hxk
              exact Or.inr ⟨i, hx, rfl⟩ }
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun T _ => (ek T).1)
      (fun T _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ek T).2⟩)
      (fun _ _ _ _ h => ek.injective (Subtype.ext h))
      (fun S' hS' => ⟨ek.symm ⟨S', (Finset.mem_filter.mp hS').2⟩, Finset.mem_univ _,
        by simp⟩)
      (fun T _ => by have hte : eraseSet (ek T).1 k = T := ek.left_inv T; simp only [hte])

/-- Part 2 (`0 ∉ S`) of the inductive step for `pfaffianList_block_expand`. -/
private lemma blockExpand_part2 {α R : Type} [CommRing R] (M : α → α → R)
    {n' m nm : ℕ} (u : Fin (n' + 1) → α) (v : Fin m → α)
    (hn'm : n' + m = nm + 1)
    (ih : ∀ n0 < n' + 1, ∀ (m0 : ℕ) (u0 : Fin n0 → α) (v0 : Fin m0 → α),
      (∀ i j, M (v0 i) (v0 j) = 0) →
      pfaffianList M (List.ofFn u0 ++ List.ofFn v0) =
        ∑ S : Finset (Fin n0), blockExpandTerm M u0 v0 S)
    (hvv : ∀ i j, M (v i) (v j) = 0) :
    let uv : Fin (nm + 2) → α := fun i =>
      if h0 : i.1 = 0 then u 0
      else if h1 : i.1 - 1 < n' then u ⟨i.1, by omega⟩
      else v ⟨i.1 - 1 - n', by omega⟩
    (∑ l : Fin m,
      (-1 : R) ^ (Fin.natAdd n' l).1 *
        M (uv 0) (uv (finCongr hn'm (Fin.natAdd n' l)).succ) *
        pfaffianList M (List.ofFn (fun r : Fin nm =>
          uv ((finCongr hn'm (Fin.natAdd n' l)).succAbove r).succ))) =
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∉ S),
      blockExpandTerm M u v S := by
  intro uv
  let e1 : Finset (Fin n') ≃ { S : Finset (Fin (n' + 1)) // (0 : Fin (n' + 1)) ∉ S } :=
    { toFun := fun S' => ⟨S'.image Fin.succ, by simp [Fin.succ_ne_zero]⟩
      invFun := fun S => tailSet S.1
      left_inv := fun S' => by ext i; simp [mem_tailSet, (Fin.succ_injective n').eq_iff]
      right_inv := fun ⟨S, h0⟩ => by
        ext x; simp only [Finset.mem_image, mem_tailSet]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
          exact ⟨x.pred hx0, by simpa [Fin.succ_pred] using hx, Fin.succ_pred x hx0⟩ }
  have hRHS_eq :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∉ S),
        blockExpandTerm M u v S) =
      ∑ S' : Finset (Fin n'), blockExpandTerm M u v (e1 S').1 := by
    symm
    refine Finset.sum_bij (fun S' _ => (e1 S').1)
      (fun S' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e1 S').2⟩)
      (fun _ _ _ _ h => e1.injective (Subtype.ext h))
      (fun S hS => ⟨e1.symm ⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _,
        by simp⟩)
      (fun _ _ => rfl)
  rw [hRHS_eq]
  cases m with
  | zero =>
    rw [Fin.sum_univ_zero]
    symm; apply Finset.sum_eq_zero; intro S' _
    unfold blockExpandTerm
    have h0_mem : (0 : Fin (n' + 1)) ∈ (e1 S').1ᶜ := Finset.mem_compl.mpr (e1 S').2
    have hpos : 0 < (e1 S').1ᶜ.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    rw [dif_neg (by omega)]; ring
  | succ m' =>
    have hLHS2 :
        (∑ l : Fin (m' + 1),
          (-1 : R) ^ (Fin.natAdd n' l).1 *
            M (uv 0) (uv (finCongr hn'm (Fin.natAdd n' l)).succ) *
            pfaffianList M (List.ofFn (fun r : Fin nm =>
              uv ((finCongr hn'm (Fin.natAdd n' l)).succAbove r).succ))) =
        ∑ S' : Finset (Fin n'), ∑ l : Fin (m' + 1),
          (-1 : R) ^ (n' + l.1) * M (u 0) (v l) *
            blockExpandTerm M (u ∘ Fin.succ) (fun c : Fin m' => v (l.succAbove c)) S' := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have h0 : uv 0 = u 0 := rfl
      have hl : uv (finCongr hn'm (Fin.natAdd n' l)).succ = v l := by
        simp only [uv, Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          show ¬ (n' + l.1 < n') by omega, Nat.add_sub_cancel_left]
      have hrem : List.ofFn (fun r : Fin nm =>
            uv ((finCongr hn'm (Fin.natAdd n' l)).succAbove r).succ) =
          List.ofFn (u ∘ Fin.succ) ++ List.ofFn (fun c : Fin m' => v (l.succAbove c)) := by
        apply List.ext_getElem
        · simp; omega
        · intro r hr1 hr2
          have hr_nm : r < nm := by simpa using hr1
          simp only [List.getElem_ofFn, uv, Fin.val_succ, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          have hval : ((finCongr hn'm (Fin.natAdd n' l)).succAbove ⟨r, hr_nm⟩).1 =
              if r < n' + l.1 then r else r + 1 := by
            simp only [Fin.succAbove]
            split_ifs with hlt <;> simp [Fin.lt_def, Fin.castSucc] at hlt ⊢ <;> omega
          by_cases hrn : r < n'
          · rw [List.getElem_append_left (by simp [hrn]), List.getElem_ofFn]
            have hlt_n : ((finCongr hn'm (Fin.natAdd n' l)).succAbove ⟨r, hr_nm⟩).1 < n' := by
              rw [hval, if_pos (by omega)]; exact hrn
            rw [dif_pos hlt_n]
            congr 1; ext
            simpa [finCongr_apply, show r < n' + l.1 by omega] using hval
          · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
            have hge_n : ¬ (((finCongr hn'm (Fin.natAdd n' l)).succAbove ⟨r, hr_nm⟩).1 < n') := by
              rw [hval]; split_ifs <;> omega
            rw [dif_neg hge_n]
            congr 1; ext
            simp only [hval, List.length_ofFn]
            by_cases hrl : r - n' < l.1
            · rw [if_pos (by omega)]; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hrl]
            · rw [if_neg (by omega)]; simp [Fin.succAbove, Fin.lt_def, Fin.castSucc, hrl]; omega
      rw [h0, hl, hrem, ih n' (by omega) m' (u ∘ Fin.succ) (fun c => v (l.succAbove c))
        (fun _ _ => hvv _ _), Fin.val_natAdd, Finset.mul_sum]
    rw [hLHS2]
    refine Finset.sum_congr rfl fun S' _ => ?_
    have htail_e : tailSet (e1 S').1 = S' := e1.left_inv S'
    have h0_out : (0 : Fin (n' + 1)) ∉ (e1 S').1 := (e1 S').2
    have hcompl_sub : sublistVec u (e1 S').1ᶜ = u 0 :: sublistVec (u ∘ Fin.succ) S'ᶜ := by
      rw [sublistVec_succ, if_pos (by simp [h0_out]), tailSet_compl, htail_e]
    have hcompl_card : (e1 S').1ᶜ.card = S'ᶜ.card + 1 := by
      rw [← sublistVec_length u, ← sublistVec_length (u ∘ Fin.succ), hcompl_sub]; simp
    unfold blockExpandTerm
    rw [subsetInv_succ_notMem _ h0_out, htail_e, sublistVec_succ, if_neg h0_out, htail_e]
    by_cases hcard : S'ᶜ.card = m'
    · rw [dif_pos (by omega)]
      by_cases hodd : S'.card % 2 = 1
      · have hpf0 : pfaffianList M (sublistVec (u ∘ Fin.succ) S') = 0 :=
          pfaffianList_odd M _ (by rw [sublistVec_length]; exact hodd)
        simp [hpf0]
      · rw [Matrix.det_succ_row_zero, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dif_pos hcard]
        have hrow0 : (sublistVec u (e1 S').1ᶜ)[0]'(by rw [sublistVec_length]; omega) = u 0 := by
          simp [hcompl_sub]
        have hrow_succ : ∀ r : Fin m',
            (sublistVec u (e1 S').1ᶜ)[r.succ.1]'(by rw [sublistVec_length]; omega) =
              (sublistVec (u ∘ Fin.succ) S'ᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2) := by
          intro r; simp [hcompl_sub]
        have hmat :
            (Matrix.of fun r c : Fin (m' + 1) =>
              M ((sublistVec u (e1 S').1ᶜ)[r.1]'(by rw [sublistVec_length]; omega)) (v c)).submatrix
              Fin.succ l.succAbove =
            Matrix.of fun r c : Fin m' =>
              M ((sublistVec (u ∘ Fin.succ) S'ᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2))
                (v (l.succAbove c)) := by
          ext r c; simp only [Matrix.submatrix_apply, Matrix.of_apply, hrow_succ]
        rw [hmat]
        simp only [Matrix.of_apply, Fin.val_zero, hrow0]
        have htri : (m' + 1) * m' / 2 = m' + m' * (m' - 1) / 2 := by
          cases m' with
          | zero => simp
          | succ k =>
            simp only [Nat.add_sub_cancel]
            rw [show (k + 1 + 1) * (k + 1) = 2 * (k + 1) + (k + 1) * k by ring,
              Nat.mul_add_div (by omega : 0 < 2)]
        have hn'_eq : n' = S'.card + m' := by
          have hsum := Finset.card_add_card_compl S'
          simp only [Fintype.card_fin] at hsum; omega
        have hS'_even : (-1 : R) ^ S'.card = 1 := by
          obtain ⟨q, hq⟩ : ∃ q, S'.card = 2 * q := ⟨S'.card / 2, by omega⟩
          rw [hq, pow_mul]; norm_num
        have hpow_n' : (-1 : R) ^ (n' + l.1) = (-1 : R) ^ (S'.card + m' + l.1) :=
          congrArg (fun x => (-1 : R) ^ (x + l.1)) hn'_eq
        have hsign_eq :
            (-1 : R) ^ (n' + l.1) * (-1 : R) ^ subsetInv S' * (-1 : R) ^ (m' * (m' - 1) / 2) =
            (-1 : R) ^ (subsetInv S' + S'.card) * (-1 : R) ^ ((m' + 1) * m' / 2) * (-1 : R) ^ l.1 := by
          rw [hpow_n', htri, pow_add, pow_add, pow_add, pow_add, hS'_even]; ring
        set D : R := Matrix.det (Matrix.of fun r c : Fin m' =>
          M ((sublistVec (u ∘ Fin.succ) S'ᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2))
            (v (l.succAbove c)))
        calc (-1 : R) ^ (n' + l.1) * M (u 0) (v l) *
              ((-1 : R) ^ subsetInv S' * pfaffianList M (sublistVec (u ∘ Fin.succ) S') *
                ((-1 : R) ^ (m' * (m' - 1) / 2) * D))
            = ((-1 : R) ^ (n' + l.1) * (-1 : R) ^ subsetInv S' * (-1 : R) ^ (m' * (m' - 1) / 2)) *
              M (u 0) (v l) * pfaffianList M (sublistVec (u ∘ Fin.succ) S') * D := by ring
          _ = _ := by rw [hsign_eq, Nat.add_sub_cancel]; ring
    · rw [dif_neg (by omega)]; simp [dif_neg hcard]

/-- Block Laplace expansion of `pfaffianList M (List.ofFn u ++ List.ofFn v)` when `M = 0` on `v × v`. -/
private lemma pfaffianList_block_expand {α R : Type} [CommRing R] (M : α → α → R)
    (n m : ℕ) (u : Fin n → α) (v : Fin m → α)
    (hvv : ∀ i j, M (v i) (v j) = 0) :
    pfaffianList M (List.ofFn u ++ List.ofFn v) =
      ∑ S : Finset (Fin n),
        (-1 : R) ^ subsetInv S *
          pfaffianList M (sublistVec u S) *
          if hcard : Sᶜ.card = m then
            (-1 : R) ^ (m * (m - 1) / 2) *
              Matrix.det (Matrix.of fun r c : Fin m =>
                M ((sublistVec u Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) (v c))
          else 0 := by
  change pfaffianList M (List.ofFn u ++ List.ofFn v) =
    ∑ S : Finset (Fin n), blockExpandTerm M u v S
  induction n using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    match n with
    | 0 =>
      simp only [List.ofFn_zero, List.nil_append]
      have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
        ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Finset.eq_empty_of_isEmpty S
      rw [huniv, Finset.sum_singleton]
      unfold blockExpandTerm
      have hS0 : subsetInv (∅ : Finset (Fin 0)) = 0 := by simp [subsetInv]
      have hsub0 : sublistVec u (∅ : Finset (Fin 0)) = [] := rfl
      have hc0 : (∅ : Finset (Fin 0))ᶜ.card = 0 := by simp
      rw [hS0, hsub0, pow_zero, one_mul]
      simp only [pfaffianList, one_mul, hc0]
      cases m with
      | zero => simp [pfaffianList]
      | succ k =>
        rw [dif_neg (by omega)]
        cases k with
        | zero => simp [List.ofFn_succ, pfaffianList]
        | succ k' =>
          rw [pfaffianList_ofFn_add2]
          apply Finset.sum_eq_zero; intro j _; rw [hvv 0 j.succ]; ring
    | n' + 1 =>
      cases hn'm : n' + m with
      | zero =>
        have hn'0 : n' = 0 := by omega
        have hm0 : m = 0 := by omega
        subst hn'0 hm0
        simp only [List.ofFn_succ, List.ofFn_zero, List.append_nil, pfaffianList]
        symm; apply Finset.sum_eq_zero; intro S _
        unfold blockExpandTerm
        by_cases h0 : (0 : Fin 1) ∈ S
        · have hS : S = {0} := by ext x; fin_cases x; simpa using h0
          subst hS
          rw [pfaffianList_odd M _ (by rw [sublistVec_length]; simp)]; ring
        · have hS : S = ∅ := by ext x; fin_cases x; simpa using h0
          subst hS; rw [dif_neg (by simp)]; ring
      | succ nm =>
        let uv : Fin (nm + 2) → α := fun i =>
          if h0 : i.1 = 0 then u 0
          else if h1 : i.1 - 1 < n' then u ⟨i.1, by omega⟩
          else v ⟨i.1 - 1 - n', by omega⟩
        have huv : List.ofFn u ++ List.ofFn v = List.ofFn uv := by
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            simp only [List.getElem_ofFn, uv]
            by_cases h0 : k = 0
            · subst h0; rw [List.getElem_append_left (by simp)]; simp
            · by_cases h1 : k - 1 < n'
              · rw [List.getElem_append_left (by simp; omega)]
                simp only [List.getElem_ofFn, dif_neg h0, dif_pos h1]
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.getElem_ofFn, dif_neg h0, dif_neg h1]
                congr 1; ext; simp only [List.length_ofFn]; omega
        rw [huv, pfaffianList_ofFn_add2 M uv]
        rw [Fintype.sum_equiv (finCongr hn'm.symm) _ (fun idx : Fin (n' + m) =>
          (-1 : R) ^ idx.1 * M (uv 0) (uv (finCongr hn'm idx).succ) *
            pfaffianList M (List.ofFn (fun r : Fin nm => uv ((finCongr hn'm idx).succAbove r).succ)))
          (fun _ => by simp)]
        rw [Fin.sum_univ_add]
        have hRHS_split :
            (∑ S : Finset (Fin (n' + 1)), blockExpandTerm M u v S) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∈ S),
              blockExpandTerm M u v S) +
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (n' + 1)) => (0 : Fin (n' + 1)) ∉ S),
              blockExpandTerm M u v S) := by
          rw [← Finset.sum_union (by rw [Finset.disjoint_filter]; intro S _ h1 h2; exact h2 h1)]
          congr 1; ext S; simp [em]
        rw [hRHS_split]
        exact congrArg₂ (· + ·)
          (blockExpand_part1 M u v hn'm ih hvv)
          (blockExpand_part2 M u v hn'm ih hvv)

/-! ### Explicit `twoPtFusionDef`, `seamShiftZ`, and Step 1 over `ℤ` -/

/-- Determinant giving the coefficient of `e_E` in `⋀_{u ∈ L'} θ_{α(u.1)}(ψ_{u.2})`. -/
private def wedgeCoeff {R : Type} [CommRing R] {k : ℕ} (α : Fin k → R)
    (L' : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) : R :=
  if hlen : L'.length = E.1.card then
    Matrix.det (Matrix.of fun r c : Fin E.1.card =>
      let g := (E.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      let u := L'[r.1]'(by rw [hlen]; exact r.2)
      (Nat.choose g u.2 : R) * (α u.1) ^ (g - u.2))
  else 0

/-- Cluster-local fusion coefficient `I_e^J` on a cluster vertex list `L`. -/
private def clusterFusion {R : Type} [CommRing R] {k : ℕ}
    (A_intra : (Fin k × ℕ) → (Fin k × ℕ) → R) (α : Fin k → R)
    (L : List (Fin k × ℕ)) {e : ℕ} (E : StrictPart e) : R :=
  ∑ S : Finset (Fin L.length),
    (-1 : R) ^ subsetInv S *
      pfaffianList A_intra (sublistVec L.get S) *
      wedgeCoeff α (sublistVec L.get Sᶜ) E

/-- `ℤ`-valued Cauchy kernel `κ_{0, 1}(ψ_m, ψ_b) = (-1)^{b+1} C(m + b, m)`. -/
private def twoPtKernelZ (m b : ℕ) : ℤ :=
  (-1 : ℤ) ^ (b + 1) * (Nat.choose (m + b) m : ℤ)

/-- `ℤ`-valued intra-cluster skew pairing for two sites at offsets `(0, 1)`. -/
private def twoPtIntraZ (a b : Fin 2 × ℕ) : ℤ :=
  if a.1 = b.1 then 0
  else if a.1 = 0 then twoPtKernelZ a.2 b.2
  else - twoPtKernelZ b.2 a.2

/-- Concrete `ℤ`-valued two-point fusion map `I_e^{h, g} : V_{h/2} ⊗ V_{g/2} → V_{e/2}`. -/
private def twoPtFusionDef (e g h : ℕ) (H : StrictPart h) (B : StrictPart g) (A : StrictPart e) : ℤ :=
  let L : List (Fin 2 × ℕ) :=
    ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)) ++
    ((B.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b))
  clusterFusion twoPtIntraZ ![(0 : ℤ), 1] L A

/-- `ℤ`-valued triangular shift operator `S_j : V_{g/2} → V_{j/2}` from `V = 1/U` at `z = 1`. -/
private def seamShiftZ (g j : ℕ) (x : StrictPart g) (y : StrictPart j) : ℤ :=
  if hlen : x.1.card = y.1.card then
    Matrix.det (Matrix.of fun r c : Fin y.1.card =>
      let nr := (x.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hlen]; exact r.2)
      let fc := (y.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      (-1 : ℤ) ^ nr * (Nat.choose nr fc : ℤ))
  else 0

/-- 3-site `(0, 1, ∞)` skew pairing kernel over `ℤ` (sites `0, 1, 2 = ∞`). -/
private def kInf (a b : Fin 3 × ℕ) : ℤ :=
  if a.1 = b.1 then 0
  else if a.1 = 0 ∧ b.1 = 1 then twoPtKernelZ a.2 b.2
  else if a.1 = 1 ∧ b.1 = 0 then - twoPtKernelZ b.2 a.2
  else if a.1 = 0 ∧ b.1 = 2 then if a.2 = b.2 then -1 else 0
  else if a.1 = 2 ∧ b.1 = 0 then if a.2 = b.2 then 1 else 0
  else if a.1 = 1 ∧ b.1 = 2 then - (Nat.choose b.2 a.2 : ℤ)
  else (Nat.choose a.2 b.2 : ℤ)

private lemma kInf_diag (a : Fin 3 × ℕ) : kInf a a = 0 := by simp [kInf]

private lemma kInf_skew (a b : Fin 3 × ℕ) : kInf b a = - kInf a b := by
  rcases a with ⟨sa, ma⟩; rcases b with ⟨sb, mb⟩
  fin_cases sa <;> fin_cases sb <;> simp [kInf, eq_comm]
  · by_cases h : ma = mb <;> simp [h]
  · by_cases h : ma = mb <;> simp [h]

/-- Alternating binomial identity: `∑_{f=0}^n (-1)^{n+f} C(n, f) C(r + f, r) = C(r, n)`. -/
private lemma alt_choose_sum (r n : ℕ) :
    (∑ f ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) *
      (Nat.choose (r + f) r : ℤ)) = (Nat.choose r n : ℤ) := by
  have hstep : ∀ (n r : ℕ),
      (∑ f ∈ Finset.range (n + 2), (-1 : ℤ) ^ (n + 1 + f) * (Nat.choose (n + 1) f : ℤ) *
        (Nat.choose (r + f) r : ℤ)) =
      ∑ f ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) *
        ((Nat.choose (r + f + 1) r : ℤ) - (Nat.choose (r + f) r : ℤ)) := by
    intro n r
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, Nat.choose_self]
    have h1 : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + 1 + (k + 1)) * (Nat.choose (n + 1) (k + 1) : ℤ) *
          (Nat.choose (r + (k + 1)) r : ℤ)) =
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + k) * (Nat.choose n (k + 1) : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hs : (-1 : ℤ) ^ (n + 1 + (k + 1)) = (-1 : ℤ) ^ (n + k) := by
        rw [show n + 1 + (k + 1) = (n + k) + 2 by omega, pow_add]; norm_num
      rw [hs, show r + (k + 1) = r + k + 1 by omega]; ring
    rw [h1]
    have h2 : (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k) * (Nat.choose n (k + 1) : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
        (-1 : ℤ) ^ (n + 1) =
        - (∑ f ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) * (Nat.choose (r + f) r : ℤ)) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero,
        mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (f := fun f => (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) *
        (Nat.choose (r + f) r : ℤ))]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.choose_self]
      rw [neg_add, ← Finset.sum_neg_distrib]
      have hterm : (-1 : ℤ) ^ (n + 1) = - ((-1 : ℤ) ^ n) := by rw [pow_succ]; ring
      rw [hterm]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ, show r + (k + 1) = r + k + 1 by omega]
      ring
    calc (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
          (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n (k + 1) : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
          (-1 : ℤ) ^ (n + 1)
        = (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
          ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n (k + 1) : ℤ) * (Nat.choose (r + k + 1) r : ℤ)) +
            (-1 : ℤ) ^ (n + 1)) := by ring
      _ = _ := by
          rw [h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
  induction r generalizing n with
  | zero =>
    cases n with
    | zero => simp
    | succ n => rw [hstep n 0]; simp
  | succ r ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [hstep n (r + 1)]
      have hpas : ∀ f, (Nat.choose (r + 1 + f + 1) (r + 1) : ℤ) -
          (Nat.choose (r + 1 + f) (r + 1) : ℤ) = (Nat.choose (r + f + 1) r : ℤ) := by
        intro f
        have h1 : Nat.choose (r + 1 + f + 1) (r + 1) =
            Nat.choose (r + 1 + f) r + Nat.choose (r + 1 + f) (r + 1) := by
          rw [show r + 1 + f + 1 = (r + 1 + f) + 1 by omega, Nat.choose_succ_succ]
        have h2 : r + 1 + f = r + f + 1 := by omega
        rw [h1, h2, Nat.cast_add]; ring
      simp_rw [hpas]
      have hsplit : (∑ f ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) * (Nat.choose (r + f + 1) r : ℤ)) =
          (∑ f ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) *
              ((Nat.choose (r + f + 1) r : ℤ) - (Nat.choose (r + f) r : ℤ))) +
          (∑ f ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + f) * (Nat.choose n f : ℤ) * (Nat.choose (r + f) r : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [hsplit, ← hstep n r, ih (n + 1), ih n, Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Vandermonde identity in `ℤ`: `∑_{f=0}^n C(n, f) C(m, f) = C(m + n, m)`. -/
private lemma vandermonde_int (m n : ℕ) :
    (∑ f ∈ Finset.range (n + 1), (Nat.choose n f : ℤ) * (Nat.choose m f : ℤ)) =
      (Nat.choose (m + n) m : ℤ) := by
  have h1 : (∑ f ∈ Finset.range (n + 1), Nat.choose n f * Nat.choose m f) = Nat.choose (m + n) m := by
    have h2 : ∑ p ∈ Finset.antidiagonal n, Nat.choose m p.1 * Nat.choose n p.2 = Nat.choose (m + n) n :=
      (Nat.add_choose_eq m n n).symm
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Nat.choose m a * Nat.choose n b)] at h2
    rw [show Nat.choose (m + n) m = Nat.choose (m + n) n by
      rw [← Nat.choose_symm (by omega : m ≤ m + n), Nat.add_sub_cancel_left]]
    rw [← h2]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfn : f ≤ n := by have := Finset.mem_range.mp hf; omega
    rw [Nat.choose_symm hfn, mul_comm]
  exact_mod_cast h1

/-- Ordered 3-site vertex list `(0: a, 1: x, 2: b)` for `kInf`. -/
private def verts3 {e g e' : ℕ} (a : StrictPart e) (x : StrictPart g) (b : StrictPart e') :
    List (Fin 3 × ℕ) :=
  ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)) ++
  ((x.1.sort (· ≤ ·)).map fun n => ((1 : Fin 3), n)) ++
  ((b.1.sort (· ≤ ·)).map fun r => ((2 : Fin 3), r))

/-- `(0, 1, ∞)` Pfaffian equals `(-1)^{|b|(|b|+1)/2} · twoPtFusionDef e' g e a x b`. -/
private lemma pfaffian_kInf_eq {e g e' : ℕ} (a : StrictPart e) (x : StrictPart g) (b : StrictPart e') :
    pfaffianList kInf (verts3 a x b) =
      (-1 : ℤ) ^ (b.1.card * (b.1.card + 1) / 2) * twoPtFusionDef e' g e a x b := by
  let L2 : List (Fin 2 × ℕ) :=
    ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)) ++
    ((x.1.sort (· ≤ ·)).map fun n => ((1 : Fin 2), n))
  let emb : Fin 2 × ℕ → Fin 3 × ℕ := fun p => (Fin.castSucc p.1, p.2)
  let u : Fin L2.length → Fin 3 × ℕ := fun i => emb (L2.get i)
  let v : Fin b.1.card → Fin 3 × ℕ := fun c =>
    ((2 : Fin 3), (b.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2))
  have hv3 : verts3 a x b = List.ofFn u ++ List.ofFn v := by
    unfold verts3
    congr 1
    · apply List.ext_getElem
      · simp [L2, u]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, u, List.get_eq_getElem, emb]
        by_cases hlt : i < (a.1.sort (· ≤ ·)).length
        · have hlt' : i < ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)).length := by simpa using hlt
          have hlt3 : i < ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length := by simpa using hlt
          simp only [L2, List.getElem_append_left hlt', List.getElem_append_left hlt3, List.getElem_map]
          rfl
        · have hge : ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)).length ≤ i := by
            simp only [List.length_map]; exact Nat.le_of_not_lt hlt
          have hge3 : ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length ≤ i := by
            simp only [List.length_map]; exact Nat.le_of_not_lt hlt
          simp only [L2, List.getElem_append_right hge, List.getElem_append_right hge3, List.getElem_map,
            List.length_map]
          rfl
    · apply List.ext_getElem
      · simp [v]
      · intro i hi1 hi2; simp [v]
  rw [hv3, pfaffianList_block_expand kInf L2.length b.1.card u v (fun _ _ => by simp [kInf, v])]
  unfold twoPtFusionDef clusterFusion
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsub_u : ∀ T : Finset (Fin L2.length), sublistVec u T = (sublistVec L2.get T).map emb := by
    intro T; simp [sublistVec, u, List.map_map]
  have hpf_eq : pfaffianList kInf (sublistVec u S) = pfaffianList twoPtIntraZ (sublistVec L2.get S) := by
    rw [hsub_u S, pfaffianList_map]
    refine pfaffianList_congr _ fun p _ q _ => ?_
    rcases p with ⟨sp, mp⟩; rcases q with ⟨sq, mq⟩
    fin_cases sp <;> fin_cases sq <;> simp [emb, kInf, twoPtIntraZ]
  rw [hpf_eq]
  unfold wedgeCoeff
  by_cases hcard : Sᶜ.card = b.1.card
  · have hlen_sc : (sublistVec L2.get Sᶜ).length = b.1.card := by rw [sublistVec_length, hcard]
    rw [dif_pos hcard, dif_pos hlen_sc]
    have hentry : ∀ r c : Fin b.1.card,
        kInf ((sublistVec u Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) (v c) =
        - ((Nat.choose ((b.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2))
              ((sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)).2 : ℤ) *
            (![(0 : ℤ), 1] ((sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)).1) ^
              (((b.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)) -
                ((sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)).2)) := by
      intro r c
      have hu_r : (sublistVec u Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2) =
          emb ((sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) := by
        simp [hsub_u]
      rw [hu_r]
      set p := (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)
      set bc := (b.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
      rcases p with ⟨sp, mp⟩
      fin_cases sp
      · dsimp only
        have h02 : kInf (emb (⟨0, by decide⟩, mp)) (v c) = if mp = bc then -1 else 0 := by
          simp [emb, kInf, v, bc]
        rw [h02]
        change (if mp = bc then (-1 : ℤ) else 0) = - ((Nat.choose bc mp : ℤ) * (![(0 : ℤ), 1] (0 : Fin 2)) ^ (bc - mp))
        simp only [Matrix.cons_val_zero]
        by_cases hmb : mp = bc
        · subst hmb; simp
        · rw [if_neg hmb]
          by_cases hlt : bc < mp
          · rw [Nat.choose_eq_zero_of_lt hlt]; simp
          · rw [zero_pow (by omega : bc - mp ≠ 0)]; simp
      · dsimp only
        have h12 : kInf (emb (⟨1, by decide⟩, mp)) (v c) = - (Nat.choose bc mp : ℤ) := by
          simp [emb, kInf, v, bc]
        rw [h12]
        change - (Nat.choose bc mp : ℤ) = - ((Nat.choose bc mp : ℤ) * (![(0 : ℤ), 1] (1 : Fin 2)) ^ (bc - mp))
        simp
    have hmat :
        (Matrix.of fun r c : Fin b.1.card =>
          kInf ((sublistVec u Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)) (v c)) =
        - (Matrix.of fun r c : Fin b.1.card =>
          let g0 := (b.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
          let u0 := (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard]; exact r.2)
          (Nat.choose g0 u0.2 : ℤ) * (![(0 : ℤ), 1] u0.1) ^ (g0 - u0.2)) := by
      ext r c; simp only [Matrix.neg_apply, Matrix.of_apply, hentry]
    rw [hmat, Matrix.det_neg, Fintype.card_fin]
    have hexp : b.1.card * (b.1.card + 1) / 2 = b.1.card + b.1.card * (b.1.card - 1) / 2 := by
      cases hc : b.1.card with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [show (k + 1) * (k + 1 + 1) = 2 * (k + 1) + (k + 1) * k by ring,
          Nat.mul_add_div (by omega : 0 < 2)]
    rw [hexp, pow_add]; ring
  · have hlen_sc : (sublistVec L2.get Sᶜ).length ≠ b.1.card := by rw [sublistVec_length]; exact hcard
    rw [dif_neg hcard, dif_neg hlen_sc]; ring

/-- Bilinear inversion identity for `kInf` under `0 ↔ 2` and `S` at site `1`. -/
private lemma kInf_bilin_inv (Mbound : ℕ) (p0 q0 : Fin 3 × Fin Mbound) :
    let β := Fin 3 × Fin Mbound
    let Mβ : β → β → ℤ := fun p q => kInf (p.1, p.2.1) (q.1, q.2.1)
    let c0 : β → β → ℤ := fun u p =>
      match u.1 with
      | 0 => if p = (2, u.2) then 1 else 0
      | 1 => if p.1 = 1 ∧ p.2.1 ≤ u.2.1 then
               (-1 : ℤ) ^ u.2.1 * (Nat.choose u.2.1 p.2.1 : ℤ)
             else 0
      | 2 => if p = (0, u.2) then 1 else 0
    (∑ p : β, ∑ q : β, c0 p0 p * c0 q0 q * Mβ p q) = - Mβ p0 q0 := by
  intro β Mβ c0
  have hsum_single : ∀ (a0 : β) (F : β → ℤ),
      (∑ p : β, (if p = a0 then (1 : ℤ) else 0) * F p) = F a0 := fun a0 F => by
    rw [Finset.sum_eq_single a0]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hsum_site1 : ∀ (n : Fin Mbound) (F : ℕ → ℤ),
      (∑ p : β, (if p.1 = 1 ∧ p.2.1 ≤ n.1 then
          (-1 : ℤ) ^ n.1 * (Nat.choose n.1 p.2.1 : ℤ) else 0) * F p.2.1) =
      ∑ f ∈ Finset.range (n.1 + 1), (-1 : ℤ) ^ n.1 * (Nat.choose n.1 f : ℤ) * F f := by
    intro n F
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : (∑ x : Fin Mbound, (if ((0 : Fin 3), x).1 = 1 ∧ x.1 ≤ n.1 then
        (-1 : ℤ) ^ n.1 * (Nat.choose n.1 x.1 : ℤ) else 0) * F x.1) = 0 := by simp
    have h2 : (∑ x : Fin Mbound, (if ((2 : Fin 3), x).1 = 1 ∧ x.1 ≤ n.1 then
        (-1 : ℤ) ^ n.1 * (Nat.choose n.1 x.1 : ℤ) else 0) * F x.1) = 0 := by simp
    rw [h0, h2, zero_add, add_zero]
    have hite : (∑ x : Fin Mbound,
        (if ((1 : Fin 3), x).1 = 1 ∧ x.1 ≤ n.1 then
          (-1 : ℤ) ^ n.1 * (Nat.choose n.1 x.1 : ℤ) else 0) * F x.1) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin Mbound => x.1 ≤ n.1),
          (-1 : ℤ) ^ n.1 * (Nat.choose n.1 x.1 : ℤ) * F x.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by by_cases h : x.1 ≤ n.1 <;> simp [h]
    rw [hite]
    have hfilt : (Finset.univ.filter (fun x : Fin Mbound => x.1 ≤ n.1)) =
        (Finset.range (n.1 + 1)).attach.image
          (fun f => (⟨f.1, by have := Finset.mem_range.mp f.2; omega⟩ : Fin Mbound)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x.1, by omega, rfl⟩
      · rintro ⟨f, hf, hEq⟩; rw [← hEq]; simp only; omega
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Subtype.ext (congrArg Fin.val h))]
    simpa using Finset.sum_attach (Finset.range (n.1 + 1))
      (fun f => (-1 : ℤ) ^ n.1 * (Nat.choose n.1 f : ℤ) * F f)
  rcases p0 with ⟨si, ni⟩; rcases q0 with ⟨sj, nj⟩
  fin_cases si <;> fin_cases sj
  · -- (0, 0)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (2, ni) then (1 : ℤ) else 0) * (if q = (2, nj) then 1 else 0) * Mβ p q =
        (if p = (2, ni) then (1 : ℤ) else 0) * ((if q = (2, nj) then (1 : ℤ) else 0) * Mβ p q) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single, Mβ, kInf]; simp
  · -- (0, 1)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (2, ni) then (1 : ℤ) else 0) *
        (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ p q =
        (if p = (2, ni) then (1 : ℤ) else 0) *
        ((if q.1 = 1 ∧ q.2.1 ≤ nj.1 then (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ p q) :=
      fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single]
    have hrew : (∑ q : β, (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then
          (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ (2, ni) q) =
        (∑ q : β, (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then
          (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * (Nat.choose ni.1 q.2.1 : ℤ)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.1 = 1 ∧ q.2.1 ≤ nj.1
      · rw [if_pos hq]; simp [Mβ, kInf, hq.1]
      · rw [if_neg hq]; ring
    rw [hrew, hsum_site1 nj (fun f => (Nat.choose ni.1 f : ℤ))]
    have hpull : (∑ f ∈ Finset.range (nj.1 + 1), (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 f : ℤ) * (Nat.choose ni.1 f : ℤ)) =
        (-1 : ℤ) ^ nj.1 * ∑ f ∈ Finset.range (nj.1 + 1), (Nat.choose nj.1 f : ℤ) * (Nat.choose ni.1 f : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, vandermonde_int ni.1 nj.1]
    have hM01 : Mβ (⟨0, by decide⟩, ni) (⟨1, by decide⟩, nj) = twoPtKernelZ ni.1 nj.1 := by simp [Mβ, kInf]
    rw [hM01]; simp only [twoPtKernelZ, pow_succ]; ring
  · -- (0, 2)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (2, ni) then (1 : ℤ) else 0) * (if q = (0, nj) then 1 else 0) * Mβ p q =
        (if p = (2, ni) then (1 : ℤ) else 0) * ((if q = (0, nj) then (1 : ℤ) else 0) * Mβ p q) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single, Mβ, kInf]
    by_cases h : ni.1 = nj.1 <;> simp [h]
  · -- (1, 0)
    dsimp only [c0]
    rw [Finset.sum_comm]
    have : ∀ q p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) *
        (if q = (2, nj) then (1 : ℤ) else 0) * Mβ p q =
        (if q = (2, nj) then (1 : ℤ) else 0) *
        ((if p.1 = 1 ∧ p.2.1 ≤ ni.1 then (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) * Mβ p q) :=
      fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single]
    have hrew : (∑ p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then
          (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) * Mβ p (2, nj)) =
        (∑ p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then
          (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) * (- (Nat.choose nj.1 p.2.1 : ℤ))) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = 1 ∧ p.2.1 ≤ ni.1
      · rw [if_pos hp]; simp [Mβ, kInf, hp.1]
      · rw [if_neg hp]; ring
    rw [hrew, hsum_site1 ni (fun f => - (Nat.choose nj.1 f : ℤ))]
    have hpull : (∑ f ∈ Finset.range (ni.1 + 1), (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 f : ℤ) * - (Nat.choose nj.1 f : ℤ)) =
        - ((-1 : ℤ) ^ ni.1 * ∑ f ∈ Finset.range (ni.1 + 1), (Nat.choose ni.1 f : ℤ) * (Nat.choose nj.1 f : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, vandermonde_int nj.1 ni.1]
    have hM10 : Mβ (⟨1, by decide⟩, ni) (⟨0, by decide⟩, nj) = - twoPtKernelZ nj.1 ni.1 := by simp [Mβ, kInf]
    rw [hM10]; simp only [twoPtKernelZ, pow_succ]; ring
  · -- (1, 1)
    dsimp only [c0]
    have h0 : ∀ p q : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) *
        (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ p q = 0 := by
      intro p q; split_ifs with h1 h2
      · simp [Mβ, kInf, h1.1, h2.1]
      · ring
      · ring
      · ring
    simp_rw [h0, Finset.sum_const_zero]; simp [Mβ, kInf]
  · -- (1, 2)
    dsimp only [c0]
    rw [Finset.sum_comm]
    have : ∀ q p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) *
        (if q = (0, nj) then (1 : ℤ) else 0) * Mβ p q =
        (if q = (0, nj) then (1 : ℤ) else 0) *
        ((if p.1 = 1 ∧ p.2.1 ≤ ni.1 then (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) * Mβ p q) :=
      fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single]
    have hrew : (∑ p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then
          (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) * Mβ p (0, nj)) =
        (∑ p : β, (if p.1 = 1 ∧ p.2.1 ≤ ni.1 then
          (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 p.2.1 : ℤ) else 0) *
            ((-1 : ℤ) ^ p.2.1 * (Nat.choose (nj.1 + p.2.1) nj.1 : ℤ))) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p.1 = 1 ∧ p.2.1 ≤ ni.1
      · rw [if_pos hp]
        have hM10 : Mβ p (0, nj) = - twoPtKernelZ nj.1 p.2.1 := by simp [Mβ, kInf, hp.1]
        rw [hM10]; simp only [twoPtKernelZ, pow_succ]; ring
      · rw [if_neg hp]; ring
    rw [hrew, hsum_site1 ni (fun f => (-1 : ℤ) ^ f * (Nat.choose (nj.1 + f) nj.1 : ℤ))]
    have hreg : (∑ f ∈ Finset.range (ni.1 + 1), (-1 : ℤ) ^ ni.1 * (Nat.choose ni.1 f : ℤ) *
          ((-1 : ℤ) ^ f * (Nat.choose (nj.1 + f) nj.1 : ℤ))) =
        ∑ f ∈ Finset.range (ni.1 + 1), (-1 : ℤ) ^ (ni.1 + f) * (Nat.choose ni.1 f : ℤ) *
          (Nat.choose (nj.1 + f) nj.1 : ℤ) := by
      refine Finset.sum_congr rfl fun _ _ => by rw [pow_add]; ring
    rw [hreg, alt_choose_sum nj.1 ni.1]; simp [Mβ, kInf]
  · -- (2, 0)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (0, ni) then (1 : ℤ) else 0) * (if q = (2, nj) then 1 else 0) * Mβ p q =
        (if p = (0, ni) then (1 : ℤ) else 0) * ((if q = (2, nj) then (1 : ℤ) else 0) * Mβ p q) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single, Mβ, kInf]
    by_cases h : ni.1 = nj.1 <;> simp [h]
  · -- (2, 1)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (0, ni) then (1 : ℤ) else 0) *
        (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ p q =
        (if p = (0, ni) then (1 : ℤ) else 0) *
        ((if q.1 = 1 ∧ q.2.1 ≤ nj.1 then (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ p q) :=
      fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single]
    have hrew : (∑ q : β, (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then
          (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) * Mβ (0, ni) q) =
        (∑ q : β, (if q.1 = 1 ∧ q.2.1 ≤ nj.1 then
          (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 q.2.1 : ℤ) else 0) *
            (- ((-1 : ℤ) ^ q.2.1 * (Nat.choose (ni.1 + q.2.1) ni.1 : ℤ)))) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q.1 = 1 ∧ q.2.1 ≤ nj.1
      · rw [if_pos hq]
        have hM01 : Mβ (0, ni) q = twoPtKernelZ ni.1 q.2.1 := by simp [Mβ, kInf, hq.1]
        rw [hM01]; simp only [twoPtKernelZ, pow_succ]; ring
      · rw [if_neg hq]; ring
    rw [hrew, hsum_site1 nj (fun f => - ((-1 : ℤ) ^ f * (Nat.choose (ni.1 + f) ni.1 : ℤ)))]
    have hreg : (∑ f ∈ Finset.range (nj.1 + 1), (-1 : ℤ) ^ nj.1 * (Nat.choose nj.1 f : ℤ) *
          (- ((-1 : ℤ) ^ f * (Nat.choose (ni.1 + f) ni.1 : ℤ)))) =
        - ∑ f ∈ Finset.range (nj.1 + 1), (-1 : ℤ) ^ (nj.1 + f) * (Nat.choose nj.1 f : ℤ) *
          (Nat.choose (ni.1 + f) ni.1 : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun _ _ => by rw [pow_add]; ring
    rw [hreg, alt_choose_sum ni.1 nj.1]; simp [Mβ, kInf]
  · -- (2, 2)
    dsimp only [c0]
    have : ∀ p q : β, (if p = (0, ni) then (1 : ℤ) else 0) * (if q = (0, nj) then 1 else 0) * Mβ p q =
        (if p = (0, ni) then (1 : ℤ) else 0) * ((if q = (0, nj) then (1 : ℤ) else 0) * Mβ p q) := fun _ _ => by ring
    simp_rw [this, ← Finset.mul_sum, hsum_single, Mβ, kInf]; simp

/-- Sign parity identity for Step 1 seam transposition when `da + dx + db = 2 * m`. -/
private lemma seam_sign_parity (da dx db m : ℕ) (h2m : da + dx + db = 2 * m) :
    (-1 : ℤ) ^ m * (-1 : ℤ) ^ (db * (db + 1) / 2) *
      ((-1 : ℤ) ^ (da * dx + da * db + dx * db) * (-1 : ℤ) ^ (da * (da + 1) / 2)) =
    (-1 : ℤ) ^ (dx * (dx + 1) / 2) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  have hpow_mod : ∀ a b : ℕ, a % 2 = b % 2 → (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
    intro a b hab
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, hab, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  apply hpow_mod
  have hA := Nat.mul_div_cancel' (Nat.even_mul_succ_self da).two_dvd
  have hB := Nat.mul_div_cancel' (Nat.even_mul_succ_self db).two_dvd
  have hX := Nat.mul_div_cancel' (Nat.even_mul_succ_self dx).two_dvd
  have hsum :
      2 * (m + db * (db + 1) / 2 + (da * dx + da * db + dx * db + da * (da + 1) / 2) +
        dx * (dx + 1) / 2) =
      2 * m + db * (db + 1) + 2 * (da * dx + da * db + dx * db) + da * (da + 1) + dx * (dx + 1) := by
    omega
  have hsq :
      2 * m + db * (db + 1) + 2 * (da * dx + da * db + dx * db) + da * (da + 1) + dx * (dx + 1) =
      (da + dx + db) * (da + dx + db) + 2 * (da + dx + db) := by
    rw [← h2m]; ring
  rw [hsq, h2m] at hsum
  have hdiv :
      m + db * (db + 1) / 2 + (da * dx + da * db + dx * db + da * (da + 1) / 2) +
        dx * (dx + 1) / 2 = 2 * (m * m + m) := by
    have : (2 * m) * (2 * m) + 2 * (2 * m) = 2 * (2 * (m * m + m)) := by ring
    omega
  omega

/-- **Step 1 (Seam transposition over `ℤ` for `twoPtFusionDef`):**
`[I_{e'}^{e, g}(a, x)]_b = (-1)^{|x|(|x|+1)/2} ∑_{j ≤ g} ∑_y (S_j x)_y [I_e^{e', j}(b, y)]_a`. -/
private theorem twoPtFusionDef_seam_transpose (e e' g : ℕ)
    (a : StrictPart e) (x : StrictPart g) (b : StrictPart e') :
    twoPtFusionDef e' g e a x b =
      (-1 : ℤ) ^ (x.1.card * (x.1.card + 1) / 2) *
        ∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
          seamShiftZ g j.1 x y * twoPtFusionDef e j.1 e' b y a := by
  let da := a.1.card; let dx := x.1.card; let db := b.1.card
  by_cases hodd : (da + dx + db) % 2 = 1
  · have h1 : twoPtFusionDef e' g e a x b = 0 := by
      have hpf := pfaffian_kInf_eq a x b
      have hlen : (verts3 a x b).length = da + dx + db := by simp [verts3, da, dx, db]; omega
      rw [pfaffianList_odd kInf _ (by rw [hlen]; exact hodd)] at hpf
      have hu : (-1 : ℤ) ^ (db * (db + 1) / 2) ≠ 0 := by
        rcases neg_one_pow_eq_or ℤ (db * (db + 1) / 2) with h | h <;> omega
      exact (mul_eq_zero.mp hpf.symm).resolve_left hu
    have h2 : (∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
        seamShiftZ g j.1 x y * twoPtFusionDef e j.1 e' b y a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : dx = y.1.card
      · have hpf := pfaffian_kInf_eq b y a
        have hlen : (verts3 b y a).length = db + y.1.card + da := by simp [verts3, da, db]; omega
        rw [pfaffianList_odd kInf _ (by rw [hlen]; omega)] at hpf
        have hu : (-1 : ℤ) ^ (da * (da + 1) / 2) ≠ 0 := by
          rcases neg_one_pow_eq_or ℤ (da * (da + 1) / 2) with h | h <;> omega
        rw [(mul_eq_zero.mp hpf.symm).resolve_left hu, mul_zero]
      · unfold seamShiftZ; rw [dif_neg hxy, zero_mul]
    rw [h1, h2, mul_zero]
  let m := (da + dx + db) / 2
  have h2m : da + dx + db = 2 * m := by omega
  let Mbound := e + g + e' + 1
  let β := Fin 3 × Fin Mbound
  let Mβ : β → β → ℤ := fun p q => kInf (p.1, p.2.1) (q.1, q.2.1)
  have hMβ_diag : ∀ p, Mβ p p = 0 := fun p => kInf_diag _
  have hMβ_skew : ∀ p q, Mβ q p = - Mβ p q := fun p q => kInf_skew _ _
  have ha_lt : ∀ i : Fin da, (a.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) < Mbound := by
    intro i
    have hmem : (a.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) ∈ a.1 :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have := Finset.mem_range.mp (strictPart_subset_range a hmem); omega
  have hx_lt : ∀ i : Fin dx, (x.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) < Mbound := by
    intro i
    have hmem : (x.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) ∈ x.1 :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have := Finset.mem_range.mp (strictPart_subset_range x hmem); omega
  have hb_lt : ∀ i : Fin db, (b.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) < Mbound := by
    intro i
    have hmem : (b.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2) ∈ b.1 :=
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have := Finset.mem_range.mp (strictPart_subset_range b hmem); omega
  let v3 : Fin (da + dx + db) → β := fun i =>
    if h1 : i.1 < da then
      (0, ⟨(a.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact h1), ha_lt ⟨i.1, h1⟩⟩)
    else if h2 : i.1 < da + dx then
      (1, ⟨(x.1.sort (· ≤ ·))[i.1 - da]'(by rw [Finset.length_sort]; omega), hx_lt ⟨i.1 - da, by omega⟩⟩)
    else
      (2, ⟨(b.1.sort (· ≤ ·))[i.1 - da - dx]'(by rw [Finset.length_sort]; omega), hb_lt ⟨i.1 - da - dx, by omega⟩⟩)
  let c0 : β → β → ℤ := fun u p =>
    match u.1 with
    | 0 => if p = (2, u.2) then 1 else 0
    | 1 => if p.1 = 1 ∧ p.2.1 ≤ u.2.1 then
             (-1 : ℤ) ^ u.2.1 * (Nat.choose u.2.1 p.2.1 : ℤ) else 0
    | 2 => if p = (0, u.2) then 1 else 0
  let c : Fin (da + dx + db) → β → ℤ := fun i q => c0 (v3 i) q
  have hml := pfaffianList_multilinearity Mβ (da + dx + db) c
  have hLHS_ml :
      pfaffianList (fun i j : Fin (da + dx + db) => ∑ p : β, ∑ q : β, c i p * c j q * Mβ p q)
        (List.finRange (da + dx + db)) =
      (-1 : ℤ) ^ m * pfaffianList kInf (verts3 a x b) := by
    rw [pfaffianList_congr _ fun i _ j _ => kInf_bilin_inv Mbound (v3 i) (v3 j)]
    rw [pfaffianList_neg, List.length_finRange, ← pfaffianList_map]
    change (-1 : ℤ) ^ m * _ = _
    congr 1
    have hmap_eq : (List.finRange (da + dx + db)).map (fun i => ((v3 i).1, (v3 i).2.1)) = verts3 a x b := by
      unfold verts3
      apply List.ext_getElem
      · simp [da, dx, db]; omega
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_finRange]
        by_cases h1 : k < da
        · have hl12 : k < (((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)) ++
              ((x.1.sort (· ≤ ·)).map fun n => ((1 : Fin 3), n))).length := by
            simp only [List.length_append, List.length_map, Finset.length_sort]; omega
          have hl1 : k < ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length := by
            simp only [List.length_map, Finset.length_sort]; exact h1
          rw [List.getElem_append_left hl12, List.getElem_append_left hl1]
          simp [v3, h1]
        · by_cases h2 : k < da + dx
          · have hl12 : k < (((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)) ++
                ((x.1.sort (· ≤ ·)).map fun n => ((1 : Fin 3), n))).length := by
              simp only [List.length_append, List.length_map, Finset.length_sort]; exact h2
            have hge1 : ((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length ≤ k := by
              simp only [List.length_map, Finset.length_sort]; exact Nat.le_of_not_lt h1
            rw [List.getElem_append_left hl12, List.getElem_append_right hge1]
            simp [v3, h1, h2, da]
          · have hge12 : (((a.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)) ++
                ((x.1.sort (· ≤ ·)).map fun n => ((1 : Fin 3), n))).length ≤ k := by
              simp only [List.length_append, List.length_map, Finset.length_sort]; omega
            rw [List.getElem_append_right hge12]
            simp [v3, h1, h2, da, dx, Nat.sub_sub]
    rw [← hmap_eq, pfaffianList_map]
  rw [hLHS_ml] at hml
  let xVal : Fin dx → ℕ := fun r => (x.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2)
  let L_a2 : List β := List.ofFn fun i : Fin da =>
    (2, ⟨(a.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2), ha_lt i⟩)
  let L_b0 : List β := List.ofFn fun i : Fin db =>
    (0, ⟨(b.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact i.2), hb_lt i⟩)
  let mkF : (Fin dx → Fin Mbound) → Fin (da + dx + db) → β := fun fx i =>
    if h1 : i.1 < da then
      (2, ⟨(a.1.sort (· ≤ ·))[i.1]'(by rw [Finset.length_sort]; exact h1), ha_lt ⟨i.1, h1⟩⟩)
    else if h2 : i.1 < da + dx then (1, fx ⟨i.1 - da, by omega⟩)
    else (0, ⟨(b.1.sort (· ≤ ·))[i.1 - da - dx]'(by rw [Finset.length_sort]; omega), hb_lt ⟨i.1 - da - dx, by omega⟩⟩)
  have hRHS_collapse :
      (∑ f : Fin (da + dx + db) → β, (∏ i, c i (f i)) * pfaffianList Mβ (List.ofFn f)) =
      (-1 : ℤ) ^ (da * dx + da * db + dx * db) *
        ∑ fx : Fin dx → Fin Mbound,
          (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ)) *
            pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2) := by
    have hinj : Function.Injective mkF := by
      intro fx1 fx2 h; funext r
      have := congrFun h ⟨da + r.1, by omega⟩
      simp only [mkF, show ¬ (da + r.1 < da) by omega, ↓reduceDIte, show da + r.1 < da + dx by omega,
        Nat.add_sub_cancel_left] at this
      exact congrArg Prod.snd this
    have hvan : ∀ f : Fin (da + dx + db) → β, f ∉ Finset.univ.image mkF →
        (∏ i, c i (f i)) * pfaffianList Mβ (List.ofFn f) = 0 := by
      intro f hf
      suffices (∏ i, c i (f i)) = 0 by rw [this, zero_mul]
      by_contra hnz
      apply hf; rw [Finset.mem_image]
      refine ⟨fun r => (f ⟨da + r.1, by omega⟩).2, Finset.mem_univ _, ?_⟩
      funext i
      have hci := Finset.prod_ne_zero_iff.mp hnz i (Finset.mem_univ i)
      by_cases h1 : i.1 < da
      · have hc0 : c i (f i) = if f i = (2, (v3 i).2) then 1 else 0 := by simp [c, c0, v3, h1]
        rw [hc0] at hci
        have hfi : f i = (2, (v3 i).2) := by by_contra h; rw [if_neg h] at hci; exact hci rfl
        simp [mkF, h1, hfi, v3]
      · by_cases h2 : i.1 < da + dx
        · have hv1 : (v3 i).1 = 1 := by simp [v3, h1, h2]
          have hc1 : c i (f i) = if (f i).1 = 1 ∧ (f i).2.1 ≤ (v3 i).2.1 then
              (-1 : ℤ) ^ (v3 i).2.1 * (Nat.choose (v3 i).2.1 (f i).2.1 : ℤ) else 0 := by
            simp only [c, c0, hv1]
          rw [hc1] at hci
          have hfi1 : (f i).1 = 1 := by by_contra h; rw [if_neg (by tauto)] at hci; exact hci rfl
          have hidx : (⟨da + (i.1 - da), by have hi := i.2; omega⟩ : Fin (da + dx + db)) = i := by
            ext; dsimp; omega
          simp only [mkF, dif_neg h1, dif_pos h2, hidx]; exact Prod.ext hfi1.symm rfl
        · have hc2 : c i (f i) = if f i = (0, (v3 i).2) then 1 else 0 := by simp [c, c0, v3, h1, h2]
          rw [hc2] at hci
          have hfi : f i = (0, (v3 i).2) := by by_contra h; rw [if_neg h] at hci; exact hci rfl
          simp [mkF, h1, h2, hfi, v3]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image mkF)) (fun f _ hf => hvan f hf)]
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun fx _ => ?_
    have hprod : (∏ i : Fin (da + dx + db), c i (mkF fx i)) =
        ∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ) := by
      rw [Fin.prod_univ_add, Fin.prod_univ_add]
      have hp1 : (∏ i : Fin da, c (Fin.castAdd db (Fin.castAdd dx i)) (mkF fx (Fin.castAdd db (Fin.castAdd dx i)))) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [c, c0, v3, mkF, i.2]
      have hp3 : (∏ i : Fin db, c (Fin.natAdd (da + dx) i) (mkF fx (Fin.natAdd (da + dx) i))) = 1 :=
        Finset.prod_eq_one fun i _ => by
          have h1 : ¬ ((Fin.natAdd (da + dx) i).1 < da) := by simp; omega
          have h2 : ¬ ((Fin.natAdd (da + dx) i).1 < da + dx) := by simp
          simp only [c, c0, v3, mkF, dif_neg h1, dif_neg h2]; simp
      rw [hp1, hp3, one_mul, mul_one]
      refine Finset.prod_congr rfl fun r _ => ?_
      have h1 : ¬ ((Fin.castAdd db (Fin.natAdd da r)).1 < da) := by simp
      have h2 : (Fin.castAdd db (Fin.natAdd da r)).1 < da + dx := by simp [r.2]
      have hv_r : v3 (Fin.castAdd db (Fin.natAdd da r)) = (1, ⟨xVal r, hx_lt r⟩) := by
        simp [v3, xVal]
      have hm_r : mkF fx (Fin.castAdd db (Fin.natAdd da r)) = (1, fx r) := by
        simp [mkF]
      simp only [c, c0, hv_r, hm_r, true_and]
      split_ifs with hle
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hswap : pfaffianList Mβ (List.ofFn (mkF fx)) =
        (-1 : ℤ) ^ (da * dx + da * db + dx * db) *
          pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2) := by
      have hof : List.ofFn (mkF fx) = L_a2 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_b0 := by
        apply List.ext_getElem
        · simp [L_a2, L_b0]; omega
        · intro k hk1 hk2
          simp only [List.getElem_ofFn]
          by_cases h1 : k < da
          · rw [List.getElem_append_left (by simp [L_a2]; omega),
              List.getElem_append_left (by simp [L_a2, h1])]
            simp [mkF, L_a2, h1]
          · by_cases h2 : k < da + dx
            · rw [List.getElem_append_left (by simp [L_a2]; omega),
                List.getElem_append_right (by simp [L_a2]; omega)]
              simp [mkF, L_a2, h1, h2]
            · rw [List.getElem_append_right (by simp [L_a2]; omega)]
              simp [mkF, L_a2, L_b0, h1, h2, Nat.sub_sub]
      rw [hof, List.append_assoc, pfaffianList_append_comm hMβ_skew L_a2]
      have hcomm2 := pfaffianList_swap_blocks_mid hMβ_skew [] (List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r))) L_b0 L_a2
      simp only [List.nil_append] at hcomm2
      rw [hcomm2]
      simp only [L_a2, L_b0, List.length_append, List.length_ofFn]
      rw [← mul_assoc, ← pow_add]; congr 1; congr 1; ring
    rw [hprod, hswap]; ring
  rw [hRHS_collapse] at hml
  -- Group fx by its sorted image y : StrictPart j.1
  let targetIdx := Σ j : Fin (g + 1), { y : StrictPart j.1 // y.1.card = dx }
  let goodFx : Finset (Fin dx → Fin Mbound) :=
    Finset.univ.filter fun fx => Function.Injective fx ∧ ∀ r : Fin dx, (fx r).1 ≤ xVal r
  have hsum_good :
      (∑ fx : Fin dx → Fin Mbound,
        (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ)) *
          pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2)) =
      ∑ jy : targetIdx, seamShiftZ g jy.1.1 x jy.2.1 * pfaffianList kInf (verts3 b jy.2.1 a) := by
    have hfilt_eq :
        (∑ fx : Fin dx → Fin Mbound,
          (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ)) *
            pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2)) =
        ∑ fx ∈ goodFx,
          (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ)) *
            pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun fx _ hfx => ?_
      simp only [goodFx, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall, not_le] at hfx
      rcases hfx with hni | ⟨r₀, hr₀⟩
      · unfold Function.Injective at hni; push Not at hni
        obtain ⟨r1, r2, heq, hne⟩ := hni
        let big : Fin (db + dx + da) → β := fun k =>
          if h1 : k.1 < db then L_b0[k.1]'(by simp [L_b0, h1])
          else if h2 : k.1 < db + dx then ((1 : Fin 3), fx ⟨k.1 - db, by omega⟩)
          else L_a2[k.1 - db - dx]'(by simp [L_a2]; omega)
        have hbig : L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2 = List.ofFn big := by
          apply List.ext_getElem
          · simp [L_b0, L_a2]; omega
          · intro k hk1 hk2
            simp only [List.getElem_ofFn, big]
            by_cases h1 : k < db
            · rw [List.getElem_append_left (by simp [L_b0]; omega),
                List.getElem_append_left (by simp [L_b0, h1])]; simp [h1]
            · by_cases h2 : k < db + dx
              · rw [List.getElem_append_left (by simp [L_b0]; omega),
                  List.getElem_append_right (by simp [L_b0]; omega)]; simp [L_b0, h1, h2]
              · rw [List.getElem_append_right (by simp [L_b0]; omega)]
                simp [L_b0, L_a2, h1, h2, Nat.sub_sub]
        rw [hbig, pfaffianList_dup_ofFn hMβ_diag hMβ_skew big
          (i := ⟨db + r1.1, by omega⟩) (j := ⟨db + r2.1, by omega⟩)
          (fun h => hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
          (by simp [big, heq]), mul_zero]
      · rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [Nat.choose_eq_zero_of_lt hr₀]; simp), zero_mul]
    rw [hfilt_eq]
    let mkFx : targetIdx × Equiv.Perm (Fin dx) → Fin dx → Fin Mbound := fun ⟨⟨j, ⟨y, hy⟩⟩, σ⟩ r =>
      let yr := (y.1.sort (· ≤ ·))[(σ r).1]'(by rw [Finset.length_sort, hy]; exact (σ r).2)
      ⟨yr, by
        have hmem : yr ∈ y.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have := Finset.mem_range.mp (strictPart_subset_range y hmem)
        have := Nat.lt_succ_iff.mp j.2; omega⟩
    have hmkFx_inj : Function.Injective mkFx := by
      rintro ⟨⟨j1, ⟨y1, hy1⟩⟩, σ1⟩ ⟨⟨j2, ⟨y2, hy2⟩⟩, σ2⟩ heq
      have himg : ∀ (j : Fin (g + 1)) (y : StrictPart j.1) (hy : y.1.card = dx) (σ : Equiv.Perm (Fin dx)),
          (Finset.univ.image (fun r : Fin dx => (mkFx (⟨j, ⟨y, hy⟩⟩, σ) r).1)) = y.1 := by
        intro j y hy σ; ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, mkFx]
        constructor
        · rintro ⟨r, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        · intro hz
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
          have hi' : i < dx := by rw [Finset.length_sort, hy] at hi; exact hi
          exact ⟨σ.symm ⟨i, hi'⟩, by simp [hget]⟩
      have hy_eq : y1.1 = y2.1 := by rw [← himg j1 y1 hy1 σ1, ← himg j2 y2 hy2 σ2, heq]
      have hj_eq : j1 = j2 := Fin.ext (by rw [← y1.2, ← y2.2, hy_eq])
      subst hj_eq
      have hy_sub : y1 = y2 := Subtype.ext hy_eq
      subst hy_sub
      have hσ_eq : σ1 = σ2 := by
        ext r
        have hr := congrArg Fin.val (congrFun heq r)
        simp only [mkFx] at hr
        exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) y1.1)).mp hr
      subst hσ_eq; rfl
    have hgood_sub : goodFx ⊆ Finset.univ.image mkFx := by
      intro fx hfx
      simp only [goodFx, Finset.mem_filter, Finset.mem_univ, true_and] at hfx
      obtain ⟨hinj, hle⟩ := hfx
      let S : Finset ℕ := Finset.univ.image (fun r : Fin dx => (fx r).1)
      have hval_inj : Function.Injective (fun r : Fin dx => (fx r).1) := fun _ _ h => hinj (Fin.ext h)
      have hScard : S.card = dx := by rw [Finset.card_image_of_injective _ hval_inj, Finset.card_fin]
      let jval : ℕ := ∑ z ∈ S, (2 * z + 1)
      have hjle : jval ≤ g := by
        have h1 : jval = ∑ r : Fin dx, (2 * (fx r).1 + 1) := Finset.sum_image (fun _ _ _ _ h => hval_inj h)
        have h2 : ∑ r : Fin dx, (2 * xVal r + 1) = g := by
          have himg_x : x.1 = Finset.univ.image xVal := by
            ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, xVal]
            constructor
            · intro hz
              obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
              exact ⟨⟨i, by rw [Finset.length_sort] at hi; exact hi⟩, hget⟩
            · rintro ⟨r, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          have hx_inj : Function.Injective xVal := fun _ _ h =>
            Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) x.1)).mp h)
          calc ∑ r : Fin dx, (2 * xVal r + 1) = ∑ z ∈ Finset.univ.image xVal, (2 * z + 1) :=
                (Finset.sum_image (f := fun z => 2 * z + 1) (fun _ _ _ _ h => hx_inj h)).symm
            _ = ∑ z ∈ x.1, (2 * z + 1) := by rw [← himg_x]
            _ = g := x.2
        rw [h1, ← h2]
        exact Finset.sum_le_sum fun r _ => by have := hle r; omega
      let j : Fin (g + 1) := ⟨jval, Nat.lt_succ_of_le hjle⟩
      let y : StrictPart j.1 := ⟨S, rfl⟩
      have hmem_sort : ∀ r : Fin dx, (fx r).1 ∈ S.sort (· ≤ ·) := fun r =>
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      let fσ : Fin dx → Fin dx := fun r =>
        ⟨(S.sort (· ≤ ·)).idxOf (fx r).1, by
          have := List.idxOf_lt_length_of_mem (hmem_sort r); rw [Finset.length_sort, hScard] at this; exact this⟩
      have hfσ_get : ∀ r : Fin dx,
          (S.sort (· ≤ ·))[(fσ r).1]'(by rw [Finset.length_sort, hScard]; exact (fσ r).2) = (fx r).1 :=
        fun r => List.getElem_idxOf _
      have hfσ_inj : Function.Injective fσ := fun r1 r2 h =>
        hval_inj ((hfσ_get r1).symm.trans (by rw [h]; exact hfσ_get r2))
      rw [Finset.mem_image]
      refine ⟨(⟨j, ⟨y, hScard⟩⟩, Equiv.ofBijective fσ (Finite.injective_iff_bijective.mp hfσ_inj)),
        Finset.mem_univ _, ?_⟩
      funext r; ext; exact hfσ_get r
    have hvan_out : ∀ fx ∈ Finset.univ.image mkFx, fx ∉ goodFx →
        (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (fx r).1 : ℤ)) *
          pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), fx r)) ++ L_a2) = 0 := by
      intro fx hmem hnot
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨⟨j, ⟨y, hy⟩⟩, σ⟩, _, rfl⟩
      have hinj_fx : Function.Injective (mkFx (⟨j, ⟨y, hy⟩⟩, σ)) := fun r1 r2 h =>
        σ.injective (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) y.1)).mp
          (congrArg Fin.val h)))
      simp only [goodFx, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_forall, not_le] at hnot
      rcases hnot with hni | ⟨r₀, hr₀⟩
      · exact absurd hinj_fx hni
      · rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [Nat.choose_eq_zero_of_lt hr₀]; simp), zero_mul]
    rw [Finset.sum_subset hgood_sub hvan_out,
      Finset.sum_image (fun _ _ _ _ h => hmkFx_inj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ⟨j, ⟨y, hy⟩⟩ _ => ?_
    let yVec : Fin dx → β := fun c =>
      let yc := (y.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hy]; exact c.2)
      ((1 : Fin 3), ⟨yc, by
        have hmem : yc ∈ y.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        have := Finset.mem_range.mp (strictPart_subset_range y hmem)
        have := Nat.lt_succ_iff.mp j.2; omega⟩)
    have hperm_eq : ∀ σ : Equiv.Perm (Fin dx),
        pfaffianList Mβ (L_b0 ++ List.ofFn (fun r : Fin dx => ((1 : Fin 3), mkFx (⟨j, ⟨y, hy⟩⟩, σ) r)) ++ L_a2) =
        (Equiv.Perm.sign σ : ℤ) * pfaffianList kInf (verts3 b y a) := by
      intro σ
      change pfaffianList Mβ (L_b0 ++ List.ofFn (yVec ∘ σ) ++ L_a2) = _
      rw [pfaffianList_perm_mid hMβ_skew L_b0 L_a2 yVec σ]
      congr 1
      have hmap : (L_b0 ++ List.ofFn yVec ++ L_a2).map (fun p : β => (p.1, p.2.1)) = verts3 b y a := by
        unfold verts3; simp only [List.map_append]
        congr 1
        · congr 1
          · apply List.ext_getElem <;> simp [L_b0, db]
          · apply List.ext_getElem <;> simp [yVec, hy]
        · apply List.ext_getElem <;> simp [L_a2, da]
      rw [← hmap, pfaffianList_map]
    simp_rw [hperm_eq]
    unfold seamShiftZ; rw [dif_pos hy.symm, ← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.permCongr (finCongr hy.symm)) _ _ fun σ => ?_
    rw [Equiv.Perm.sign_permCongr]
    have hprod_eq :
        (∏ r : Fin dx, (-1 : ℤ) ^ xVal r * (Nat.choose (xVal r) (mkFx (⟨j, ⟨y, hy⟩⟩, σ) r).1 : ℤ)) =
        ∏ r : Fin y.1.card,
          (-1 : ℤ) ^ ((x.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; change r.1 < dx; rw [← hy]; exact r.2)) *
            (Nat.choose ((x.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; change r.1 < dx; rw [← hy]; exact r.2))
              ((y.1.sort (· ≤ ·))[(((Equiv.permCongr (finCongr hy.symm)) σ) r).1]'(by
                rw [Finset.length_sort]; exact (((Equiv.permCongr (finCongr hy.symm)) σ) r).2)) : ℤ) := by
      refine Fintype.prod_equiv (finCongr hy.symm) _ _ fun r => ?_
      simp [xVal, mkFx]
    rw [hprod_eq]; simp only [Matrix.transpose_apply, Matrix.of_apply, Int.cast_id]; ring
  rw [hsum_good] at hml
  have htarget_eq :
      (∑ jy : targetIdx, seamShiftZ g jy.1.1 x jy.2.1 * pfaffianList kInf (verts3 b jy.2.1 a)) =
      (-1 : ℤ) ^ (da * (da + 1) / 2) *
        ∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
          seamShiftZ g j.1 x y * twoPtFusionDef e j.1 e' b y a := by
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    have hsub : (∑ y : { y : StrictPart j.1 // y.1.card = dx },
        seamShiftZ g j.1 x y.1 * pfaffianList kInf (verts3 b y.1 a)) =
        ∑ y : StrictPart j.1, seamShiftZ g j.1 x y * pfaffianList kInf (verts3 b y a) := by
      have h1 : (∑ y : { y : StrictPart j.1 // y.1.card = dx },
          seamShiftZ g j.1 x y.1 * pfaffianList kInf (verts3 b y.1 a)) =
          ∑ y ∈ Finset.univ.filter (fun y : StrictPart j.1 => y.1.card = dx),
            seamShiftZ g j.1 x y * pfaffianList kInf (verts3 b y a) :=
        Finset.sum_bij (fun y _ => y.1)
          (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      unfold seamShiftZ; rw [dif_neg (Ne.symm hy), zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [pfaffian_kInf_eq b y a]; ring
  rw [htarget_eq, pfaffian_kInf_eq a x b] at hml
  have hsq1 : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hsq2 : (-1 : ℤ) ^ (db * (db + 1) / 2) * (-1 : ℤ) ^ (db * (db + 1) / 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hcalc := congrArg (fun z : ℤ => (-1 : ℤ) ^ m * (-1 : ℤ) ^ (db * (db + 1) / 2) * z) hml
  calc twoPtFusionDef e' g e a x b
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * ((-1 : ℤ) ^ (db * (db + 1) / 2) * (-1 : ℤ) ^ (db * (db + 1) / 2)) *
          twoPtFusionDef e' g e a x b := by rw [hsq1, hsq2]; ring
    _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (db * (db + 1) / 2) *
          ((-1 : ℤ) ^ m * ((-1 : ℤ) ^ (db * (db + 1) / 2) * twoPtFusionDef e' g e a x b)) := by ring
    _ = (-1 : ℤ) ^ m * (-1 : ℤ) ^ (db * (db + 1) / 2) *
          ((-1 : ℤ) ^ (da * dx + da * db + dx * db) *
            ((-1 : ℤ) ^ (da * (da + 1) / 2) *
              ∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
                seamShiftZ g j.1 x y * twoPtFusionDef e j.1 e' b y a)) := hcalc
    _ = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ (db * (db + 1) / 2) *
          ((-1 : ℤ) ^ (da * dx + da * db + dx * db) * (-1 : ℤ) ^ (da * (da + 1) / 2))) *
          ∑ j : Fin (g + 1), ∑ y : StrictPart j.1,
            seamShiftZ g j.1 x y * twoPtFusionDef e j.1 e' b y a := by ring
    _ = _ := by rw [seam_sign_parity da dx db m h2m]

/-! ### Uniqueness `twoPtFusion = twoPtFusionDef` and `r`-species Kronecker lifting -/

/-- Binomial re-association identity: `C(m+a, m) C(m+a+r, r) = C(m+r, m) C(m+r+a, m+r)`. -/
private lemma choose_mul_choose_eq (m a r : ℕ) :
    Nat.choose (m + a) m * Nat.choose (m + a + r) r =
    Nat.choose (m + r) m * Nat.choose (m + r + a) (m + r) := by
  have h1 : Nat.choose (m + a + r) r = Nat.choose (m + a + r) (m + a) := by
    rw [← Nat.choose_symm (by omega : m + a ≤ m + a + r), Nat.add_sub_cancel_left]
  have h2 : m + r + a = m + a + r := by omega
  rw [h1, h2, mul_comm (Nat.choose (m + a) m), mul_comm (Nat.choose (m + r) m),
    Nat.choose_mul (by omega : m ≤ m + a), Nat.choose_mul (by omega : m ≤ m + r)]
  have h3 : m + a + r - m = a + r := by omega
  have h4 : m + a - m = a := by omega
  have h5 : m + r - m = r := by omega
  rw [h3, h4, h5]
  congr 1
  rw [← Nat.choose_symm (by omega : a ≤ a + r), Nat.add_sub_cancel_left]

/-- Pair of strict partitions on `Fin 2` matching `![e₀, e]`. -/
private def pairPart {e₀ e : ℕ} (E : StrictPart e₀) (A : StrictPart e) :
    ∀ s : Fin 2, StrictPart (![e₀, e] s) :=
  fun s => match s with | 0 => E | 1 => A

/-- Sum of `f` over `S.sort (· ≤ ·)` equals `∑ x ∈ S, f x`. -/
private lemma list_sum_map_sort {α : Type} [LinearOrder α] (S : Finset α) (f : α → ℕ) :
    ((S.sort (· ≤ ·)).map f).sum = ∑ x ∈ S, f x := by
  have h1 : (S.sort (· ≤ ·)).toFinset = S := Finset.sort_toFinset S (· ≤ ·)
  have h2 := List.sum_toFinset f (Finset.sort_nodup (r := (· ≤ ·)) S)
  rw [h1] at h2; exact h2.symm

/-- Sorting `K : Finset (Fin M)` and mapping `Fin.val` gives `(K.image Fin.val).sort (· ≤ ·)`. -/
private lemma sort_map_val_eq {M : ℕ} (K : Finset (Fin M)) :
    (K.sort (· ≤ ·)).map Fin.val = (K.image Fin.val).sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (List.Pairwise.map Fin.val (fun _ _ h => h) (Finset.pairwise_sort K (· ≤ ·)))
    (Finset.pairwise_sort (K.image Fin.val) (· ≤ ·)) ?_
  refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup (r := (· ≤ ·)) K).map Fin.val_injective)
    (Finset.sort_nodup (r := (· ≤ ·)) (K.image Fin.val))).mpr fun z => by
    simp [List.mem_map]

/-- Coercion of a constant polynomial to `PowerSeries`. -/
private lemma coeToPowerSeries_C (a : ℚ) :
    Polynomial.coeToPowerSeries.ringHom (Polynomial.C a) = PowerSeries.C a := by
  ext n; cases n <;> simp

/-- If `M` vanishes on all pairs of elements of a nonempty list `l`, then `pfaffianList M l = 0`. -/
private lemma pfaffianList_zero_of_all_zero {α R : Type} [CommRing R] (M : α → α → R)
    (l : List α) (hne : l ≠ []) (hz : ∀ x ∈ l, ∀ y ∈ l, M x y = 0) :
    pfaffianList M l = 0 := by
  match l with
  | [] => exact absurd rfl hne
  | [_] => simp [pfaffianList]
  | a :: b :: rest =>
    simp only [pfaffianList]
    apply Finset.sum_eq_zero; intro j _
    have h0 : M a ((b :: rest).get j) = 0 :=
      hz a (by simp) ((b :: rest).get j) (by simp)
    rw [h0]; ring

/-- Cauchy-Binet identity for a product `L * Bᵀ` over any `CommRing R`. -/
private lemma det_mul_transpose_eq_sum_sub {R : Type} [CommRing R] {d M : ℕ}
    (L B : Fin d → Fin M → R) :
    Matrix.det (Matrix.of fun r c : Fin d => ∑ m : Fin M, L r m * B c m) =
      ∑ K : { K : Finset (Fin M) // K.card = d },
        Matrix.det (Matrix.of fun r c : Fin d =>
          L r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) *
        Matrix.det (Matrix.of fun r c : Fin d =>
          B r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) := by
  have hdet_lhs :
      Matrix.det (Matrix.of fun r c : Fin d => ∑ m : Fin M, L r m * B c m) =
      ∑ f : Fin d → Fin M,
        Matrix.det (Matrix.of fun r c : Fin d => L r (f c)) * (∏ c : Fin d, B c (f c)) := by
    rw [Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin d),
        (∏ c : Fin d, ∑ m : Fin M, L (σ c) m * B c m) =
        ∑ f : Fin d → Fin M, (∏ c : Fin d, L (σ c) (f c)) * (∏ c : Fin d, B c (f c)) := by
      intro σ; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => by rw [← Finset.prod_mul_distrib]
    simp_rw [Matrix.of_apply, hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => by simp only [Matrix.of_apply]; ring
  rw [hdet_lhs]
  let injSet : Finset (Fin d → Fin M) := Finset.univ.filter Function.Injective
  have hvan : ∀ f : Fin d → Fin M, f ∉ injSet →
      Matrix.det (Matrix.of fun r c : Fin d => L r (f c)) * (∏ c : Fin d, B c (f c)) = 0 := by
    intro f hf
    simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    unfold Function.Injective at hf; push Not at hf
    obtain ⟨c1, c2, hfc, hne⟩ := hf
    rw [Matrix.det_zero_of_column_eq hne (fun r => by simp [hfc]), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ injSet) (fun f _ hf => hvan f hf)]
  let Ktype := { K : Finset (Fin M) // K.card = d }
  let mkF : Ktype × Equiv.Perm (Fin d) → (Fin d → Fin M) := fun ⟨⟨K, hK⟩, τ⟩ c =>
    (K.sort (· ≤ ·))[(τ c).1]'(by rw [Finset.length_sort, hK]; exact (τ c).2)
  have hmk_inj : Function.Injective mkF := by
    rintro ⟨⟨K1, hK1⟩, τ1⟩ ⟨⟨K2, hK2⟩, τ2⟩ heq
    have himg : ∀ (K : Finset (Fin M)) (hK : K.card = d) (τ : Equiv.Perm (Fin d)),
        Finset.univ.image (mkF (⟨K, hK⟩, τ)) = K := by
      intro K hK τ; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, mkF]
      constructor
      · rintro ⟨c, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro hx
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
        have hi' : i < d := by rw [Finset.length_sort, hK] at hi; exact hi
        exact ⟨τ.symm ⟨i, hi'⟩, by simp [hget]⟩
    have hKeq : K1 = K2 := by rw [← himg K1 hK1 τ1, ← himg K2 hK2 τ2, heq]
    subst hKeq
    have hτeq : τ1 = τ2 := by
      ext c
      have hc := congrFun heq c
      simp only [mkF] at hc
      exact (List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) K1)).mp hc
    subst hτeq; rfl
  have hinj_eq : injSet = Finset.univ.image mkF := by
    ext f; simp only [injSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hf
      let K : Finset (Fin M) := Finset.univ.image f
      have hK : K.card = d := by rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
      have hmem : ∀ c : Fin d, f c ∈ K.sort (· ≤ ·) := fun c =>
        (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)
      let gτ : Fin d → Fin d := fun c =>
        ⟨(K.sort (· ≤ ·)).idxOf (f c), by
          have := List.idxOf_lt_length_of_mem (hmem c); rw [Finset.length_sort, hK] at this; exact this⟩
      have hg_get : ∀ c, (K.sort (· ≤ ·))[(gτ c).1]'(by rw [Finset.length_sort, hK]; exact (gτ c).2) = f c :=
        fun c => List.getElem_idxOf _
      have hg_inj : Function.Injective gτ := fun c1 c2 h =>
        hf ((hg_get c1).symm.trans (by rw [h]; exact hg_get c2))
      refine ⟨(⟨K, hK⟩, Equiv.ofBijective gτ (Finite.injective_iff_bijective.mp hg_inj)), ?_⟩
      funext c; exact hg_get c
    · rintro ⟨⟨⟨K, hK⟩, τ⟩, rfl⟩ c1 c2 h
      exact τ.injective (Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) K)).mp h))
  rw [hinj_eq, Finset.sum_image (fun _ _ _ _ h => hmk_inj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨K, hK⟩ _ => ?_
  set detL : R := Matrix.det (Matrix.of fun r c : Fin d =>
    L r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK]; exact c.2)))
  have hperm : ∀ τ : Equiv.Perm (Fin d),
      Matrix.det (Matrix.of fun r c : Fin d => L r (mkF (⟨K, hK⟩, τ) c)) =
      (Equiv.Perm.sign τ : R) * detL := by
    intro τ
    have hm : (Matrix.of fun r c : Fin d => L r (mkF (⟨K, hK⟩, τ) c)) =
        (Matrix.of fun r c : Fin d =>
          L r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK]; exact c.2))).submatrix id τ := by
      ext r c; rfl
    rw [hm, Matrix.det_permute']
  simp_rw [hperm]
  rw [← Matrix.det_transpose (Matrix.of fun r c : Fin d =>
    B r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK]; exact c.2))),
    Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, mkF]
  ring

/-- `2`-site `(0, 1)` Cauchy Pfaffian equals `± det(C(E[r]+A[c], E[r]))` over `ℚ`. -/
private lemma cauchy_twoPt_pfaffian_eq_det (e₀ e : ℕ) (E : StrictPart e₀) (A : StrictPart e) :
    pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
      (cauchyVerts (m := ![e₀, e]) (pairPart E A)) =
    if hcard : E.1.card = A.1.card then
      (-1 : ℚ) ^ (A.1.card * (A.1.card - 1) / 2) *
        (∏ c : Fin A.1.card, (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1)) *
        Matrix.det (Matrix.of fun r c : Fin A.1.card =>
          let mr := (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
          let ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
          (Nat.choose (mr + ac) mr : ℚ))
    else 0 := by
  let u : Fin E.1.card → Fin 2 × ℕ := fun r =>
    ((0 : Fin 2), (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2))
  let v : Fin A.1.card → Fin 2 × ℕ := fun c =>
    ((1 : Fin 2), (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2))
  have hcv : cauchyVerts (m := ![e₀, e]) (pairPart E A) = List.ofFn u ++ List.ofFn v := by
    unfold cauchyVerts
    have hfr : List.finRange 2 = [0, 1] := by decide
    rw [hfr]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    · apply List.ext_getElem <;> simp [u, pairPart]
    · apply List.ext_getElem <;> simp [v, pairPart]
  rw [hcv, pfaffianList_block_expand _ E.1.card A.1.card u v (fun _ _ => by simp [cauchyPairEntry, v])]
  rw [Finset.sum_eq_single (∅ : Finset (Fin E.1.card))]
  · have hS0 : subsetInv (∅ : Finset (Fin E.1.card)) = 0 := by simp [subsetInv]
    have hsub0 : sublistVec u (∅ : Finset (Fin E.1.card)) = [] := by simp [sublistVec]
    have hc0 : (∅ : Finset (Fin E.1.card))ᶜ.card = E.1.card := by simp
    rw [hS0, hsub0, pow_zero, one_mul]
    simp only [pfaffianList, one_mul]
    by_cases hcard : E.1.card = A.1.card
    · have hcard' : (∅ : Finset (Fin E.1.card))ᶜ.card = A.1.card := hc0.trans hcard
      rw [dif_pos hcard', dif_pos hcard]
      have hentry : ∀ r c : Fin A.1.card,
          cauchyPairEntry (![(0 : ℚ), 1])
            ((sublistVec u (∅ : Finset (Fin E.1.card))ᶜ)[r.1]'(by rw [sublistVec_length, hcard']; exact r.2)) (v c) =
          (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1) *
            (Nat.choose (((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)) +
              ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)))
              ((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)) : ℚ) := by
        intro r c
        have hu : (sublistVec u (∅ : Finset (Fin E.1.card))ᶜ)[r.1]'(by rw [sublistVec_length, hcard']; exact r.2) =
            u ⟨r.1, by omega⟩ := by simp [sublistVec]
        rw [hu]
        simp only [cauchyPairEntry, cauchyKernel, u, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_ne_one, ↓reduceIte, zero_sub, inv_neg, inv_one]
        set mr := (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
        set ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
        have hpow : (-1 : ℚ) ^ mr * (-1 : ℚ) ^ (mr + ac + 1) = (-1 : ℚ) ^ (ac + 1) := by
          rw [← pow_add, show mr + (mr + ac + 1) = 2 * mr + (ac + 1) by omega, pow_add, pow_mul]
          norm_num
        calc (-1 : ℚ) ^ mr * (Nat.choose (mr + ac) mr : ℚ) * (-1 : ℚ) ^ (mr + ac + 1)
            = ((-1 : ℚ) ^ mr * (-1 : ℚ) ^ (mr + ac + 1)) * (Nat.choose (mr + ac) mr : ℚ) := by ring
          _ = _ := by rw [hpow]
      have hdet_col :
          Matrix.det (Matrix.of fun r c : Fin A.1.card =>
            cauchyPairEntry (![(0 : ℚ), 1])
              ((sublistVec u (∅ : Finset (Fin E.1.card))ᶜ)[r.1]'(by rw [sublistVec_length, hcard']; exact r.2)) (v c)) =
          (∏ c : Fin A.1.card, (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1)) *
            Matrix.det (Matrix.of fun r c : Fin A.1.card =>
              (Nat.choose (((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)) +
                ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)))
                ((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)) : ℚ)) := by
        simp_rw [hentry]
        rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp only [Matrix.of_apply, Finset.prod_mul_distrib]; ring
      rw [hdet_col]; ring
    · rw [dif_neg (by omega), dif_neg hcard]
  · intro S _ hSne
    have hne : sublistVec u S ≠ [] := by
      intro hnil
      have : S.card = 0 := by rw [← sublistVec_length u S, hnil]; rfl
      exact hSne (Finset.card_eq_zero.mp this)
    have hpf0 : pfaffianList (cauchyPairEntry (![(0 : ℚ), 1])) (sublistVec u S) = 0 := by
      refine pfaffianList_zero_of_all_zero _ _ hne fun x hx y hy => ?_
      simp only [sublistVec, List.mem_map] at hx hy
      rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
      simp [cauchyPairEntry, u]
    rw [hpf0]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Pascal lower-triangular matrix `C(E[r], K[c])` on `StrictPart e` has determinant `δ_{E, K}`. -/
private lemma pascal_strictPart_det_eq_delta (e : ℕ) (E K : StrictPart e) (hcard : E.1.card = K.1.card) :
    Matrix.det (Matrix.of fun r c : Fin E.1.card =>
      (Nat.choose ((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2))
                  ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, ← hcard]; exact c.2)) : ℚ)) =
    if E = K then 1 else 0 := by
  let eVec : Fin E.1.card → ℕ := fun r => (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort]; exact r.2)
  let kVec : Fin E.1.card → ℕ := fun c => (K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, ← hcard]; exact c.2)
  have he_sum : ∑ r : Fin E.1.card, (2 * eVec r + 1) = e := by
    have himg : E.1 = Finset.univ.image eVec := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, eVec]
      constructor
      · intro hz; obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
        exact ⟨⟨i, by rw [Finset.length_sort] at hi; exact hi⟩, hg⟩
      · rintro ⟨r, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hinj : Function.Injective eVec := fun _ _ h =>
      Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) E.1)).mp h)
    calc ∑ r : Fin E.1.card, (2 * eVec r + 1) = ∑ z ∈ Finset.univ.image eVec, (2 * z + 1) :=
          (Finset.sum_image (f := fun z => 2 * z + 1) (fun _ _ _ _ h => hinj h)).symm
      _ = ∑ z ∈ E.1, (2 * z + 1) := by rw [← himg]
      _ = e := E.2
  have hk_sum : ∑ c : Fin E.1.card, (2 * kVec c + 1) = e := by
    have himg : K.1 = Finset.univ.image kVec := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, kVec]
      constructor
      · intro hz; obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
        exact ⟨⟨i, by rw [Finset.length_sort, ← hcard] at hi; exact hi⟩, hg⟩
      · rintro ⟨c, rfl⟩; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hinj : Function.Injective kVec := fun _ _ h =>
      Fin.ext ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) K.1)).mp h)
    calc ∑ c : Fin E.1.card, (2 * kVec c + 1) = ∑ z ∈ Finset.univ.image kVec, (2 * z + 1) :=
          (Finset.sum_image (f := fun z => 2 * z + 1) (fun _ _ _ _ h => hinj h)).symm
      _ = ∑ z ∈ K.1, (2 * z + 1) := by rw [← himg]
      _ = e := K.2
  rw [Matrix.det_apply']
  have hterm_nz : ∀ σ : Equiv.Perm (Fin E.1.card),
      (∏ c : Fin E.1.card, (Nat.choose (eVec (σ c)) (kVec c) : ℚ)) ≠ 0 →
      E = K ∧ σ = 1 := by
    intro σ hnz
    have hle : ∀ c : Fin E.1.card, kVec c ≤ eVec (σ c) := by
      intro c
      have hc := Finset.prod_ne_zero_iff.mp hnz c (Finset.mem_univ c)
      by_contra hlt; push Not at hlt
      exact hc (by rw [Nat.choose_eq_zero_of_lt hlt]; simp)
    have hsum_eq : ∑ c : Fin E.1.card, (2 * kVec c + 1) = ∑ c : Fin E.1.card, (2 * eVec (σ c) + 1) :=
      calc ∑ c : Fin E.1.card, (2 * kVec c + 1) = e := hk_sum
        _ = ∑ r : Fin E.1.card, (2 * eVec r + 1) := he_sum.symm
        _ = ∑ c : Fin E.1.card, (2 * eVec (σ c) + 1) := (Fintype.sum_equiv σ _ _ fun _ => rfl).symm
    have hall_eq : ∀ c : Fin E.1.card, kVec c = eVec (σ c) := by
      have h2 := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun c : Fin E.1.card => 2 * kVec c + 1)
        (g := fun c : Fin E.1.card => 2 * eVec (σ c) + 1)
        (fun c _ => by have := hle c; omega)
      have heq := h2.mp hsum_eq
      intro c; have := heq c (Finset.mem_univ c); omega
    have hEK : E = K := by
      apply Subtype.ext; ext z
      constructor
      · intro hz
        obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
        have hi' : i < E.1.card := by rw [Finset.length_sort] at hi; exact hi
        let c := σ.symm ⟨i, hi'⟩
        have : z = kVec c := by
          rw [hall_eq c]; simp [c, eVec, hg]
        rw [this]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro hz
        obtain ⟨i, hi, hg⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hz)
        have hi' : i < E.1.card := by rw [Finset.length_sort, ← hcard] at hi; exact hi
        have : z = eVec (σ ⟨i, hi'⟩) := by rw [← hall_eq ⟨i, hi'⟩]; exact hg.symm
        rw [this]; exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    refine ⟨hEK, ?_⟩
    ext c
    have hc := hall_eq c
    have hEq_k : kVec c = eVec c := by cases hEK; rfl
    rw [hEq_k] at hc
    exact ((List.Nodup.getElem_inj_iff (Finset.sort_nodup (r := (· ≤ ·)) E.1)).mp hc).symm
  by_cases hEK : E = K
  · rw [if_pos hEK]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin E.1.card))]
    · simp only [Matrix.of_apply, Equiv.Perm.coe_one, id_eq, map_one, Units.val_one, Int.cast_one, one_mul]
      cases hEK
      apply Finset.prod_eq_one; intro c _; simp
    · intro σ _ hσ1
      have h0 : (∏ c : Fin E.1.card, (Nat.choose (eVec (σ c)) (kVec c) : ℚ)) = 0 := by
        by_contra hnz; exact hσ1 (hterm_nz σ hnz).2
      simp only [Matrix.of_apply]; change (Equiv.Perm.sign σ : ℤ) • (∏ c, (Nat.choose (eVec (σ c)) (kVec c) : ℚ)) = 0
      rw [h0, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hEK]
    apply Finset.sum_eq_zero; intro σ _
    have h0 : (∏ c : Fin E.1.card, (Nat.choose (eVec (σ c)) (kVec c) : ℚ)) = 0 := by
      by_contra hnz; exact hEK (hterm_nz σ hnz).1
    simp only [Matrix.of_apply]; change (Equiv.Perm.sign σ : ℤ) • (∏ c, (Nat.choose (eVec (σ c)) (kVec c) : ℚ)) = 0
    rw [h0, smul_zero]

/-- Injectivity of the `(0, 1)` two-point Cauchy Gram operator on `StrictPart e` over `ℚ`. -/
private lemma cauchy_twoPt_gram_inj (e : ℕ) (d : StrictPart e → ℚ)
    (h : ∀ A : StrictPart e,
      ∑ E : StrictPart e,
        pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![e, e]) (pairPart E A)) * d E = 0) :
    ∀ E : StrictPart e, d E = 0 := by
  intro E₀
  set k := E₀.1.card
  let S_k : Finset (StrictPart e) := Finset.univ.filter (fun E : StrictPart e => E.1.card = k)
  let M : ℕ := e + 1
  let L_of : ∀ E : StrictPart e, E.1.card = k → Fin k → Fin M → ℚ := fun E hE r m =>
    (Nat.choose ((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hE]; exact r.2)) m.1 : ℚ)
  have hgram_eq : ∀ (E A : StrictPart e) (hE : E.1.card = k) (hA : A.1.card = k),
      Matrix.det (Matrix.of fun r c : Fin k =>
        (Nat.choose (((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hE]; exact r.2)) +
          ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hA]; exact c.2)))
          ((E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hE]; exact r.2)) : ℚ)) =
      ∑ K : { K : Finset (Fin M) // K.card = k },
        Matrix.det (Matrix.of fun r c : Fin k =>
          L_of E hE r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) *
        Matrix.det (Matrix.of fun r c : Fin k =>
          L_of A hA r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) := by
    intro E A hE hA
    rw [← det_mul_transpose_eq_sum_sub (L_of E hE) (L_of A hA)]
    congr 1; ext r c; simp only [Matrix.of_apply, L_of]
    set mr := (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hE]; exact r.2)
    set ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hA]; exact c.2)
    have hac_lt : ac < e := by
      have hmem : ac ∈ A.1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      exact Finset.mem_range.mp (strictPart_subset_range A hmem)
    have hv := vandermonde_int mr ac
    have hvq : (∑ f ∈ Finset.range (ac + 1), (Nat.choose ac f : ℚ) * (Nat.choose mr f : ℚ)) =
        (Nat.choose (mr + ac) mr : ℚ) := by exact_mod_cast hv
    rw [← hvq]
    symm
    have hsplit : (∑ m : Fin M, (Nat.choose mr m.1 : ℚ) * (Nat.choose ac m.1 : ℚ)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin M => m.1 < ac + 1),
          (Nat.choose mr m.1 : ℚ) * (Nat.choose ac m.1 : ℚ) := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega : ac < m.1)]; simp
    rw [hsplit]
    refine Finset.sum_bij (fun (m : Fin M) _ => m.1)
      (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun f hf => ⟨⟨f, by have := Finset.mem_range.mp hf; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hf⟩, rfl⟩)
      (fun m _ => by ring)
  have hA_zero : ∀ (A : StrictPart e) (hA : A.1.card = k),
      ∑ E ∈ S_k.attach,
        Matrix.det (Matrix.of fun r c : Fin k =>
          (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) +
            ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hA]; exact c.2)))
            ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) : ℚ)) *
          d E.1 = 0 := by
    intro A hA
    have h1 := h A
    simp_rw [cauchy_twoPt_pfaffian_eq_det] at h1
    have h2 : (∑ E : StrictPart e,
        (if hcard : E.1.card = A.1.card then
          (-1 : ℚ) ^ (A.1.card * (A.1.card - 1) / 2) *
            (∏ c : Fin A.1.card, (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1)) *
            Matrix.det (Matrix.of fun r c : Fin A.1.card =>
              let mr := (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
              let ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
              (Nat.choose (mr + ac) mr : ℚ))
        else 0) * d E) =
        ∑ E ∈ S_k,
          (if hcard : E.1.card = A.1.card then
            (-1 : ℚ) ^ (A.1.card * (A.1.card - 1) / 2) *
              (∏ c : Fin A.1.card, (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1)) *
              Matrix.det (Matrix.of fun r c : Fin A.1.card =>
                let mr := (E.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hcard]; exact r.2)
                let ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
                (Nat.choose (mr + ac) mr : ℚ))
          else 0) * d E := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun E _ hE => ?_
      simp only [S_k, Finset.mem_filter, Finset.mem_univ, true_and] at hE
      rw [dif_neg (by omega), zero_mul]
    rw [h2, ← Finset.sum_attach S_k] at h1
    set sgnA : ℚ := (-1 : ℚ) ^ (A.1.card * (A.1.card - 1) / 2) *
      (∏ c : Fin A.1.card, (-1 : ℚ) ^ ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1))
    have hsgn_ne : sgnA ≠ 0 := by
      apply mul_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by norm_num)
    have hpull : sgnA * (∑ E ∈ S_k.attach,
        Matrix.det (Matrix.of fun r c : Fin k =>
          (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) +
            ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hA]; exact c.2)))
            ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) : ℚ)) *
          d E.1) = 0 := by
      rw [Finset.mul_sum, ← h1]
      refine Finset.sum_congr rfl fun E _ => ?_
      have hEk : E.1.1.card = k := (Finset.mem_filter.mp E.2).2
      rw [dif_pos (by omega : E.1.1.card = A.1.card)]
      have hdet_eq :
          Matrix.det (Matrix.of fun r c : Fin k =>
            (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hEk]; exact r.2)) +
              ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hA]; exact c.2)))
              ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hEk]; exact r.2)) : ℚ)) =
          Matrix.det (Matrix.of fun r c : Fin A.1.card =>
            (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hEk.trans hA.symm]; exact r.2)) +
              ((A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)))
              ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hEk.trans hA.symm]; exact r.2)) : ℚ)) := by
        have hcast : ∀ (n1 n2 : ℕ) (he : n1 = n2) (A1 : Matrix (Fin n1) (Fin n1) ℚ) (A2 : Matrix (Fin n2) (Fin n2) ℚ),
            (∀ r c : Fin n1, A1 r c = A2 (r.cast he) (c.cast he)) → A1.det = A2.det := by
          rintro n1 _ rfl A1 A2 heq; congr 1; ext r c; exact heq r c
        exact hcast k A.1.card hA.symm _ _ fun _ _ => rfl
      rw [hdet_eq]; dsimp only [sgnA]; ring
    exact (mul_eq_zero.mp hpull).resolve_left hsgn_ne
  have hsum_sq :
      (∑ K : { K : Finset (Fin M) // K.card = k },
        (∑ E ∈ S_k.attach, d E.1 *
          Matrix.det (Matrix.of fun r c : Fin k =>
            L_of E.1 (Finset.mem_filter.mp E.2).2 r
              ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2)))) ^ 2) = 0 := by
    have h0 : (∑ A ∈ S_k.attach, d A.1 *
        ∑ E ∈ S_k.attach,
          Matrix.det (Matrix.of fun r c : Fin k =>
            (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) +
              ((A.1.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp A.2).2]; exact c.2)))
              ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) : ℚ)) *
            d E.1) = 0 :=
      Finset.sum_eq_zero fun A _ => by rw [hA_zero A.1 (Finset.mem_filter.mp A.2).2, mul_zero]
    rw [← h0]
    have hexp : ∀ A ∈ S_k.attach,
        d A.1 * (∑ E ∈ S_k.attach,
          Matrix.det (Matrix.of fun r c : Fin k =>
            (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) +
              ((A.1.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp A.2).2]; exact c.2)))
              ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) : ℚ)) *
            d E.1) =
        ∑ K : { K : Finset (Fin M) // K.card = k },
          (d A.1 * Matrix.det (Matrix.of fun r c : Fin k =>
            L_of A.1 (Finset.mem_filter.mp A.2).2 r
              ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2)))) *
          (∑ E ∈ S_k.attach, d E.1 * Matrix.det (Matrix.of fun r c : Fin k =>
            L_of E.1 (Finset.mem_filter.mp E.2).2 r
              ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2)))) := by
      intro A _
      have hinner : ∀ E ∈ S_k.attach,
          Matrix.det (Matrix.of fun r c : Fin k =>
            (Nat.choose (((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) +
              ((A.1.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp A.2).2]; exact c.2)))
              ((E.1.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, (Finset.mem_filter.mp E.2).2]; exact r.2)) : ℚ)) *
            d E.1 =
          ∑ K : { K : Finset (Fin M) // K.card = k },
            Matrix.det (Matrix.of fun r c : Fin k =>
              L_of E.1 (Finset.mem_filter.mp E.2).2 r
                ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) *
            Matrix.det (Matrix.of fun r c : Fin k =>
              L_of A.1 (Finset.mem_filter.mp A.2).2 r
                ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) * d E.1 := by
        intro E _; rw [hgram_eq E.1 A.1 (Finset.mem_filter.mp E.2).2 (Finset.mem_filter.mp A.2).2, Finset.sum_mul]
      rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      refine Finset.sum_congr rfl fun E _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.sum_mul, sq]
  let K₀ : Finset (Fin M) := E₀.1.attach.image fun x =>
    ⟨x.1, by have := Finset.mem_range.mp (strictPart_subset_range E₀ x.2); omega⟩
  have hK₀_card : K₀.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach]
  have hsq0 : (∑ E ∈ S_k.attach, d E.1 *
      Matrix.det (Matrix.of fun r c : Fin k =>
        L_of E.1 (Finset.mem_filter.mp E.2).2 r
          ((K₀.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK₀_card]; exact c.2)))) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum_sq ⟨K₀, hK₀_card⟩ (Finset.mem_univ _)
  have hlin0 : (∑ E ∈ S_k.attach, d E.1 *
      Matrix.det (Matrix.of fun r c : Fin k =>
        L_of E.1 (Finset.mem_filter.mp E.2).2 r
          ((K₀.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK₀_card]; exact c.2)))) = 0 :=
    sq_eq_zero_iff.mp hsq0
  have hK₀_sort : ∀ c : Fin k,
      ((K₀.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK₀_card]; exact c.2)).1 =
      (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) := by
    have himg : K₀.image Fin.val = E₀.1 := by ext y; simp [K₀]
    have hmap : (K₀.sort (· ≤ ·)).map Fin.val = E₀.1.sort (· ≤ ·) := by
      rw [sort_map_val_eq, himg]
    intro c
    have hc1 : c.1 < ((K₀.sort (· ≤ ·)).map Fin.val).length := by simp [hK₀_card]
    have hc2 : c.1 < (E₀.1.sort (· ≤ ·)).length := by simp [k]
    have := congrArg (fun l : List ℕ => l[c.1]?) hmap
    rw [List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2, List.getElem_map] at this
    exact Option.some.inj this
  have hdelta : ∀ E ∈ S_k.attach,
      Matrix.det (Matrix.of fun r c : Fin k =>
        L_of E.1 (Finset.mem_filter.mp E.2).2 r
          ((K₀.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hK₀_card]; exact c.2))) =
      if E.1 = E₀ then 1 else 0 := by
    intro E _
    have hEk : E.1.1.card = k := (Finset.mem_filter.mp E.2).2
    have hpas := pascal_strictPart_det_eq_delta e E.1 E₀ hEk
    rw [← hpas]
    have hcast : ∀ (n1 n2 : ℕ) (h : n1 = n2) (A1 : Matrix (Fin n1) (Fin n1) ℚ) (A2 : Matrix (Fin n2) (Fin n2) ℚ),
        (∀ r c : Fin n1, A1 r c = A2 (r.cast h) (c.cast h)) → A1.det = A2.det := by
      rintro n1 _ rfl A1 A2 heq; congr 1; ext r c; exact heq r c
    symm; refine hcast E.1.1.card k hEk _ _ fun r c => ?_
    simp only [Matrix.of_apply, L_of, hK₀_sort]; rfl
  rw [Finset.sum_congr rfl (fun E hE => by rw [hdelta E hE])] at hlin0
  have hE₀_mem : E₀ ∈ S_k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single ⟨E₀, hE₀_mem⟩] at hlin0
  · simpa using hlin0
  · intro E _ hne; rw [if_neg (fun h => hne (Subtype.ext h)), mul_zero]
  · intro h; exact absurd (Finset.mem_attach _ _) h

/-- Geometric power series `(1 - X)⁻¹ = ∑_{k ≥ 0} X^k` in `PowerSeries ℚ`. -/
private def invOneSub : PowerSeries ℚ := PowerSeries.mk (fun _ => (1 : ℚ))

private lemma one_sub_X_mul_invOneSub :
    ((1 : PowerSeries ℚ) - PowerSeries.X) * invOneSub = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((1 : PowerSeries ℚ) - PowerSeries.X) * PowerSeries.coeff j invOneSub)]
  cases n with
  | zero => simp [invOneSub]
  | succ k =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : (PowerSeries.coeff 0) ((1 : PowerSeries ℚ) - PowerSeries.X) = 1 := by simp
    have h1 : (PowerSeries.coeff 1) ((1 : PowerSeries ℚ) - PowerSeries.X) = -1 := by simp
    have hrest : ∀ j ∈ Finset.range k,
        (PowerSeries.coeff (j + 1 + 1)) ((1 : PowerSeries ℚ) - PowerSeries.X) *
          (PowerSeries.coeff (k + 1 - (j + 1 + 1))) invOneSub = 0 := by
      intro j _; simp [PowerSeries.coeff_X]
    rw [Finset.sum_eq_zero hrest, h0, h1]
    simp [invOneSub]

private lemma invOneSub_pow_coeff (n k : ℕ) :
    PowerSeries.coeff k (invOneSub ^ (n + 1)) = (Nat.choose (n + k) k : ℚ) := by
  induction n generalizing k with
  | zero => simp [invOneSub]
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (invOneSub ^ (n + 1)) * PowerSeries.coeff j invOneSub)]
    simp_rw [ih, invOneSub, PowerSeries.coeff_mk, mul_one]
    have hhs : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), Nat.choose (n + i) i) = Nat.choose (n + 1 + m) m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega,
          Nat.choose_succ_succ, show n + (m + 1) = n + 1 + m by omega]
    exact_mod_cast hhs k

/-- Scaling of intra-cluster Pfaffian at `(0, w)` over `ℚ` (`w ≠ 0`). -/
private lemma pfaffian_intra_scale (w : ℚ) (hw : w ≠ 0) :
    ∀ (L : List (Fin 2 × ℕ)),
      L.length % 2 = 0 →
      pfaffianList (cauchyPairEntry (![(0 : ℚ), w, 1]))
        (L.map fun p => (Fin.castSucc p.1, p.2)) =
      ((pfaffianList twoPtIntraZ L : ℤ) : ℚ) * (w⁻¹) ^ ((L.map fun p => 2 * p.2 + 1).sum / 2) := by
  intro L
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    intro heven
    match L with
    | [] => simp [pfaffianList]
    | [_] => simp at hn; omega
    | a :: b :: rest =>
      rw [List.map_cons, List.map_cons, pfaffianList, pfaffianList]
      push_cast
      rw [Finset.sum_mul]
      let f : Fin 2 × ℕ → Fin 3 × ℕ := fun p => (Fin.castSucc p.1, p.2)
      have hlen : (f b :: rest.map f).length = (b :: rest).length := by simp
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun j => ?_
      let j' : Fin (b :: rest).length := finCongr hlen j
      have hmap_cons : f b :: rest.map f = (b :: rest).map f := rfl
      have hget : (f b :: rest.map f).get j = f ((b :: rest).get j') := by
        simp only [List.get_eq_getElem, hmap_cons, List.getElem_map]; rfl
      have her : (f b :: rest.map f).eraseIdx j.1 = ((b :: rest).eraseIdx j'.1).map f :=
        List.eraseIdx_map f (b :: rest) j.1
      change (-1 : ℚ) ^ j.1 * cauchyPairEntry (![(0 : ℚ), w, 1]) (f a) ((f b :: rest.map f).get j) *
          pfaffianList (cauchyPairEntry (![(0 : ℚ), w, 1])) ((f b :: rest.map f).eraseIdx j.1) = _
      rw [hget, her]
      have hlen_er : ((b :: rest).eraseIdx j'.1).length = rest.length := by
        have hj'lt : j'.1 < (b :: rest).length := j'.2
        rw [List.length_eraseIdx, if_pos hj'lt]; simp
      have hrest_even : rest.length % 2 = 0 := by simp at hn; omega
      have heven_er : ((b :: rest).eraseIdx j'.1).length % 2 = 0 := by rw [hlen_er]; exact hrest_even
      rw [ih rest.length (by simp at hn; omega) _ hlen_er hrest_even]
      have hker : cauchyPairEntry (![(0 : ℚ), w, 1]) (f a) (f ((b :: rest).get j')) =
          ((twoPtIntraZ a ((b :: rest).get j') : ℤ) : ℚ) * (w⁻¹) ^ (a.2 + ((b :: rest).get j').2 + 1) := by
        rcases a with ⟨sa, ma⟩
        rcases hbj : (b :: rest).get j' with ⟨sb, mb⟩
        fin_cases sa <;> fin_cases sb
        · simp [f, cauchyPairEntry, twoPtIntraZ]
        · simp only [f, Fin.zero_eta, Fin.mk_one, cauchyPairEntry, cauchyKernel, twoPtIntraZ, twoPtKernelZ,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, zero_ne_one, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, hw.symm, zero_sub]
          rw [inv_neg, neg_pow (w⁻¹) (ma + mb + 1)]
          push_cast
          have hp : (-1 : ℚ) ^ ma * (-1 : ℚ) ^ (ma + mb + 1) = (-1 : ℚ) ^ (mb + 1) := by
            rw [← pow_add, show ma + (ma + mb + 1) = 2 * ma + (mb + 1) by omega, pow_add, pow_mul]; norm_num
          calc (-1 : ℚ) ^ ma * (Nat.choose (ma + mb) ma : ℚ) * ((-1 : ℚ) ^ (ma + mb + 1) * (w⁻¹) ^ (ma + mb + 1))
              = ((-1 : ℚ) ^ ma * (-1 : ℚ) ^ (ma + mb + 1)) * (Nat.choose (ma + mb) ma : ℚ) * (w⁻¹) ^ (ma + mb + 1) := by ring
            _ = _ := by rw [hp]
        · simp only [f, Fin.zero_eta, Fin.mk_one, cauchyPairEntry, cauchyKernel, twoPtIntraZ, twoPtKernelZ,
            Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, one_ne_zero, ↓reduceIte,
            Matrix.cons_val_zero, Matrix.cons_val_one, hw, sub_zero]
          push_cast
          rw [add_comm mb ma, Nat.choose_symm_add, pow_succ]; ring
        · simp [f, cauchyPairEntry, twoPtIntraZ]
      rw [hker]
      have hsum_er : (((b :: rest).eraseIdx j'.1).map fun p => 2 * p.2 + 1).sum +
            (2 * ((b :: rest).get j').2 + 1) =
          ((b :: rest).map fun p => 2 * p.2 + 1).sum := by
        have hgen : ∀ (l : List (Fin 2 × ℕ)) (k : ℕ) (hk : k < l.length),
            ((l.eraseIdx k).map fun p => 2 * p.2 + 1).sum + (2 * (l[k]'hk).2 + 1) =
            (l.map fun p => 2 * p.2 + 1).sum := by
          intro l; induction l with
          | nil => intro k hk; simp at hk
          | cons x xs ihl =>
            intro k hk
            cases k with
            | zero => simp; omega
            | succ k =>
              have hk' : k < xs.length := by simp at hk; omega
              simp only [List.eraseIdx_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
              have := ihl k hk'; omega
        simpa [List.get_eq_getElem] using hgen (b :: rest) j'.1 j'.2
      have hsum_even : ∀ (K : List (Fin 2 × ℕ)), K.length % 2 = 0 →
          (K.map fun p => 2 * p.2 + 1).sum % 2 = 0 := by
        have hpar : ∀ (K : List (Fin 2 × ℕ)), (K.map fun p => 2 * p.2 + 1).sum % 2 = K.length % 2 := by
          intro K; induction K with
          | nil => simp
          | cons x xs ihK => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        intro K hK; rw [hpar]; exact hK
      have hev1 := hsum_even ((b :: rest).eraseIdx j'.1) heven_er
      have hexp : (a.2 + ((b :: rest).get j').2 + 1) +
            (((b :: rest).eraseIdx j'.1).map fun p => 2 * p.2 + 1).sum / 2 =
          ((a :: b :: rest).map fun p => 2 * p.2 + 1).sum / 2 := by
        simp only [List.map_cons, List.sum_cons] at hsum_er ⊢; omega
      have hpow_eq : (w⁻¹) ^ (a.2 + ((b :: rest).get j').2 + 1) *
            (w⁻¹) ^ ((((b :: rest).eraseIdx j'.1).map fun p => 2 * p.2 + 1).sum / 2) =
          (w⁻¹) ^ (((a :: b :: rest).map fun p => 2 * p.2 + 1).sum / 2) := by
        rw [← pow_add, hexp]
      calc (-1 : ℚ) ^ j.1 * (((twoPtIntraZ a ((b :: rest).get j') : ℤ) : ℚ) * (w⁻¹) ^ (a.2 + ((b :: rest).get j').2 + 1)) *
            (((pfaffianList twoPtIntraZ ((b :: rest).eraseIdx j'.1) : ℤ) : ℚ) *
              (w⁻¹) ^ ((((b :: rest).eraseIdx j'.1).map fun p => 2 * p.2 + 1).sum / 2))
          = (-1 : ℚ) ^ j'.1 * ((twoPtIntraZ a ((b :: rest).get j') : ℤ) : ℚ) *
              ((pfaffianList twoPtIntraZ ((b :: rest).eraseIdx j'.1) : ℤ) : ℚ) *
              ((w⁻¹) ^ (a.2 + ((b :: rest).get j').2 + 1) *
                (w⁻¹) ^ ((((b :: rest).eraseIdx j'.1).map fun p => 2 * p.2 + 1).sum / 2)) := by
              rw [show j.1 = j'.1 from rfl]; ring
        _ = _ := by rw [hpow_eq]

/-- Two polynomials over `ℚ` agreeing away from `{0, 1}` are equal. -/
private lemma poly_eq_of_eval_ne_zero_one (P Q : Polynomial ℚ)
    (h : ∀ w : ℚ, w ≠ 0 → w ≠ 1 → P.eval w = Q.eval w) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let N := (P - Q).natDegree + 1
  let f : Fin N → ℚ := fun i => ((i.1 + 2 : ℕ) : ℚ)
  have hf_inj : Function.Injective f := fun i j hij => by
    have : i.1 + 2 = j.1 + 2 := by dsimp [f] at hij; exact_mod_cast hij
    exact Fin.ext (by omega)
  have hsub_roots : (Finset.univ.image f).val ⊆ (P - Q).roots := by
    intro w hw
    rw [Finset.mem_val, Finset.mem_image] at hw
    rcases hw with ⟨i, _, rfl⟩
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact h (f i) (by positivity) (by
      have : (2 : ℚ) ≤ f i := by dsimp [f]; exact_mod_cast (show 2 ≤ i.1 + 2 by omega)
      linarith)
  have hcard_le : N ≤ (P - Q).roots.card := by
    have hcard_img : (Finset.univ.image f).card = N := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    calc N = (Finset.univ.image f).card := hcard_img.symm
      _ = (Finset.univ.image f).val.card := rfl
      _ ≤ (P - Q).roots.card := Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image f).nodup).mpr hsub_roots)
  have := Polynomial.card_roots' (P - Q)
  omega

/-- Concatenated sorted vertex list for `(H, B)` on sites `0, 1`. -/
private def twoPtList {h₀ g : ℕ} (H : StrictPart h₀) (B : StrictPart g) : List (Fin 2 × ℕ) :=
  ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)) ++
  ((B.1.sort (· ≤ ·)).map fun b => ((1 : Fin 2), b))

private lemma twoPtList_sum {h₀ g : ℕ} (H : StrictPart h₀) (B : StrictPart g) :
    ((twoPtList H B).map fun p => 2 * p.2 + 1).sum = h₀ + g := by
  have hH : ((H.1.sort (· ≤ ·)).map fun m => 2 * m + 1).sum = h₀ :=
    (list_sum_map_sort H.1 (fun m => 2 * m + 1)).trans H.2
  have hB : ((B.1.sort (· ≤ ·)).map fun b => 2 * b + 1).sum = g :=
    (list_sum_map_sort B.1 (fun b => 2 * b + 1)).trans B.2
  simp only [twoPtList, List.map_append, List.sum_append, List.map_map]
  exact congrArg₂ (· + ·) hH hB

private lemma twoPtList_split_sum {h₀ g : ℕ} (H : StrictPart h₀) (B : StrictPart g)
    (S : Finset (Fin (twoPtList H B).length)) :
    ((sublistVec (twoPtList H B).get S).map fun p => 2 * p.2 + 1).sum +
    ((sublistVec (twoPtList H B).get Sᶜ).map fun p => 2 * p.2 + 1).sum = h₀ + g := by
  rw [← twoPtList_sum H B]
  have h1 : ∀ (l : List (Fin (twoPtList H B).length)) (p : Fin (twoPtList H B).length → Bool),
      ((l.filter p).map fun i => 2 * ((twoPtList H B).get i).2 + 1).sum +
      ((l.filter (fun i => !p i)).map fun i => 2 * ((twoPtList H B).get i).2 + 1).sum =
      (l.map fun i => 2 * ((twoPtList H B).get i).2 + 1).sum := by
    intro l p; induction l with
    | nil => simp
    | cons x xs ih =>
      cases h : p x <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] <;> omega
  have h2 : (List.finRange (twoPtList H B).length).map (fun i => 2 * ((twoPtList H B).get i).2 + 1) =
      (twoPtList H B).map (fun p => 2 * p.2 + 1) := by
    apply List.ext_getElem <;> simp [List.get_eq_getElem]
  rw [← h2, ← h1 (List.finRange (twoPtList H B).length) (fun i => decide (i ∈ S))]
  simp only [sublistVec, List.map_map, Function.comp_def, Finset.mem_compl, decide_not]

/-- Explicit cleared 3-point polynomial at `(0, X, 1)` from block expansion of `(H, B)` vs `A`. -/
private noncomputable def threePtPolyDef {e g h₀ : ℕ} (H : StrictPart h₀) (B : StrictPart g)
    (A : StrictPart e) : Polynomial ℚ :=
  let M : ℕ := (h₀ + g + e) / 2
  let L2 := twoPtList H B
  let d : ℕ := A.1.card
  let aVal : Fin d → ℕ := fun c => (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
  let S_list : Finset (Fin L2.length) → ℕ := fun S => ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum
  ∑ S : Finset (Fin L2.length),
    if hcard : Sᶜ.card = d ∧ S.card % 2 = 0 then
      let cS : ℚ := (-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
        (-1 : ℚ) ^ (d * (d - 1) / 2)
      let uS : Fin d → Fin 2 × ℕ := fun r =>
        (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
      Polynomial.C cS * Polynomial.X ^ (M - S_list S / 2) *
        ∑ σ : Equiv.Perm (Fin d),
          let degσ : ℕ := ∑ c : Fin d, if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0
          Polynomial.C ((Equiv.Perm.sign σ : ℚ) *
            ∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS (σ c)).2 + aVal c) (uS (σ c)).2 : ℚ)) *
            (1 - Polynomial.X) ^ (M - degσ)
    else 0

private lemma threePt_deg_le {e g h₀ : ℕ} (H : StrictPart h₀) (B : StrictPart g) (A : StrictPart e)
    (S : Finset (Fin (twoPtList H B).length)) (hcard : Sᶜ.card = A.1.card ∧ S.card % 2 = 0)
    (σ : Equiv.Perm (Fin A.1.card)) :
    let uS : Fin A.1.card → Fin 2 × ℕ := fun r =>
      (sublistVec (twoPtList H B).get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
    let aVal : Fin A.1.card → ℕ := fun c => (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
    (∑ c : Fin A.1.card, if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0) ≤ (h₀ + g + e) / 2 := by
  intro uS aVal
  have ha_sum : ∑ c : Fin A.1.card, (2 * aVal c + 1) = e := by
    have hA : ((A.1.sort (· ≤ ·)).map fun a => 2 * a + 1).sum = e :=
      (list_sum_map_sort A.1 (fun a => 2 * a + 1)).trans A.2
    calc ∑ c : Fin A.1.card, (2 * aVal c + 1)
        = (List.ofFn fun c : Fin A.1.card => 2 * aVal c + 1).sum := (Fin.sum_ofFn _).symm
      _ = ((A.1.sort (· ≤ ·)).map fun a => 2 * a + 1).sum := by
          congr 1; apply List.ext_getElem <;> simp [aVal]
      _ = e := hA
  have h1 : (∑ c : Fin A.1.card, if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0) ≤
      ∑ c : Fin A.1.card, ((uS (σ c)).2 + aVal c + 1) :=
    Finset.sum_le_sum fun c _ => by split_ifs <;> omega
  have h2 : 2 * (∑ c : Fin A.1.card, ((uS (σ c)).2 + aVal c + 1)) =
      ((sublistVec (twoPtList H B).get Sᶜ).map fun p => 2 * p.2 + 1).sum + e := by
    have hu_sum : ∑ c : Fin A.1.card, (2 * (uS (σ c)).2 + 1) =
        ((sublistVec (twoPtList H B).get Sᶜ).map fun p => 2 * p.2 + 1).sum := by
      rw [Fintype.sum_equiv σ (fun c => 2 * (uS (σ c)).2 + 1) (fun r => 2 * (uS r).2 + 1) (fun _ => rfl)]
      rw [← Fin.sum_ofFn]; congr 1
      apply List.ext_getElem <;> simp [uS, sublistVec_length, hcard.1]
    calc 2 * (∑ c : Fin A.1.card, ((uS (σ c)).2 + aVal c + 1))
        = ∑ c : Fin A.1.card, ((2 * (uS (σ c)).2 + 1) + (2 * aVal c + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      _ = (∑ c : Fin A.1.card, (2 * (uS (σ c)).2 + 1)) + (∑ c : Fin A.1.card, (2 * aVal c + 1)) :=
          Finset.sum_add_distrib
      _ = _ := by rw [hu_sum, ha_sum]
  have hsp := twoPtList_split_sum H B S
  omega

/-- Cleared `(0, X, 1)` polynomial `P` from `cauchy_cluster_fusion` equals `threePtPolyDef H B A`. -/
private lemma threePt_poly_eq {e g h₀ : ℕ} (H : StrictPart h₀) (B : StrictPart g) (A : StrictPart e)
    (P : Polynomial ℚ)
    (hP_eval : ∀ w : ℚ, w ≠ 0 → w ≠ 1 →
      P.eval w = (1 - w) ^ ((h₀ + g + e) / 2) * w ^ ((h₀ + g + e) / 2) *
        pfaffianList (cauchyPairEntry (![(0 : ℚ), w, 1]))
          (cauchyVerts (m := ![h₀, g, e]) (fun s => match s with | 0 => H | 1 => B | 2 => A))) :
    P = threePtPolyDef H B A := by
  let M : ℕ := (h₀ + g + e) / 2
  let L2 := twoPtList H B
  let d : ℕ := A.1.card
  let aVal : Fin d → ℕ := fun c => (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
  let S_list : Finset (Fin L2.length) → ℕ := fun S => ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum
  refine poly_eq_of_eval_ne_zero_one P (threePtPolyDef H B A) fun w hw0 hw1 => ?_
  rw [hP_eval w hw0 hw1]
  let u : Fin L2.length → Fin 3 × ℕ := fun i => (Fin.castSucc (L2.get i).1, (L2.get i).2)
  let v : Fin d → Fin 3 × ℕ := fun c => ((2 : Fin 3), aVal c)
  have hcv : cauchyVerts (m := ![h₀, g, e]) (fun s => match s with | 0 => H | 1 => B | 2 => A) =
      List.ofFn u ++ List.ofFn v := by
    unfold cauchyVerts
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    rw [hfr]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← List.append_assoc]
    congr 1
    · apply List.ext_getElem
      · simp [L2, twoPtList, u]
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, u, List.get_eq_getElem]
        by_cases hlt : i < (H.1.sort (· ≤ ·)).length
        · have h1 : i < ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length := by simpa using hlt
          have h2 : i < ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)).length := by simpa using hlt
          simp only [L2, twoPtList, List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_map]; rfl
        · have h1 : ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 3), m)).length ≤ i := by
            simp only [List.length_map]; exact Nat.le_of_not_lt hlt
          have h2 : ((H.1.sort (· ≤ ·)).map fun m => ((0 : Fin 2), m)).length ≤ i := by
            simp only [List.length_map]; exact Nat.le_of_not_lt hlt
          simp only [L2, twoPtList, List.getElem_append_right h1, List.getElem_append_right h2, List.getElem_map,
            List.length_map]; rfl
    · apply List.ext_getElem <;> simp [v, aVal, d]
  rw [hcv, pfaffianList_block_expand _ L2.length d u v (fun _ _ => by simp [cauchyPairEntry, v])]
  simp only [threePtPolyDef, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hsub_u : ∀ T : Finset (Fin L2.length),
      sublistVec u T = (sublistVec L2.get T).map fun p => (Fin.castSucc p.1, p.2) := by
    intro T; simp [sublistVec, u, List.map_map]
  by_cases hcard : Sᶜ.card = d ∧ S.card % 2 = 0
  · rw [dif_pos hcard.1, dif_pos hcard]
    have hpf := pfaffian_intra_scale w hw0 (sublistVec L2.get S) (by rw [sublistVec_length]; exact hcard.2)
    rw [hsub_u S, hpf]
    have hS_le : S_list S / 2 ≤ M := by
      have hsp := twoPtList_split_sum H B S; dsimp [S_list, M, L2] at hsp ⊢; omega
    have hw_pow : w ^ M * (w⁻¹) ^ (S_list S / 2) = w ^ (M - S_list S / 2) := by
      calc w ^ M * (w⁻¹) ^ (S_list S / 2)
          = w ^ (M - S_list S / 2 + S_list S / 2) * (w⁻¹) ^ (S_list S / 2) := by rw [Nat.sub_add_cancel hS_le]
        _ = w ^ (M - S_list S / 2) * (w * w⁻¹) ^ (S_list S / 2) := by rw [pow_add, mul_assoc, mul_pow]
        _ = w ^ (M - S_list S / 2) := by rw [mul_inv_cancel₀ hw0, one_pow, mul_one]
    rw [Matrix.det_apply']
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h1w : (1 : ℚ) - w ≠ 0 := sub_ne_zero.mpr hw1.symm
    let uS : Fin d → Fin 2 × ℕ := fun r =>
      (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
    let degσ : ℕ := ∑ c : Fin d, if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0
    have hentry : ∀ c : Fin d,
        cauchyPairEntry (![(0 : ℚ), w, 1])
          ((sublistVec u Sᶜ)[(σ c).1]'(by rw [sublistVec_length, hcard.1]; exact (σ c).2)) (v c) =
        (-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS (σ c)).2 + aVal c) (uS (σ c)).2 : ℚ) *
          ((1 - w)⁻¹) ^ (if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0) := by
      intro c
      have hu : (sublistVec u Sᶜ)[(σ c).1]'(by rw [sublistVec_length, hcard.1]; exact (σ c).2) =
          (Fin.castSucc (uS (σ c)).1, (uS (σ c)).2) := by simp [hsub_u, uS]
      rw [hu]
      rcases huS : uS (σ c) with ⟨s0, m0⟩
      fin_cases s0
      · simp only [Fin.zero_eta, cauchyPairEntry, cauchyKernel, v, Fin.castSucc_zero,
          Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          zero_ne_one, ↓reduceIte, show (0 : Fin 3) ≠ 2 by decide,
          zero_sub, inv_neg, inv_one, pow_zero, mul_one]
        have hp : (-1 : ℚ) ^ m0 * (-1 : ℚ) ^ (m0 + aVal c + 1) = (-1 : ℚ) ^ (aVal c + 1) := by
          rw [← pow_add, show m0 + (m0 + aVal c + 1) = 2 * m0 + (aVal c + 1) by omega, pow_add, pow_mul]; norm_num
        calc (-1 : ℚ) ^ m0 * (Nat.choose (m0 + aVal c) m0 : ℚ) * (-1 : ℚ) ^ (m0 + aVal c + 1)
            = ((-1 : ℚ) ^ m0 * (-1 : ℚ) ^ (m0 + aVal c + 1)) * (Nat.choose (m0 + aVal c) m0 : ℚ) := by ring
          _ = _ := by rw [hp]
      · simp only [Fin.mk_one, cauchyPairEntry, cauchyKernel, v, Fin.castSucc_one,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_zero, Fin.isValue, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, hw1]
        have hsub_inv : (w - 1)⁻¹ = - (1 - w)⁻¹ := by rw [← inv_neg]; congr 1; ring
        rw [hsub_inv]
        have hnp : (-(1 - w)⁻¹) ^ (m0 + aVal c + 1) = (-1 : ℚ) ^ (m0 + aVal c + 1) * ((1 - w)⁻¹) ^ (m0 + aVal c + 1) :=
          neg_pow _ _
        rw [hnp]
        have hp : (-1 : ℚ) ^ m0 * (-1 : ℚ) ^ (m0 + aVal c + 1) = (-1 : ℚ) ^ (aVal c + 1) := by
          rw [← pow_add, show m0 + (m0 + aVal c + 1) = 2 * m0 + (aVal c + 1) by omega, pow_add, pow_mul]; norm_num
        calc (-1 : ℚ) ^ m0 * (Nat.choose (m0 + aVal c) m0 : ℚ) * ((-1 : ℚ) ^ (m0 + aVal c + 1) * ((1 - w)⁻¹) ^ (m0 + aVal c + 1))
            = ((-1 : ℚ) ^ m0 * (-1 : ℚ) ^ (m0 + aVal c + 1)) * (Nat.choose (m0 + aVal c) m0 : ℚ) * ((1 - w)⁻¹) ^ (m0 + aVal c + 1) := by ring
          _ = _ := by rw [hp]
    simp only [Matrix.of_apply, hentry, Finset.prod_mul_distrib]
    have hprod_deg : (∏ c : Fin d, ((1 - w)⁻¹) ^ (if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0)) =
        ((1 - w)⁻¹) ^ degσ := Finset.prod_pow_eq_pow_sum _ _ _
    rw [hprod_deg]
    have hdeg_le' : degσ ≤ M := threePt_deg_le H B A S hcard σ
    have h1w_pow : (1 - w) ^ M * ((1 - w)⁻¹) ^ degσ = (1 - w) ^ (M - degσ) := by
      calc (1 - w) ^ M * ((1 - w)⁻¹) ^ degσ
          = (1 - w) ^ (M - degσ + degσ) * ((1 - w)⁻¹) ^ degσ := by rw [Nat.sub_add_cancel hdeg_le']
        _ = (1 - w) ^ (M - degσ) * ((1 - w) * (1 - w)⁻¹) ^ degσ := by rw [pow_add, mul_assoc, mul_pow]
        _ = (1 - w) ^ (M - degσ) := by rw [mul_inv_cancel₀ h1w, one_pow, mul_one]
    rw [← hw_pow, ← h1w_pow]
    dsimp only [M, S_list]
    ring
  · rw [dif_neg hcard]
    by_cases hc1 : Sᶜ.card = d
    · have hodd : S.card % 2 = 1 := by omega
      rw [pfaffianList_odd _ _ (by rw [sublistVec_length]; exact hodd)]; simp
    · rw [dif_neg hc1]; simp

/-- Helper for `threePt_S_term_coeff`: pull `W_mat` determinant to `PowerSeries.C (wedgeCoeff) * X^deg`. -/
private lemma threePt_detW_eq {d N_top : ℕ} (uL : List (Fin 2 × ℕ)) (hlen : uL.length = d)
    (K : Finset (Fin N_top)) (hKc : K.card = d) :
    let uS : Fin d → Fin 2 × ℕ := fun r => uL[r.1]'(by rw [hlen]; exact r.2)
    let kVal : Fin d → ℕ := fun c => ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2)).1
    let E₀ : StrictPart (∑ g' ∈ K, (2 * g'.1 + 1)) :=
      ⟨K.image Fin.val, by rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]⟩
    let W_mat : Fin d → Fin N_top → PowerSeries ℚ := fun r g' =>
      if (uS r).2 ≤ g'.1 then
        PowerSeries.C ((Nat.choose g'.1 (uS r).2 : ℚ) * ((![(0 : ℤ), 1] (uS r).1 : ℚ) ^ (g'.1 - (uS r).2))) *
          PowerSeries.X ^ (g'.1 - (uS r).2)
      else 0
    Matrix.det (Matrix.of fun r c : Fin d =>
      W_mat r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2))) =
    if (∑ r : Fin d, (uS r).2) ≤ (∑ c : Fin d, kVal c) then
      PowerSeries.C ((wedgeCoeff ![(0 : ℤ), 1] uL E₀ : ℤ) : ℚ) *
        PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))
    else 0 := by
  intro uS kVal E₀ W_mat
  have hE₀_card : E₀.1.card = d := by rw [Finset.card_image_of_injective _ Fin.val_injective, hKc]
  have hE₀_sort : ∀ c : Fin d,
      (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hE₀_card]; exact c.2) = kVal c := by
    intro c
    have := congrArg (fun l : List ℕ => l[c.1]?) (sort_map_val_eq K).symm
    simpa [List.getElem?_eq_getElem, Finset.length_sort, hKc, hE₀_card, kVal, E₀] using this
  rw [Matrix.det_apply']
  have hterm_W : ∀ σ : Equiv.Perm (Fin d),
      (∏ c : Fin d, W_mat (σ c) ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2))) =
      if (∑ r : Fin d, (uS r).2) ≤ (∑ c : Fin d, kVal c) then
        PowerSeries.C (∏ c : Fin d, (Nat.choose (kVal c) (uS (σ c)).2 : ℚ) *
          ((![(0 : ℤ), 1] (uS (σ c)).1 : ℚ) ^ (kVal c - (uS (σ c)).2))) *
          PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))
      else 0 := by
    intro σ
    by_cases hall : ∀ c : Fin d, (uS (σ c)).2 ≤ kVal c
    · have hle : (∑ r : Fin d, (uS r).2) ≤ (∑ c : Fin d, kVal c) := by
        rw [← Fintype.sum_equiv σ (fun c => (uS (σ c)).2) (fun r => (uS r).2) (fun _ => rfl)]
        exact Finset.sum_le_sum fun c _ => hall c
      rw [if_pos hle]
      have h1 : ∀ c : Fin d, W_mat (σ c) ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2)) =
          PowerSeries.C ((Nat.choose (kVal c) (uS (σ c)).2 : ℚ) *
            ((![(0 : ℤ), 1] (uS (σ c)).1 : ℚ) ^ (kVal c - (uS (σ c)).2))) *
            PowerSeries.X ^ (kVal c - (uS (σ c)).2) := fun c => by
        dsimp only [W_mat]; rw [if_pos (hall c)]
      simp_rw [h1]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hsub_add : (∑ c : Fin d, (kVal c - (uS (σ c)).2)) + (∑ r : Fin d, (uS r).2) =
          ∑ c : Fin d, kVal c := by
        rw [← Fintype.sum_equiv σ (fun c => (uS (σ c)).2) (fun r => (uS r).2) (fun _ => rfl),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hall c)
      rw [← hsub_add, Nat.add_sub_cancel]
    · push Not at hall
      obtain ⟨c₀, hc₀⟩ := hall
      have h0 : (∏ c : Fin d, W_mat (σ c) ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c₀) (by dsimp only [W_mat]; rw [if_neg (by dsimp only [kVal] at hc₀; omega)])
      rw [h0]
      split_ifs
      · have hp0 : (∏ c : Fin d, (Nat.choose (kVal c) (uS (σ c)).2 : ℚ) *
            ((![(0 : ℤ), 1] (uS (σ c)).1 : ℚ) ^ (kVal c - (uS (σ c)).2))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [Nat.choose_eq_zero_of_lt hc₀, Nat.cast_zero, zero_mul])
        rw [hp0, map_zero, zero_mul]
      · rfl
  simp_rw [Matrix.of_apply, hterm_W]
  split_ifs with hle
  · have hlen_eq : uL.length = E₀.1.card := hlen.trans hE₀_card.symm
    have hwc : ((wedgeCoeff ![(0 : ℤ), 1] uL E₀ : ℤ) : ℚ) =
        ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℚ) *
          ∏ c : Fin d, (Nat.choose (kVal c) (uS (σ c)).2 : ℚ) *
            ((![(0 : ℤ), 1] (uS (σ c)).1 : ℚ) ^ (kVal c - (uS (σ c)).2)) := by
      unfold wedgeCoeff
      rw [dif_pos hlen_eq]
      dsimp only
      have hcast : Matrix.det (Matrix.of fun r c : Fin E₀.1.card =>
          (Nat.choose ((E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2))
            ((uL[r.1]'(by rw [hlen_eq]; exact r.2)).2) : ℤ) *
          (![(0 : ℤ), 1] ((uL[r.1]'(by rw [hlen_eq]; exact r.2)).1)) ^
            (((E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)) -
             ((uL[r.1]'(by rw [hlen_eq]; exact r.2)).2))) =
        Matrix.det (Matrix.of fun r c : Fin d =>
          (Nat.choose (kVal c) (uS r).2 : ℤ) * (![(0 : ℤ), 1] (uS r).1) ^ (kVal c - (uS r).2)) := by
        have hhelper : ∀ (n1 n2 : ℕ) (h : n1 = n2) (A1 : Matrix (Fin n1) (Fin n1) ℤ) (A2 : Matrix (Fin n2) (Fin n2) ℤ),
            (∀ r c : Fin n1, A1 r c = A2 (r.cast h) (c.cast h)) → A1.det = A2.det := by
          rintro n1 _ rfl A1 A2 heq; congr 1; ext r c; exact heq r c
        refine hhelper E₀.1.card d hE₀_card _ _ fun r c => ?_
        simp only [Matrix.of_apply, uS]
        have hc' := hE₀_sort (c.cast hE₀_card)
        have hr_lt : r.1 < uL.length := by rw [hlen_eq]; exact r.2
        simpa using congrArg (fun g0 => (Nat.choose g0 (uL[r.1]'hr_lt).2 : ℤ) *
          (![(0 : ℤ), 1] (uL[r.1]'hr_lt).1) ^ (g0 - (uL[r.1]'hr_lt).2)) hc'
      rw [hcast, Matrix.det_apply', Int.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.of_apply, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_natCast, Int.cast_id]
    rw [hwc, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hcs : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℚ) = PowerSeries.C (Equiv.Perm.sign σ : ℚ) := by
      ext m; cases m <;> simp
    rw [hcs, map_mul]; ring
  · simp

/-- Coefficient extraction for one `S`-summand in `threePt_series_eq_def`. -/
private lemma threePt_S_term_coeff {e g h₀ : ℕ} (H : StrictPart h₀) (B : StrictPart g) (A : StrictPart e)
    (n : ℕ) (S : Finset (Fin (twoPtList H B).length)) (hcard : Sᶜ.card = A.1.card ∧ S.card % 2 = 0) :
    let M : ℕ := (h₀ + g + e) / 2
    let L2 := twoPtList H B
    let d : ℕ := A.1.card
    let aVal : Fin d → ℕ := fun c => (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
    let S_list : Finset (Fin L2.length) → ℕ := fun S => ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum
    let cS : ℚ := (-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
      (-1 : ℚ) ^ (d * (d - 1) / 2)
    let uS : Fin d → Fin 2 × ℕ := fun r =>
      (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
    PowerSeries.coeff n (PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
      Matrix.det (Matrix.of fun r c : Fin d =>
        PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ)) *
          invOneSub ^ (if (uS r).1 = 1 then (uS r).2 + aVal c + 1 else 0))) =
    ∑ e₀ : Fin (2 * n + 1),
      if e₀.1 + e = 2 * n then
        ∑ E₀ : StrictPart e₀.1,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e₀.1, e]) (pairPart E₀ A)) *
            ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
              ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ))
      else 0 := by
  intro M L2 d aVal S_list cS uS
  have ha_sum : ∑ c : Fin d, (2 * aVal c + 1) = e := by
    have hA : ((A.1.sort (· ≤ ·)).map fun a => 2 * a + 1).sum = e :=
      (list_sum_map_sort A.1 (fun a => 2 * a + 1)).trans A.2
    calc ∑ c : Fin d, (2 * aVal c + 1)
        = (List.ofFn fun c : Fin d => 2 * aVal c + 1).sum := (Fin.sum_ofFn _).symm
      _ = ((A.1.sort (· ≤ ·)).map fun a => 2 * a + 1).sum := by
          congr 1; apply List.ext_getElem <;> simp [aVal, d]
      _ = e := hA
  let N_top : ℕ := 2 * n + h₀ + g + e + 1
  let W_mat : Fin d → Fin N_top → PowerSeries ℚ := fun r g' =>
    if (uS r).2 ≤ g'.1 then
      PowerSeries.C ((Nat.choose g'.1 (uS r).2 : ℚ) * ((![(0 : ℤ), 1] (uS r).1 : ℚ) ^ (g'.1 - (uS r).2))) *
        PowerSeries.X ^ (g'.1 - (uS r).2)
    else 0
  let K_mat : Fin d → Fin N_top → PowerSeries ℚ := fun c g' =>
    PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose (g'.1 + aVal c) g'.1 : ℚ))
  have hmat_mod : ∀ (r c : Fin d) (k : ℕ), k ≤ n →
      PowerSeries.coeff k (PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ)) *
        invOneSub ^ (if (uS r).1 = 1 then (uS r).2 + aVal c + 1 else 0)) =
      PowerSeries.coeff k (∑ g' : Fin N_top, W_mat r g' * K_mat c g') := by
    intro r c k hk
    have hu_le : (uS r).2 ≤ h₀ + g := by
      have hmem : uS r ∈ sublistVec L2.get Sᶜ := List.getElem_mem _
      have hle1 : 2 * (uS r).2 + 1 ≤ S_list Sᶜ := by
        dsimp only [S_list]; exact List.le_sum_of_mem (List.mem_map.mpr ⟨uS r, hmem, rfl⟩)
      have hsp := twoPtList_split_sum H B S; dsimp [S_list, L2] at hsp hle1; omega
    have hgk_lt : (uS r).2 + k < N_top := by omega
    rw [map_sum, Finset.sum_eq_single (⟨(uS r).2 + k, hgk_lt⟩ : Fin N_top)]
    · simp only [W_mat, K_mat, show (uS r).2 ≤ (uS r).2 + k by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      rw [mul_right_comm, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
      generalize hu : (uS r).1 = s0
      fin_cases s0
      · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ↓reduceIte, pow_zero, mul_one,
          Matrix.cons_val_zero, Int.cast_zero, PowerSeries.coeff_C]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [if_neg hk0, zero_pow hk0]; simp
      · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
          Int.cast_one, one_pow, mul_one, PowerSeries.coeff_C_mul, invOneSub_pow_coeff]
        have hchq : (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ) * (Nat.choose ((uS r).2 + aVal c + k) k : ℚ) =
            (Nat.choose ((uS r).2 + k) (uS r).2 : ℚ) * (Nat.choose ((uS r).2 + k + aVal c) ((uS r).2 + k) : ℚ) := by
          exact_mod_cast choose_mul_choose_eq (uS r).2 (aVal c) k
        calc (-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ) *
              (Nat.choose ((uS r).2 + aVal c + k) k : ℚ)
            = (-1 : ℚ) ^ (aVal c + 1) * ((Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ) *
              (Nat.choose ((uS r).2 + aVal c + k) k : ℚ)) := by ring
          _ = _ := by rw [hchq]; ring
    · intro g' _ hne
      simp only [W_mat, K_mat]
      split_ifs with hle
      · rw [mul_right_comm, ← map_mul, PowerSeries.coeff_C_mul_X_pow, if_neg]
        intro heq; apply hne; ext; simp; omega
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet_coeff_eq :
      PowerSeries.coeff n (PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
        Matrix.det (Matrix.of fun r c : Fin d =>
          PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ)) *
            invOneSub ^ (if (uS r).1 = 1 then (uS r).2 + aVal c + 1 else 0))) =
      PowerSeries.coeff n (PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
        Matrix.det (Matrix.of fun r c : Fin d => ∑ g' : Fin N_top, W_mat r g' * K_mat c g')) := by
    have htrunc : ∀ (A1 A2 : Matrix (Fin d) (Fin d) (PowerSeries ℚ)),
        (∀ r c (k : ℕ), k ≤ n → PowerSeries.coeff k (A1 r c) = PowerSeries.coeff k (A2 r c)) →
        ∀ k ≤ n, PowerSeries.coeff k A1.det = PowerSeries.coeff k A2.det := by
      intro A1 A2 hA k hk
      rw [Matrix.det_apply', Matrix.det_apply', map_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hcs : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℚ) = PowerSeries.C (Equiv.Perm.sign σ : ℚ) := by
        ext m; cases m <;> simp
      rw [hcs, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]; congr 1
      have hprod_eq : ∀ (s : Finset (Fin d)) (f1 f2 : Fin d → PowerSeries ℚ),
          (∀ c ∈ s, ∀ j ≤ k, PowerSeries.coeff j (f1 c) = PowerSeries.coeff j (f2 c)) →
          ∀ j ≤ k, PowerSeries.coeff j (∏ c ∈ s, f1 c) = PowerSeries.coeff j (∏ c ∈ s, f2 c) := by
        intro s; induction s using Finset.induction with
        | empty => intros; simp
        | insert x xs hx ihs =>
          intro f1 f2 hf j hj
          rw [Finset.prod_insert hx, Finset.prod_insert hx, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp1 : p.1 ≤ k := by have := Finset.mem_antidiagonal.mp hp; omega
          have hp2 : p.2 ≤ k := by have := Finset.mem_antidiagonal.mp hp; omega
          rw [hf x (Finset.mem_insert_self _ _) p.1 hp1,
            ihs f1 f2 (fun c hc => hf c (Finset.mem_insert_of_mem hc)) p.2 hp2]
      exact hprod_eq Finset.univ _ _ (fun c _ j hj => hA (σ c) c j (le_trans hj hk)) k le_rfl
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p.2 ≤ n := by have := Finset.mem_antidiagonal.mp hp; omega
    congr 1
    exact htrunc (Matrix.of fun r c : Fin d =>
          PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ)) *
            invOneSub ^ (if (uS r).1 = 1 then (uS r).2 + aVal c + 1 else 0))
      (Matrix.of fun r c : Fin d => ∑ g' : Fin N_top, W_mat r g' * K_mat c g')
      (fun r c k hk => hmat_mod r c k hk) p.2 hp2
  rw [hdet_coeff_eq, det_mul_transpose_eq_sum_sub W_mat K_mat, Finset.mul_sum, map_sum]
  have hK_term : ∀ K : { K : Finset (Fin N_top) // K.card = d },
      PowerSeries.coeff n (PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
        (Matrix.det (Matrix.of fun r c : Fin d =>
          W_mat r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))) *
         Matrix.det (Matrix.of fun r c : Fin d =>
          K_mat r ((K.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, K.2]; exact c.2))))) =
      if (∑ g' ∈ K.1, (2 * g'.1 + 1)) + e = 2 * n then
        let E₀ : StrictPart (∑ g' ∈ K.1, (2 * g'.1 + 1)) :=
          ⟨K.1.image Fin.val, by rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]⟩
        pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![∑ g' ∈ K.1, (2 * g'.1 + 1), e]) (pairPart E₀ A)) *
          ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
            ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ))
      else 0 := by
    rintro ⟨K, hKc⟩
    let kVal : Fin d → ℕ := fun c => ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2)).1
    let E₀ : StrictPart (∑ g' ∈ K, (2 * g'.1 + 1)) :=
      ⟨K.image Fin.val, by rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]⟩
    have hE₀_card : E₀.1.card = d := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, hKc]
    have hE₀_sort : ∀ c : Fin d,
        (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hE₀_card]; exact c.2) = kVal c := by
      intro c
      have := congrArg (fun l : List ℕ => l[c.1]?) (sort_map_val_eq K).symm
      simpa [List.getElem?_eq_getElem, Finset.length_sort, hKc, hE₀_card, kVal, E₀] using this
    have hk_sum : ∑ c : Fin d, (2 * kVal c + 1) = ∑ g' ∈ K, (2 * g'.1 + 1) := by
      calc ∑ c : Fin d, (2 * kVal c + 1)
          = (List.ofFn fun c : Fin d => 2 * kVal c + 1).sum := (Fin.sum_ofFn _).symm
        _ = ((K.sort (· ≤ ·)).map fun g' : Fin N_top => 2 * g'.1 + 1).sum := by
            congr 1; apply List.ext_getElem
            · simp [hKc, d]
            · intro i hi1 hi2; simp [kVal]
        _ = ∑ g' ∈ K, (2 * g'.1 + 1) := list_sum_map_sort K _
    have hu_sum : ∑ r : Fin d, (2 * (uS r).2 + 1) = S_list Sᶜ := by
      calc ∑ r : Fin d, (2 * (uS r).2 + 1)
          = (List.ofFn fun r : Fin d => 2 * (uS r).2 + 1).sum := (Fin.sum_ofFn _).symm
        _ = ((sublistVec L2.get Sᶜ).map fun p => 2 * p.2 + 1).sum := by
            congr 1; apply List.ext_getElem
            · simp [sublistVec_length, hcard.1, d]
            · intro i hi1 hi2; simp [uS]
    have hdetK :
        Matrix.det (Matrix.of fun r c : Fin d =>
          K_mat r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2))) =
        PowerSeries.C ((∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
          Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ))) := by
      rw [← Matrix.det_transpose (Matrix.of fun r c : Fin d =>
        K_mat r ((K.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort, hKc]; exact c.2))),
        Matrix.det_apply', Matrix.det_apply', map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hcs : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℚ) = PowerSeries.C (Equiv.Perm.sign σ : ℚ) := by
        ext m; cases m <;> simp
      simp only [Matrix.transpose_apply, Matrix.of_apply, K_mat, kVal, hcs,
        ← map_prod, ← map_mul, Finset.prod_mul_distrib]
      congr 1; ring
    have hdetW := threePt_detW_eq (sublistVec L2.get Sᶜ) (by rw [sublistVec_length, hcard.1]) K hKc
    dsimp only at hdetW
    rw [hdetK, hdetW]
    have hexp_iff : (∑ r : Fin d, (uS r).2) ≤ (∑ c : Fin d, kVal c) →
        ((M - S_list S / 2) + ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) = n ↔
         (∑ g' ∈ K, (2 * g'.1 + 1)) + e = 2 * n) := by
      intro hle
      have hsp := twoPtList_split_sum H B S
      have h2S : S_list S % 2 = 0 := by
        have hpar : ∀ (L : List (Fin 2 × ℕ)), (L.map fun p => 2 * p.2 + 1).sum % 2 = L.length % 2 := by
          intro L; induction L with
          | nil => simp
          | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        rw [hpar, sublistVec_length]; exact hcard.2
      have h2e : e = 2 * (∑ c : Fin d, aVal c) + d := by
        rw [← ha_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum]
      have h2u : S_list Sᶜ = 2 * (∑ r : Fin d, (uS r).2) + d := by
        rw [← hu_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum]
      have h2k : (∑ g' ∈ K, (2 * g'.1 + 1)) = 2 * (∑ c : Fin d, kVal c) + d := by
        rw [← hk_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum]
      have hSL : S_list S + S_list Sᶜ = h₀ + g := hsp
      have hM : M = (h₀ + g + e) / 2 := rfl
      omega
    split_ifs with hle hsum hsum
    · have hexp_eq : (M - S_list S / 2) + ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) = n :=
        (hexp_iff hle).mpr hsum
      have hrew : PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
            (PowerSeries.C ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ) *
              PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) *
              PowerSeries.C ((∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
                Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ)))) =
          PowerSeries.C (cS * ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ) *
            ((∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
              Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ)))) *
            PowerSeries.X ^ n := by
        set w0 : ℚ := ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ)
        set k0 : ℚ := (∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
          Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ))
        calc PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
              (PowerSeries.C w0 * PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) * PowerSeries.C k0)
            = (PowerSeries.C cS * PowerSeries.C w0 * PowerSeries.C k0) *
              (PowerSeries.X ^ (M - S_list S / 2) * PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))) := by ring
          _ = PowerSeries.C (cS * w0 * k0) * PowerSeries.X ^ ((M - S_list S / 2) + ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))) := by
              rw [← map_mul, ← map_mul, ← pow_add]
          _ = _ := by rw [hexp_eq]
      rw [hrew, PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
      change _ = pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![∑ g' ∈ K, (2 * g'.1 + 1), e]) (pairPart E₀ A)) *
          ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
            ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ))
      rw [cauchy_twoPt_pfaffian_eq_det, dif_pos hE₀_card]
      have hdet_E₀ : Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ)) =
          Matrix.det (Matrix.of fun r c : Fin A.1.card =>
            let mr := (E₀.1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hE₀_card]; exact r.2)
            let ac := (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
            (Nat.choose (mr + ac) mr : ℚ)) := by
        congr 1; ext r c; simp only [Matrix.of_apply, hE₀_sort, aVal]
      rw [hdet_E₀]; dsimp only [cS, d, aVal]; ring
    · have hexp_ne : (M - S_list S / 2) + ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) ≠ n :=
        fun h => hsum ((hexp_iff hle).mp h)
      have hrew : PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
            (PowerSeries.C ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ) *
              PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) *
              PowerSeries.C ((∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
                Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ)))) =
          PowerSeries.C (cS * ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ) *
            ((∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
              Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ)))) *
            PowerSeries.X ^ ((M - S_list S / 2) + ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))) := by
        set w0 : ℚ := ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ)
        set k0 : ℚ := (∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
          Matrix.det (Matrix.of fun r c : Fin d => (Nat.choose (kVal r + aVal c) (kVal r) : ℚ))
        calc PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
              (PowerSeries.C w0 * PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2)) * PowerSeries.C k0)
            = (PowerSeries.C cS * PowerSeries.C w0 * PowerSeries.C k0) *
              (PowerSeries.X ^ (M - S_list S / 2) * PowerSeries.X ^ ((∑ c : Fin d, kVal c) - (∑ r : Fin d, (uS r).2))) := by ring
          _ = _ := by rw [← map_mul, ← map_mul, ← pow_add]
      rw [hrew, PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hexp_ne)]
    · simp only [zero_mul, mul_zero, map_zero]
      symm
      change pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![∑ g' ∈ K, (2 * g'.1 + 1), e]) (pairPart E₀ A)) *
          ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
            ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ)) = 0
      suffices hw0 : wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ = 0 by rw [hw0]; simp
      have hlen_eq : (sublistVec L2.get Sᶜ).length = E₀.1.card := by
        rw [sublistVec_length, hcard.1, hE₀_card]
      unfold wedgeCoeff
      rw [dif_pos hlen_eq, Matrix.det_apply']
      apply Finset.sum_eq_zero; intro σ _
      have hex : ∃ c : Fin E₀.1.card,
          (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) <
          ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2 := by
        by_contra hall; push Not at hall; apply hle
        have hsum_le : ∑ c : Fin E₀.1.card,
            ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2 ≤
            ∑ c : Fin E₀.1.card, (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) :=
          Finset.sum_le_sum fun c _ => hall c
        have hl : (∑ c : Fin E₀.1.card,
            ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2) =
            ∑ r : Fin d, (uS r).2 := by
          rw [Fintype.sum_equiv σ (fun c => ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2)
            (fun r => ((sublistVec L2.get Sᶜ)[r.1]'(by rw [hlen_eq]; exact r.2)).2) (fun _ => rfl)]
          exact Fintype.sum_equiv (finCongr hE₀_card) _ _ fun _ => rfl
        have hr : (∑ c : Fin E₀.1.card, (E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)) =
            ∑ c : Fin d, kVal c :=
          Fintype.sum_equiv (finCongr hE₀_card) _ _ fun c => by simpa using hE₀_sort (c.cast hE₀_card)
        rw [hl, hr] at hsum_le
        exact hsum_le
      obtain ⟨c₀, hc₀⟩ := hex
      have hp0 : (∏ c : Fin E₀.1.card,
          (Nat.choose ((E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2))
            ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2 : ℤ) *
          (![(0 : ℤ), 1] ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).1) ^
            (((E₀.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)) -
             ((sublistVec L2.get Sᶜ)[(σ c).1]'(by rw [hlen_eq]; exact (σ c).2)).2)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [Nat.choose_eq_zero_of_lt hc₀]; simp)
      simp only [Matrix.of_apply, hp0, mul_zero]
    · simp
  simp_rw [hK_term]
  by_cases h2n : e ≤ 2 * n
  · let e₀_val : Fin (2 * n + 1) := ⟨2 * n - e, by omega⟩
    rw [Finset.sum_eq_single e₀_val]
    · rw [if_pos (by dsimp [e₀_val]; omega), ← Finset.sum_filter]
      symm
      have hsubE : (∑ E₀ : StrictPart e₀_val.1,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e₀_val.1, e]) (pairPart E₀ A)) *
            ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
              ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ))) =
          ∑ E₀ ∈ Finset.univ.filter (fun E₀ : StrictPart e₀_val.1 => E₀.1.card = d),
            pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
              (cauchyVerts (m := ![e₀_val.1, e]) (pairPart E₀ A)) *
              ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
                ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ)) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun E₀ _ hE₀ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE₀
        rw [cauchy_twoPt_pfaffian_eq_det, dif_neg hE₀, zero_mul]
      rw [hsubE]
      refine Finset.sum_bij
        (fun E₀ hE₀ =>
          ⟨E₀.1.attach.image fun x =>
            ⟨x.1, by have := Finset.mem_range.mp (strictPart_subset_range E₀ x.2); dsimp [e₀_val, N_top] at *; omega⟩,
           by rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
               Finset.card_attach]; exact (Finset.mem_filter.mp hE₀).2⟩)
        (fun E₀ hE₀ => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (congrArg Fin.val h))]
          have hsumE : (∑ x ∈ E₀.1.attach, (2 * x.1 + 1)) = e₀_val.1 :=
            (Finset.sum_attach E₀.1 (fun x => 2 * x + 1)).trans E₀.2
          rw [hsumE]; dsimp [e₀_val]; omega)
        (fun E1 _ E2 _ h => by
          apply Subtype.ext; ext z
          have hz := congrArg (fun T : { K : Finset (Fin N_top) // K.card = d } => z ∈ T.1.image Fin.val) h
          have himg : ∀ E : StrictPart e₀_val.1,
              (E.1.attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp (strictPart_subset_range E x.2); dsimp [e₀_val, N_top] at *; omega⟩ : Fin N_top))).image Fin.val = E.1 := by
            intro E; ext y; simp
          exact eq_iff_iff.mp (by simpa only [himg] using hz))
        (fun K hK => by
          rw [Finset.mem_filter] at hK
          let E₀ : StrictPart e₀_val.1 := ⟨K.1.image Fin.val, by
            rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]; dsimp [e₀_val]; omega⟩
          refine ⟨E₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Finset.card_image_of_injective _ Fin.val_injective, K.2]⟩, ?_⟩
          apply Subtype.ext; ext x
          simp only [E₀, Finset.mem_image, Finset.mem_attach, Subtype.exists, true_and]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩; exact Fin.ext (congrArg Fin.val hxy) ▸ hy
          · intro hx; exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩)
        (fun E₀ _ => by
          have hsum_eq : (∑ g' ∈ E₀.1.attach.image (fun x =>
              (⟨x.1, by have := Finset.mem_range.mp (strictPart_subset_range E₀ x.2); dsimp [e₀_val, N_top] at *; omega⟩ : Fin N_top)),
              (2 * g'.1 + 1)) = e₀_val.1 := by
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (congrArg Fin.val h))]
            exact (Finset.sum_attach E₀.1 (fun x => 2 * x + 1)).trans E₀.2
          have hset_eq : (E₀.1.attach.image (fun x =>
              (⟨x.1, by have := Finset.mem_range.mp (strictPart_subset_range E₀ x.2); dsimp [e₀_val, N_top] at *; omega⟩ : Fin N_top))).image Fin.val = E₀.1 := by
            ext y; simp
          have hheq : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (X1 : StrictPart m1) (X2 : StrictPart m2),
              X1.1 = X2.1 →
              pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
                (cauchyVerts (m := ![m1, e]) (pairPart X1 A)) *
                ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
                  ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) X1 : ℤ) : ℚ)) =
              pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
                (cauchyVerts (m := ![m2, e]) (pairPart X2 A)) *
                ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
                  ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) X2 : ℤ) : ℚ)) := by
            rintro m1 _ rfl X1 X2 hs; cases Subtype.ext hs; rfl
          exact hheq e₀_val.1 _ hsum_eq.symm E₀ _ hset_eq.symm)
    · intro e₀' _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp [e₀_val]; omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero (fun K _ => if_neg (by omega))]
    symm; exact Finset.sum_eq_zero fun e₀ _ => if_neg (by omega)

/-- Cleared `(0, X, 1)` polynomial from `twoPtFusionDef` agrees with `cauchy_cluster_fusion`'s `P`
and factors as `(1 - X)^M * S_def` in `PowerSeries ℚ`. -/
private lemma threePt_series_eq_def {e g h₀ : ℕ} (H : StrictPart h₀) (B : StrictPart g) (A : StrictPart e)
    (P : Polynomial ℚ)
    (hP_eval : ∀ w : ℚ, w ≠ 0 → w ≠ 1 →
      P.eval w = (1 - w) ^ ((h₀ + g + e) / 2) * w ^ ((h₀ + g + e) / 2) *
        pfaffianList (cauchyPairEntry (![(0 : ℚ), w, 1]))
          (cauchyVerts (m := ![h₀, g, e]) (fun s => match s with | 0 => H | 1 => B | 2 => A))) :
    (Polynomial.coeToPowerSeries.ringHom P) =
      (Polynomial.coeToPowerSeries.ringHom ((1 - Polynomial.X) ^ ((h₀ + g + e) / 2))) *
        PowerSeries.mk (fun n : ℕ =>
          ∑ e₀ : Fin (2 * n + 1),
            if e₀.1 + e = 2 * n then
              ∑ E₀ : StrictPart e₀.1,
                pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
                  (cauchyVerts (m := ![e₀.1, e]) (pairPart E₀ A)) *
                  (twoPtFusionDef e₀.1 g h₀ H B E₀ : ℚ)
            else 0) := by
  let M : ℕ := (h₀ + g + e) / 2
  let L2 := twoPtList H B
  let d : ℕ := A.1.card
  let aVal : Fin d → ℕ := fun c => (A.1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2)
  let S_list : Finset (Fin L2.length) → ℕ := fun S => ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum
  rw [threePt_poly_eq H B A P hP_eval]
  let ι : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  have hιX : ι Polynomial.X = PowerSeries.X := by ext n; simp [ι, PowerSeries.coeff_X]
  have hιC : ∀ a : ℚ, ι (Polynomial.C a) = PowerSeries.C a := coeToPowerSeries_C
  have hι1X : ι (1 - Polynomial.X) = 1 - PowerSeries.X := by rw [map_sub, map_one, hιX]
  let termS : Finset (Fin L2.length) → PowerSeries ℚ := fun S =>
    if hcard : Sᶜ.card = d ∧ S.card % 2 = 0 then
      let cS : ℚ := (-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
        (-1 : ℚ) ^ (d * (d - 1) / 2)
      let uS : Fin d → Fin 2 × ℕ := fun r =>
        (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
      PowerSeries.C cS * PowerSeries.X ^ (M - S_list S / 2) *
        Matrix.det (Matrix.of fun r c : Fin d =>
          PowerSeries.C ((-1 : ℚ) ^ (aVal c + 1) * (Nat.choose ((uS r).2 + aVal c) (uS r).2 : ℚ)) *
            invOneSub ^ (if (uS r).1 = 1 then (uS r).2 + aVal c + 1 else 0))
    else 0
  have hfac : ι (threePtPolyDef H B A) = ι ((1 - Polynomial.X) ^ M) * (∑ S : Finset (Fin L2.length), termS S) := by
    simp only [threePtPolyDef, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp only [termS]
    by_cases hcard : Sᶜ.card = d ∧ S.card % 2 = 0
    · rw [dif_pos hcard, dif_pos hcard, Matrix.det_apply']
      simp only [RingHom.map_mul ι, RingHom.map_pow ι, map_sum, hιX, hι1X, hιC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      let uS : Fin d → Fin 2 × ℕ := fun r =>
        (sublistVec L2.get Sᶜ)[r.1]'(by rw [sublistVec_length, hcard.1]; exact r.2)
      let degσ : ℕ := ∑ c : Fin d, if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0
      have hdeg_le' : degσ ≤ M := threePt_deg_le H B A S hcard σ
      have h1X_pow : (1 - PowerSeries.X) ^ M * invOneSub ^ degσ = (1 - PowerSeries.X) ^ (M - degσ) := by
        calc (1 - PowerSeries.X) ^ M * invOneSub ^ degσ
            = (1 - PowerSeries.X) ^ (M - degσ + degσ) * invOneSub ^ degσ := by rw [Nat.sub_add_cancel hdeg_le']
          _ = (1 - PowerSeries.X) ^ (M - degσ) * ((1 - PowerSeries.X) * invOneSub) ^ degσ := by rw [pow_add, mul_assoc, mul_pow]
          _ = (1 - PowerSeries.X) ^ (M - degσ) := by rw [one_sub_X_mul_invOneSub, one_pow, mul_one]
      simp only [Matrix.of_apply, Finset.prod_mul_distrib, ← map_prod]
      have hprod_deg : (∏ c : Fin d, invOneSub ^ (if (uS (σ c)).1 = 1 then (uS (σ c)).2 + aVal c + 1 else 0)) =
          invOneSub ^ degσ := Finset.prod_pow_eq_pow_sum _ _ _
      rw [hprod_deg]
      have hcast_sgn : ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℚ) = PowerSeries.C (Equiv.Perm.sign σ : ℚ) := by
        ext n; cases n <;> simp
      rw [hcast_sgn, ← h1X_pow]
      set cS_val : ℚ := (-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
        (-1 : ℚ) ^ (d * (d - 1) / 2)
      set p_val : ℚ := (∏ c : Fin d, (-1 : ℚ) ^ (aVal c + 1)) *
        (∏ c : Fin d, (Nat.choose ((uS (σ c)).2 + aVal c) (uS (σ c)).2 : ℚ))
      have hc_mul : PowerSeries.C ((Equiv.Perm.sign σ : ℚ) * p_val) =
          PowerSeries.C (Equiv.Perm.sign σ : ℚ) * PowerSeries.C p_val := map_mul PowerSeries.C _ _
      dsimp only [M, S_list]
      change PowerSeries.C cS_val * PowerSeries.X ^ ((h₀ + g + e) / 2 - ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum / 2) *
          (PowerSeries.C ((Equiv.Perm.sign σ : ℚ) * p_val) * ((1 - PowerSeries.X) ^ ((h₀ + g + e) / 2) * invOneSub ^ degσ)) =
        (1 - PowerSeries.X) ^ ((h₀ + g + e) / 2) *
          (PowerSeries.C cS_val * PowerSeries.X ^ ((h₀ + g + e) / 2 - ((sublistVec L2.get S).map fun p => 2 * p.2 + 1).sum / 2) *
            (PowerSeries.C (Equiv.Perm.sign σ : ℚ) * (PowerSeries.C p_val * invOneSub ^ degσ)))
      rw [hc_mul]; ring
    · rw [dif_neg hcard, dif_neg hcard, map_zero, mul_zero]
  rw [hfac]; congr 1
  ext n
  rw [PowerSeries.coeff_mk, map_sum]
  have hS_full : ∀ S : Finset (Fin L2.length),
      PowerSeries.coeff n (termS S) =
      ∑ e₀ : Fin (2 * n + 1),
        if e₀.1 + e = 2 * n then
          ∑ E₀ : StrictPart e₀.1,
            pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
              (cauchyVerts (m := ![e₀.1, e]) (pairPart E₀ A)) *
              ((-1 : ℚ) ^ subsetInv S * ((pfaffianList twoPtIntraZ (sublistVec L2.get S) : ℤ) : ℚ) *
                ((wedgeCoeff ![(0 : ℤ), 1] (sublistVec L2.get Sᶜ) E₀ : ℤ) : ℚ))
        else 0 := by
    intro S; dsimp only [termS]
    by_cases hcard : Sᶜ.card = d ∧ S.card % 2 = 0
    · rw [dif_pos hcard]; exact threePt_S_term_coeff H B A n S hcard
    · rw [dif_neg hcard, map_zero]
      symm; apply Finset.sum_eq_zero; intro e₀ _
      split_ifs
      · apply Finset.sum_eq_zero; intro E₀ _
        by_cases hc1 : Sᶜ.card = d
        · have hodd : S.card % 2 = 1 := by omega
          rw [pfaffianList_odd twoPtIntraZ _ (by rw [sublistVec_length]; exact hodd)]; simp
        · by_cases hEc : E₀.1.card = d
          · unfold wedgeCoeff; rw [dif_neg (by rw [sublistVec_length, hEc]; exact hc1)]; simp
          · rw [cauchy_twoPt_pfaffian_eq_det, dif_neg hEc, zero_mul]
      · rfl
  simp_rw [hS_full]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  split_ifs with hsum
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun E₀ _ => ?_
    rw [← Finset.mul_sum]; congr 1
    dsimp only [L2, twoPtList, twoPtFusionDef, clusterFusion]
    push_cast; rfl
  · simp

/-- Any `twoPtFusion` witnessing `cauchy_cluster_fusion` equals `twoPtFusionDef` identically! -/
private lemma twoPtFusion_eq_def :
    let twoPt := Classical.choose cauchy_cluster_fusion
    ∀ (e g h : ℕ) (H : StrictPart h) (B : StrictPart g) (E : StrictPart e),
      twoPt e g h H B E = twoPtFusionDef e g h H B E := by
  intro twoPt e g h₀ H B
  have hcf := (Classical.choose_spec cauchy_cluster_fusion).1
  let blk : Fin 3 → Fin 2 := ![0, 0, 1]
  let α : Fin 3 → ℚ := ![0, 1, 0]
  let hvec : Fin 3 → ℕ := ![h₀, g, e]
  have hα : ∀ i i' : Fin 3, blk i = blk i' → i ≠ i' → α i ≠ α i' := by
    intro i i' hb hne; fin_cases i <;> fin_cases i' <;> simp [blk, α] at hb hne ⊢
  obtain ⟨ε_perm, I_fusion, _, hmono, hsing, hpair, hrat⟩ := hcf ℚ blk α hα hvec
  have hε : ε_perm = 1 := hmono (by intro i j hij; fin_cases i <;> fin_cases j <;> simp [blk] at hij ⊢)
  let p : Fin 2 → ℚ := ![0, 1]
  have hp : Function.Injective p := by intro i j hij; fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
  obtain ⟨hQ0, _, P, hP⟩ := hrat p hp
  have hQ_eq :
      (∏ x ∈ Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.1 < x.2 ∧ blk x.1 ≠ blk x.2),
        (Polynomial.C (p (blk x.1) - p (blk x.2)) +
          Polynomial.C (α x.1 - α x.2) * Polynomial.X) ^ ((∑ i : Fin 3, hvec i) / 2)) =
      (1 - Polynomial.X) ^ ((h₀ + g + e) / 2) := by
    have hfilt : (Finset.univ.filter (fun x : Fin 3 × Fin 3 => x.1 < x.2 ∧ blk x.1 ≠ blk x.2)) =
        {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
      ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide
    have hsum_h : ∑ i : Fin 3, hvec i = h₀ + g + e := by simp [Fin.sum_univ_three, hvec, add_assoc]
    rw [hfilt, Finset.prod_pair (by decide), hsum_h]
    simp only [blk, p, α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_sub, sub_zero, sub_self, map_neg, map_one, map_zero,
      zero_mul, add_zero]
    rw [← mul_pow]; congr 1; ring
  have hdiff : ∀ A : StrictPart e,
      ∑ E₀ : StrictPart e,
        pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
          ((twoPt e g h₀ H B E₀ : ℚ) - (twoPtFusionDef e g h₀ H B E₀ : ℚ)) = 0 := by
    intro A
    let I : ∀ i : Fin 3, StrictPart (hvec i) := fun i => match i with | 0 => H | 1 => B | 2 => A
    obtain ⟨_, hP_eval, hP_ps⟩ := hP I
    have hP_eval' : ∀ w : ℚ, w ≠ 0 → w ≠ 1 →
        (P I).eval w = (1 - w) ^ ((h₀ + g + e) / 2) * w ^ ((h₀ + g + e) / 2) *
          pfaffianList (cauchyPairEntry (![(0 : ℚ), w, 1]))
            (cauchyVerts (m := ![h₀, g, e]) (fun s => match s with | 0 => H | 1 => B | 2 => A)) := by
      intro w hw0 hw1
      have hinj : Function.Injective (fun i : Fin 3 => p (blk i) + w * α i) := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp [p, blk, α] at hij ⊢ <;>
          first | exact hw0 hij.symm | exact hw0 hij | exact hw1 hij.symm | exact hw1 hij
      have h1 := hP_eval w hinj
      rw [hQ_eq] at h1
      have hsum_h : ∑ i : Fin 3, hvec i = h₀ + g + e := by simp [Fin.sum_univ_three, hvec, add_assoc]
      have hpts : (fun i : Fin 3 => p (blk i) + w * α i) = ![(0 : ℚ), w, 1] := by
        funext i; fin_cases i <;> simp [p, blk, α]
      rw [hsum_h, hpts, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X] at h1
      exact h1
    have hps_def := threePt_series_eq_def H B A (P I) hP_eval'
    rw [hQ_eq] at hP_ps
    have hQ_inv : invOneSub ^ ((h₀ + g + e) / 2) *
        Polynomial.coeToPowerSeries.ringHom ((1 - Polynomial.X : Polynomial ℚ) ^ ((h₀ + g + e) / 2)) = 1 := by
      have hιX : Polynomial.coeToPowerSeries.ringHom (Polynomial.X : Polynomial ℚ) = PowerSeries.X := by
        ext n; simp [PowerSeries.coeff_X]
      rw [map_pow, map_sub, map_one, hιX, ← mul_pow, mul_comm, one_sub_X_mul_invOneSub, one_pow]
    have hS_eq :
        PowerSeries.mk (fun n : ℕ =>
          (ε_perm : ℚ) *
            ∑ e_v : Fin 2 → Fin (2 * n + 1),
              if ∑ j : Fin 2, (e_v j).1 = 2 * n then
                ∑ E : ∀ j : Fin 2, StrictPart (e_v j).1,
                  pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                    ∏ j : Fin 2, I_fusion j (e_v j).1 (fun i => I i.1) (E j)
              else 0) =
        PowerSeries.mk (fun n : ℕ =>
          ∑ e₀ : Fin (2 * n + 1),
            if e₀.1 + e = 2 * n then
              ∑ E₀ : StrictPart e₀.1,
                pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
                  (cauchyVerts (m := ![e₀.1, e]) (pairPart E₀ A)) *
                  (twoPtFusionDef e₀.1 g h₀ H B E₀ : ℚ)
            else 0) := by
      have hP_ps' : Polynomial.coeToPowerSeries.ringHom (P I) =
          Polynomial.coeToPowerSeries.ringHom ((1 - Polynomial.X : Polynomial ℚ) ^ ((h₀ + g + e) / 2)) *
            PowerSeries.mk (fun n : ℕ =>
              (ε_perm : ℚ) *
                ∑ e_v : Fin 2 → Fin (2 * n + 1),
                  if ∑ j : Fin 2, (e_v j).1 = 2 * n then
                    ∑ E : ∀ j : Fin 2, StrictPart (e_v j).1,
                      pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                        ∏ j : Fin 2, I_fusion j (e_v j).1 (fun i => I i.1) (E j)
                  else 0) := hP_ps
      have hmul := congrArg (fun z : PowerSeries ℚ => invOneSub ^ ((h₀ + g + e) / 2) * z)
        (hP_ps'.symm.trans hps_def)
      simpa only [← mul_assoc, hQ_inv, one_mul] using hmul
    have hce := congrArg (PowerSeries.coeff e) hS_eq
    simp only [PowerSeries.coeff_mk, hε, Int.cast_one, one_mul] at hce
    have hLHS_e :
        (∑ e_v : Fin 2 → Fin (2 * e + 1),
          if ∑ j : Fin 2, (e_v j).1 = 2 * e then
            ∑ E : ∀ j : Fin 2, StrictPart (e_v j).1,
              pfaffianList (cauchyPairEntry p) (cauchyVerts E) *
                ∏ j : Fin 2, I_fusion j (e_v j).1 (fun i => I i.1) (E j)
          else 0) =
        ∑ E₀ : StrictPart e,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
            (twoPt e g h₀ H B E₀ : ℚ) := by
      let ev₀ : Fin 2 → Fin (2 * e + 1) := fun _ => ⟨e, by omega⟩
      rw [Finset.sum_eq_single ev₀]
      · rw [if_pos (by simp [ev₀, two_mul])]
        let emb : StrictPart e → (∀ j : Fin 2, StrictPart (ev₀ j).1) :=
          fun E₀ j => match j with | 0 => E₀ | 1 => A
        have hemb_inj : Function.Injective emb := fun E1 E2 h => by
          simpa [emb] using congrFun h 0
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
          refine Finset.sum_congr rfl fun E₀ _ => ?_
          rw [Fin.prod_univ_two]
          have hI0 := hpair 0 0 1 (by decide) (by intro i; fin_cases i <;> decide) rfl rfl e
            (fun i => I i.1) E₀
          have hI1 := hsing 1 2 (by intro i; fin_cases i <;> decide) rfl e (fun i => I i.1) A
          have hcv : cauchyVerts (m := fun j => (ev₀ j).1) (emb E₀) =
              cauchyVerts (m := ![e, e]) (pairPart E₀ A) := by
            unfold cauchyVerts
            have hfr : List.finRange 2 = [0, 1] := by decide
            rw [hfr]; rfl
          rw [hcv]
          change pfaffianList (cauchyPairEntry (![(0 : ℚ), 1])) (cauchyVerts (pairPart E₀ A)) *
            (I_fusion 0 e (fun i => I i.1) E₀ * I_fusion 1 e (fun i => I i.1) A) = _
          rw [hI0, hI1, if_pos rfl, mul_one]; rfl
        · intro E _ hE
          have hE1 : (E 1).1 ≠ A.1 := by
            intro hEq; apply hE; rw [Finset.mem_image]
            refine ⟨E 0, Finset.mem_univ _, ?_⟩
            funext j; fin_cases j
            · rfl
            · exact Subtype.ext hEq.symm
          rw [Fin.prod_univ_two, hsing 1 2 (by intro i; fin_cases i <;> decide) rfl e (fun i => I i.1) (E 1),
            if_neg hE1]; ring
      · intro ev _ hne
        split_ifs with hsum
        · apply Finset.sum_eq_zero; intro E _
          rw [Fin.prod_univ_two, hsing 1 2 (by intro i; fin_cases i <;> decide) rfl (ev 1).1 (fun i => I i.1) (E 1)]
          by_cases hE1 : (E 1).1 = A.1
          · exfalso
            have he1 : (ev 1).1 = e := by rw [← (E 1).2, hE1, A.2]
            have he0 : (ev 0).1 = e := by simp only [Fin.sum_univ_two] at hsum; omega
            apply hne; funext j; fin_cases j <;> ext <;> simp [ev₀, he0, he1]
          · rw [if_neg hE1]; ring
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS_e :
        (∑ e₀ : Fin (2 * e + 1),
          if e₀.1 + e = 2 * e then
            ∑ E₀ : StrictPart e₀.1,
              pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
                (cauchyVerts (m := ![e₀.1, e]) (pairPart E₀ A)) *
                (twoPtFusionDef e₀.1 g h₀ H B E₀ : ℚ)
          else 0) =
        ∑ E₀ : StrictPart e,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
            (twoPtFusionDef e g h₀ H B E₀ : ℚ) := by
      rw [Finset.sum_eq_single (⟨e, by omega⟩ : Fin (2 * e + 1))]
      · rw [if_pos (by dsimp; omega)]
      · intro e₀ _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by simp; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS_e, hRHS_e] at hce
    have hsub : (∑ E₀ : StrictPart e,
        pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
          (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
          ((twoPt e g h₀ H B E₀ : ℚ) - (twoPtFusionDef e g h₀ H B E₀ : ℚ))) =
        (∑ E₀ : StrictPart e,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
            (twoPt e g h₀ H B E₀ : ℚ)) -
        (∑ E₀ : StrictPart e,
          pfaffianList (cauchyPairEntry (![(0 : ℚ), 1]))
            (cauchyVerts (m := ![e, e]) (pairPart E₀ A)) *
            (twoPtFusionDef e g h₀ H B E₀ : ℚ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, hce, sub_self]
  intro E
  have h0 := cauchy_twoPt_gram_inj e (fun E₀ => (twoPt e g h₀ H B E₀ : ℚ) - (twoPtFusionDef e g h₀ H B E₀ : ℚ)) hdiff E
  exact_mod_cast sub_eq_zero.mp h0

/-- Component energy of species `sp` in `a : StrictPartPow r e`. -/
private def spEnergy {r e : ℕ} (a : StrictPartPow r e) (sp : Fin r) : ℕ :=
  ∑ i ∈ a.1 sp, (2 * i + 1)

/-- Component strict partition of species `sp` in `a : StrictPartPow r e`. -/
private def spPart {r e : ℕ} (a : StrictPartPow r e) (sp : Fin r) : StrictPart (spEnergy a sp) :=
  ⟨a.1 sp, rfl⟩

/-- `r`-species two-point fusion map `I_{e'}^{e, g} : V_{e/2}^{(r)} ⊗ V_{g/2}^{(r)} → V_{e'/2}^{(r)}` over `ℤ`. -/
private def twoPtFusionPow (r e' g e : ℕ)
    (a : StrictPartPow r e) (x : StrictPartPow r g) (b : StrictPartPow r e') : ℤ :=
  ∏ sp : Fin r, twoPtFusionDef (spEnergy b sp) (spEnergy x sp) (spEnergy a sp)
    (spPart a sp) (spPart x sp) (spPart b sp)

/-- `r`-species triangular seam shift `S_j : V_{g/2}^{(r)} → V_{j/2}^{(r)}` over `ℤ`. -/
private def seamShiftPowZ (r g j : ℕ) (x : StrictPartPow r g) (y : StrictPartPow r j) : ℤ :=
  ∏ sp : Fin r, seamShiftZ (spEnergy x sp) (spEnergy y sp) (spPart x sp) (spPart y sp)

/-- **Step 1 lifted to `r` species over `ℤ`:** `twoPtFusionPow` seam transposition. -/
private lemma twoPtFusionPow_seam_transpose (r e e' g : ℕ)
    (a : StrictPartPow r e) (x : StrictPartPow r g) (b : StrictPartPow r e') :
    twoPtFusionPow r e' g e a x b =
      (∏ sp : Fin r, (-1 : ℤ) ^ ((x.1 sp).card * ((x.1 sp).card + 1) / 2)) *
        ∑ j : Fin (g + 1), ∑ y : StrictPartPow r j.1,
          seamShiftPowZ r g j.1 x y * twoPtFusionPow r e j.1 e' b y a := by
  unfold twoPtFusionPow
  have h1 : ∀ sp : Fin r,
      twoPtFusionDef (spEnergy b sp) (spEnergy x sp) (spEnergy a sp)
        (spPart a sp) (spPart x sp) (spPart b sp) =
      (-1 : ℤ) ^ ((x.1 sp).card * ((x.1 sp).card + 1) / 2) *
        ∑ j : Fin (spEnergy x sp + 1), ∑ y : StrictPart j.1,
          seamShiftZ (spEnergy x sp) j.1 (spPart x sp) y *
            twoPtFusionDef (spEnergy a sp) j.1 (spEnergy b sp) (spPart b sp) y (spPart a sp) :=
    fun sp => twoPtFusionDef_seam_transpose (spEnergy a sp) (spEnergy b sp) (spEnergy x sp)
      (spPart a sp) (spPart x sp) (spPart b sp)
  simp_rw [h1, Finset.prod_mul_distrib]
  congr 1
  let F_sp : ∀ sp : Fin r, (Σ j : Fin (spEnergy x sp + 1), StrictPart j.1) → ℤ := fun sp p =>
    seamShiftZ (spEnergy x sp) p.1.1 (spPart x sp) p.2 *
      twoPtFusionDef (spEnergy a sp) p.1.1 (spEnergy b sp) (spPart b sp) p.2 (spPart a sp)
  have hsig : ∀ sp : Fin r,
      (∑ j : Fin (spEnergy x sp + 1), ∑ y : StrictPart j.1,
        seamShiftZ (spEnergy x sp) j.1 (spPart x sp) y *
          twoPtFusionDef (spEnergy a sp) j.1 (spEnergy b sp) (spPart b sp) y (spPart a sp)) =
      ∑ p : (Σ j : Fin (spEnergy x sp + 1), StrictPart j.1), F_sp sp p :=
    fun sp => (Fintype.sum_sigma (F_sp sp)).symm
  simp_rw [hsig]
  rw [Fintype.prod_sum F_sp]
  let Dom := ∀ sp : Fin r, Σ j : Fin (spEnergy x sp + 1), StrictPart j.1
  let Cod := Σ j : Fin (g + 1), StrictPartPow r j.1
  let f : Dom → Cod := fun u =>
    let jtot : ℕ := ∑ sp : Fin r, (u sp).1.1
    have hjle : jtot ≤ g := by
      have hx : ∑ sp : Fin r, spEnergy x sp = g := x.2
      rw [← hx]; exact Finset.sum_le_sum fun sp _ => Nat.lt_succ_iff.mp (u sp).1.2
    ⟨⟨jtot, Nat.lt_succ_of_le hjle⟩, ⟨fun sp => (u sp).2.1, by
      refine Finset.sum_congr rfl fun sp _ => (u sp).2.2⟩⟩
  have hf_inj : Function.Injective f := by
    intro u1 u2 h; funext sp
    have hset : (u1 sp).2.1 = (u2 sp).2.1 := congrArg (fun z : Cod => z.2.1 sp) h
    have hj : (u1 sp).1 = (u2 sp).1 := Fin.ext (by rw [← (u1 sp).2.2, ← (u2 sp).2.2, hset])
    exact Sigma.ext hj ((Subtype.heq_iff_coe_eq (fun _ => by simp [hj])).mpr hset)
  have hRHS : (∑ j : Fin (g + 1), ∑ y : StrictPartPow r j.1,
        seamShiftPowZ r g j.1 x y * twoPtFusionPow r e j.1 e' b y a) =
      ∑ z : Cod, seamShiftPowZ r g z.1.1 x z.2 * twoPtFusionPow r e z.1.1 e' b z.2 a :=
    (Fintype.sum_sigma (fun z : Cod =>
      seamShiftPowZ r g z.1.1 x z.2 * twoPtFusionPow r e z.1.1 e' b z.2 a)).symm
  change (∑ u : Dom, ∏ sp : Fin r, F_sp sp (u sp)) =
    ∑ j : Fin (g + 1), ∑ y : StrictPartPow r j.1,
      seamShiftPowZ r g j.1 x y * twoPtFusionPow r e j.1 e' b y a
  rw [hRHS]
  have hvan : ∀ z : Cod, z ∉ Finset.univ.image f →
      seamShiftPowZ r g z.1.1 x z.2 * twoPtFusionPow r e z.1.1 e' b z.2 a = 0 := by
    intro ⟨j, y⟩ hnot
    by_cases hle : ∀ sp : Fin r, spEnergy y sp ≤ spEnergy x sp
    · exfalso; apply hnot; rw [Finset.mem_image]
      refine ⟨fun sp => ⟨⟨spEnergy y sp, Nat.lt_succ_of_le (hle sp)⟩, spPart y sp⟩, Finset.mem_univ _, ?_⟩
      have hj_eq : (∑ sp : Fin r, spEnergy y sp) = j.1 := y.2
      refine Sigma.ext (Fin.ext hj_eq) ?_
      dsimp [f]; exact (Subtype.heq_iff_coe_eq (fun _ => by simp [hj_eq])).mpr rfl
    · push Not at hle
      obtain ⟨sp₀, hsp₀⟩ := hle
      have hss0 : seamShiftZ (spEnergy x sp₀) (spEnergy y sp₀) (spPart x sp₀) (spPart y sp₀) = 0 := by
        unfold seamShiftZ
        split_ifs with hlen
        · rw [Matrix.det_apply']
          apply Finset.sum_eq_zero; intro σ _
          have hex : ∃ c : Fin (spPart y sp₀).1.card,
              ((spPart x sp₀).1.sort (· ≤ ·))[(σ c).1]'(by rw [Finset.length_sort, hlen]; exact (σ c).2) <
              ((spPart y sp₀).1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) := by
            by_contra hall; push Not at hall
            have hsum_le : ∑ c : Fin (spPart y sp₀).1.card,
                (2 * ((spPart y sp₀).1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1) ≤
                ∑ c : Fin (spPart y sp₀).1.card,
                (2 * ((spPart x sp₀).1.sort (· ≤ ·))[(σ c).1]'(by rw [Finset.length_sort, hlen]; exact (σ c).2) + 1) :=
              Finset.sum_le_sum fun c _ => by have := hall c; omega
            have hL : (∑ c : Fin (spPart y sp₀).1.card,
                (2 * ((spPart y sp₀).1.sort (· ≤ ·))[c.1]'(by rw [Finset.length_sort]; exact c.2) + 1)) = spEnergy y sp₀ := by
              rw [← Fin.sum_ofFn]; dsimp [spEnergy, spPart]
              rw [← list_sum_map_sort (y.1 sp₀) (fun z => 2 * z + 1)]
              congr 1; apply List.ext_getElem
              · simp
              · intro _ _ _; simp only [List.getElem_ofFn, List.getElem_map] ; rfl
            have hR : (∑ c : Fin (spPart y sp₀).1.card,
                (2 * ((spPart x sp₀).1.sort (· ≤ ·))[(σ c).1]'(by rw [Finset.length_sort, hlen]; exact (σ c).2) + 1)) = spEnergy x sp₀ := by
              rw [Fintype.sum_equiv σ _ (fun r => 2 * ((spPart x sp₀).1.sort (· ≤ ·))[r.1]'(by rw [Finset.length_sort, hlen]; exact r.2) + 1) (fun _ => rfl)]
              rw [← Fin.sum_ofFn]; dsimp [spEnergy, spPart]
              rw [← list_sum_map_sort (x.1 sp₀) (fun z => 2 * z + 1)]
              congr 1; apply List.ext_getElem
              · simp [show (x.1 sp₀).card = (y.1 sp₀).card from hlen]
              · intro _ _ _; simp only [List.getElem_ofFn, List.getElem_map] ; rfl
            omega
          obtain ⟨c₀, hc₀⟩ := hex
          dsimp only [Matrix.of_apply]
          rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [Nat.choose_eq_zero_of_lt hc₀]; simp), mul_zero]
        · rfl
      unfold seamShiftPowZ
      rw [Finset.prod_eq_zero (Finset.mem_univ sp₀) hss0, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun z _ hz => hvan z hz)]
  rw [Finset.sum_image (fun _ _ _ _ h => hf_inj h)]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold seamShiftPowZ twoPtFusionPow
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun sp _ => ?_
  have hspE : spEnergy (f u).2 sp = (u sp).1.1 := (u sp).2.2
  have hgen : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (Y1 : StrictPart m1) (Y2 : StrictPart m2),
      Y1.1 = Y2.1 →
      seamShiftZ (spEnergy x sp) m1 (spPart x sp) Y1 *
        twoPtFusionDef (spEnergy a sp) m1 (spEnergy b sp) (spPart b sp) Y1 (spPart a sp) =
      seamShiftZ (spEnergy x sp) m2 (spPart x sp) Y2 *
        twoPtFusionDef (spEnergy a sp) m2 (spEnergy b sp) (spPart b sp) Y2 (spPart a sp) := by
    rintro m1 _ rfl Y1 Y2 hs; cases Subtype.ext hs; rfl
  exact hgen _ _ hspE.symm (u sp).2 (spPart (f u).2 sp) rfl

end Step1

end SimpleOmega94.LocalConcStep1

open BigOperators
open scoped Classical

theorem solution :
    let twoPt := Classical.choose SimpleOmega94.cauchy_cluster_fusion
    (∃ seamShiftZ : ∀ (g j : ℕ), SimpleOmega94.StrictPart g → SimpleOmega94.StrictPart j → ℤ,
      (∀ (e e' g : ℕ) (a : SimpleOmega94.StrictPart e) (x : SimpleOmega94.StrictPart g) (b : SimpleOmega94.StrictPart e'),
        twoPt e' g e a x b =
          (-1 : ℤ) ^ (x.1.card * (x.1.card + 1) / 2) *
            ∑ j : Fin (g + 1), ∑ y : SimpleOmega94.StrictPart j.1,
              seamShiftZ g j.1 x y * twoPt e j.1 e' b y a) ∧
      (∀ (r e e' g : ℕ) (a : SimpleOmega94.StrictPartPow r e) (x : SimpleOmega94.StrictPartPow r g) (b : SimpleOmega94.StrictPartPow r e'),
        (∏ sp : Fin r,
            twoPt (∑ i ∈ b.1 sp, (2 * i + 1)) (∑ i ∈ x.1 sp, (2 * i + 1))
              (∑ i ∈ a.1 sp, (2 * i + 1)) ⟨a.1 sp, rfl⟩ ⟨x.1 sp, rfl⟩ ⟨b.1 sp, rfl⟩) =
          (∏ sp : Fin r, (-1 : ℤ) ^ ((x.1 sp).card * ((x.1 sp).card + 1) / 2)) *
            ∑ j : Fin (g + 1), ∑ y : SimpleOmega94.StrictPartPow r j.1,
              (∏ sp : Fin r,
                  seamShiftZ (∑ i ∈ x.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    ⟨x.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩) *
              (∏ sp : Fin r,
                  twoPt (∑ i ∈ a.1 sp, (2 * i + 1)) (∑ i ∈ y.1 sp, (2 * i + 1))
                    (∑ i ∈ b.1 sp, (2 * i + 1)) ⟨b.1 sp, rfl⟩ ⟨y.1 sp, rfl⟩ ⟨a.1 sp, rfl⟩))) ∧
    (∀ {α R : Type} [CommRing R] (M : α → α → R) (l : List α),
      l.length % 2 = 1 → SimpleOmega94.pfaffianList M l = 0) ∧
    (∀ {α R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (M : α → α → R) (l : List α),
      φ (SimpleOmega94.pfaffianList M l) = SimpleOmega94.pfaffianList (fun x y => φ (M x y)) l) ∧
    (∀ {β R : Type} [CommRing R] [Fintype β] (M : β → β → R) (n : ℕ) (c : Fin n → β → R),
      SimpleOmega94.pfaffianList (fun i j : Fin n => ∑ a : β, ∑ b : β, c i a * c j b * M a b)
        (List.finRange n) =
      ∑ f : Fin n → β, (∏ i : Fin n, c i (f i)) * SimpleOmega94.pfaffianList M (List.ofFn f)) ∧
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x y, M y x = - M x y) →
      ∀ (u v : List α),
        SimpleOmega94.pfaffianList M (u ++ v) = (-1 : R) ^ (u.length * v.length) * SimpleOmega94.pfaffianList M (v ++ u)) ∧
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x, M x x = 0) → (∀ x y, M y x = - M x y) →
      ∀ {n : ℕ} (f : Fin n → α) {i j : Fin n}, i ≠ j → f i = f j →
        SimpleOmega94.pfaffianList M (List.ofFn f) = 0) ∧
    (∀ {α R : Type} [CommRing R] (M : α → α → R),
      (∀ x y, M y x = - M x y) →
      ∀ {n : ℕ} (v : Fin n → α) (σ : Equiv.Perm (Fin n)),
        SimpleOmega94.pfaffianList M (List.ofFn (v ∘ σ)) =
          (Equiv.Perm.sign σ : R) * SimpleOmega94.pfaffianList M (List.ofFn v)) := by
  dsimp only
  have hEq := SimpleOmega94.LocalConcStep1.twoPtFusion_eq_def
  dsimp only at hEq
  refine ⟨⟨SimpleOmega94.LocalConcStep1.seamShiftZ, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e e' g a x b
    simp_rw [hEq]
    exact SimpleOmega94.LocalConcStep1.twoPtFusionDef_seam_transpose e e' g a x b
  · intro r e e' g a x b
    simp_rw [hEq]
    exact SimpleOmega94.LocalConcStep1.twoPtFusionPow_seam_transpose r e e' g a x b
  · intro α R _ M l hl; exact SimpleOmega94.LocalConcStep1.pfaffianList_odd M l hl
  · intro α R S _ _ φ M l; exact SimpleOmega94.LocalConcStep1.pfaffianList_map_ringHom φ M l
  · intro β R _ _ M n c; exact SimpleOmega94.LocalConcStep1.pfaffianList_multilinearity M n c
  · intro α R _ M hskew u v; exact SimpleOmega94.LocalConcStep1.pfaffianList_append_comm hskew u v
  · intro α R _ M hdiag hskew n f i j hij heq
    exact SimpleOmega94.LocalConcStep1.pfaffianList_dup_ofFn hdiag hskew f hij heq
  · intro α R _ M hskew n v σ; exact SimpleOmega94.LocalConcStep1.pfaffianList_perm hskew v σ
