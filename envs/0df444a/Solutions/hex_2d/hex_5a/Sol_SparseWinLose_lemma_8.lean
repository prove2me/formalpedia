-- Prove2me | solution 1 for SparseWinLose.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:15:24.442361+00:00
-- url     : https://prove2.me/submissions/d56f4437-da6b-4b19-a470-eb857528d3ce

import Mathlib
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_8e.hex_3a.Def_SparseWinLose_DualSim

set_option autoImplicit false
namespace SparseWinLose.CntT
open scoped BigOperators

lemma cnt_le_card {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (T : Finset (Fin N))
    (h : ∀ c, v c ∈ S → c ∈ T) : cnt v S ≤ T.card := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact h c hc

lemma cnt_le_add {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ) (T : Finset (Fin N))
    (f : Fin M → Fin N) (h : ∀ c, v c ∈ S → c ∈ T ∨ ∃ i, w i ∈ S' ∧ f i = c) :
    cnt v S ≤ T.card + cnt w S' := by
  classical
  unfold cnt
  calc (Finset.univ.filter (fun i => v i ∈ S)).card
      ≤ (T ∪ (Finset.univ.filter (fun i => w i ∈ S')).image f).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rcases h c hc with h1 | ⟨i, hi, rfl⟩
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, by simp [hi], rfl⟩)
    _ ≤ T.card + ((Finset.univ.filter (fun i => w i ∈ S')).image f).card := Finset.card_union_le _ _
    _ ≤ T.card + (Finset.univ.filter (fun i => w i ∈ S')).card := by
        gcongr; exact Finset.card_image_le

lemma cnt_le_map {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin N → Fin M) (hf : ∀ c, v c ∈ S → w (f c) ∈ S')
    (hinj : ∀ c c', v c ∈ S → v c' ∈ S → f c = f c' → c = c') : cnt v S ≤ cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  simpa using hf c hc

lemma cnt_eq_of_bij {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ)
    (f : Fin M → Fin N) (hf : ∀ i, w i ∈ S' → v (f i) ∈ S)
    (hinj : ∀ i i', w i ∈ S' → w i' ∈ S' → f i = f i' → i = i')
    (hsurj : ∀ c, v c ∈ S → ∃ i, w i ∈ S' ∧ f i = c) : cnt v S = cnt w S' := by
  classical
  unfold cnt
  rw [← Finset.card_image_of_injOn (f := f) (fun c hc c' hc' e => hinj c c'
    (by simpa using hc) (by simpa using hc') e)]
  congr 1
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hc; exact hsurj c hc
  · rintro ⟨i, hi, rfl⟩; exact hf i hi

lemma cnt_mono {N : ℕ} (v : Fin N → ℝ) {S S' : Set ℝ} (h : S ⊆ S') : cnt v S ≤ cnt v S' := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  exact h hc

lemma exists_of_cnt_pos {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : 0 < cnt v S) : ∃ i, v i ∈ S := by
  classical
  unfold cnt at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h
  exact ⟨i, by simpa using hi⟩

lemma cnt_eq_zero {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : ∀ i, v i ∉ S) : cnt v S = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; exact h i

lemma cnt_one_unique {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (h : cnt v S = 1) :
    ∃ x, v x ∈ S ∧ ∀ c, v c ∈ S → c = x := by
  classical
  unfold cnt at h
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  refine ⟨x, ?_, fun c hc => ?_⟩
  · have : x ∈ Finset.univ.filter (fun i => v i ∈ S) := by rw [hx]; simp
    simpa using this
  · have : c ∈ Finset.univ.filter (fun i => v i ∈ S) := by simpa using hc
    rw [hx] at this; simpa using this

lemma cnt_one_of {N : ℕ} (v : Fin N → ℝ) (S : Set ℝ) (x : Fin N) (h : ∀ c, v c ∈ S ↔ c = x) :
    cnt v S = 1 := by
  classical
  unfold cnt
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact h c

end SparseWinLose.CntT

namespace SparseWinLose.L8
open SparseWinLose SparseWinLose.CntT


variable {n m k : ℕ} {A : Fin n → Fin m → ℝ}

lemma DE1 (r : Fin (4 * k + n)) (c : Fin (5 * k + (m - 2 * k))) (hr : r.val < 4 * k) :
    Dual.simA k A r c = if c.val < 5 * k ∧ c.val / 5 = r.val / 4 then
      (if c.val % 5 < 3 then Dual.S (r.val % 2) (c.val % 5)
       else if c.val % 5 = 3 then (if r.val % 4 < 2 then 1 else 0)
       else (if 2 ≤ r.val % 4 then 1 else 0)) else 0 := by
  simp only [Dual.simA, if_pos hr]

lemma DE2 (r : Fin (4 * k + n)) (c : Fin (5 * k + (m - 2 * k))) (hr : 4 * k ≤ r.val)
    (hc : c.val < 5 * k) (hkm : 2 * k ≤ m) :
    Dual.simA k A r c =
      if c.val % 5 = 0 then
        (if A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5), by omega⟩ = 2 then 2 else 0)
      else if c.val % 5 = 1 then
        (if A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5), by omega⟩ = 1 then 1 else 0)
      else if c.val % 5 = 2 then
        (if A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5) + 1, by omega⟩ = 1 then 1 else 0)
      else 0 := by
  have e1 : getE A (r.val - 4 * k) (2 * (c.val / 5)) =
      A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5), by omega⟩ := by
    unfold getE; rw [dif_pos ⟨by omega, by omega⟩]
  have e2 : getE A (r.val - 4 * k) (2 * (c.val / 5) + 1) =
      A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5) + 1, by omega⟩ := by
    unfold getE; rw [dif_pos ⟨by omega, by omega⟩]
  simp only [Dual.simA, if_neg (show ¬ r.val < 4 * k by omega), if_pos hc, e1, e2]

lemma DE3 (r : Fin (4 * k + n)) (c : Fin (5 * k + (m - 2 * k))) (hr : 4 * k ≤ r.val)
    (hc : 5 * k ≤ c.val) (hkm : 2 * k ≤ m) :
    Dual.simA k A r c = A ⟨r.val - 4 * k, by omega⟩ ⟨2 * k + (c.val - 5 * k), by omega⟩ := by
  simp only [Dual.simA, if_neg (show ¬ r.val < 4 * k by omega),
    if_neg (show ¬ c.val < 5 * k by omega), getE]
  rw [dif_pos ⟨by omega, by omega⟩]

variable (hA : Stage2Side A) (hk : Dual.TwoTwosFirst k A)
include hA hk

/-- (F1) rows `i < k` are `2` exactly at columns `2i, 2i+1`. -/
lemma F1 (i : Fin n) (hi : i.val < k) (j : Fin m) :
    A i j = if j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 then 2 else 0 := by
  have h2 : cnt (A i) {2} = 2 := (hk.2.2.1 i).mp hi
  obtain ⟨g1, g2⟩ := hk.2.2.2 i hi
  have hkm := hk.2.1
  have e1 : A i ⟨2 * i.val, by omega⟩ = 2 := by
    simp only [getE] at g1; rwa [dif_pos ⟨i.isLt, by omega⟩] at g1
  have e2 : A i ⟨2 * i.val + 1, by omega⟩ = 2 := by
    simp only [getE] at g2; rwa [dif_pos ⟨i.isLt, by omega⟩] at g2
  have h02 : ∀ j, A i j = 0 ∨ A i j = 2 := by
    rcases hA.2.1 i with (⟨h01, _⟩ | ⟨_, h1, _⟩) | ⟨h02, _⟩
    · exfalso
      have := cnt_eq_zero (A i) {2} (fun j hj => by
        rcases h01 j with h | h <;> rw [h] at hj <;> norm_num at hj)
      omega
    · omega
    · exact h02
  split_ifs with hj
  · rcases hj with hj | hj
    · rw [show j = ⟨2 * i.val, by omega⟩ from Fin.ext hj]; exact e1
    · rw [show j = ⟨2 * i.val + 1, by omega⟩ from Fin.ext hj]; exact e2
  · rcases h02 j with h | h
    · exact h
    · exfalso
      have : 3 ≤ cnt (A i) {2} := by
        classical
        unfold cnt
        have hsub : ({⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩, j} : Finset (Fin m)) ⊆
            Finset.univ.filter (fun j => A i j ∈ ({2} : Set ℝ)) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff]
          rcases hx with rfl | rfl | rfl
          · exact e1
          · exact e2
          · exact h
        refine le_trans ?_ (Finset.card_le_card hsub)
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      omega

/-- (F2) the only `2` in column `2i` or `2i+1` (`i < k`) is in row `i`. -/
lemma F2 (i : Fin n) (hi : i.val < k) (j : Fin m) (hj : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1)
    (r : Fin n) (hr : A r j = 2) : r = i := by
  have hc := (hA.1 j).2.2
  have hi2 : A i j = 2 := by rw [F1 hA hk i hi j, if_pos hj]
  obtain ⟨x, _, hx⟩ := cnt_one_unique (fun r => A r j) {2} (by
    have : 0 < cnt (fun r => A r j) {2} := by
      classical
      unfold cnt
      exact Finset.card_pos.mpr ⟨i, by simp [hi2]⟩
    omega)
  rw [hx r (by simp [hr]), hx i (by simp [hi2])]

/-- (F3) columns `2i` and `2i+1` (`i < k`) have exactly one `1`. -/
lemma F3 (i : Fin n) (hi : i.val < k) (j : Fin m) (hj : j.val = 2 * i.val ∨ j.val = 2 * i.val + 1) :
    cnt (fun r => A r j) {1} = 1 := by
  have h2 : cnt (A i) {2} = 2 := (hk.2.2.1 i).mp hi
  exact hA.2.2 i h2 j (by rw [F1 hA hk i hi j, if_pos hj])

/-- (F4) a row `r ≥ k` has its `2`s only in columns `≥ 2k`. -/
lemma F4 (r : Fin n) (hr : k ≤ r.val) (j : Fin m) (h : A r j = 2) : 2 * k ≤ j.val := by
  by_contra hj
  have := F2 hA hk ⟨j.val / 2, by have := hk.1; omega⟩ (by simp; omega) j (by simp; omega) r h
  have := congrArg Fin.val this; simp at this; omega


lemma colCopy (c : Fin (5 * k + (m - 2 * k))) (hc : 5 * k ≤ c.val) :
    Stage2Col (fun r => Dual.simA k A r c) := by
  have hkm : 2 * k ≤ m := hk.2.1
  let j : Fin m := ⟨2 * k + (c.val - 5 * k), by omega⟩
  obtain ⟨h012, hc12, hc2⟩ := hA.1 j
  have hv : ∀ r : Fin (4 * k + n), Dual.simA k A r c = 0 ∨
      (∃ h : 4 * k ≤ r.val, Dual.simA k A r c = A ⟨r.val - 4 * k, by omega⟩ j) := by
    intro r
    by_cases hr : r.val < 4 * k
    · left; rw [DE1 r c hr, if_neg (by omega)]
    · right; exact ⟨by omega, DE3 r c (by omega) hc hkm⟩
  have hn : 0 < n ∨ ∀ r : Fin (4 * k + n), r.val < 4 * k := by
    rcases Nat.eq_zero_or_pos n with h | h
    · right; intro r; omega
    · left; exact h
  have hmap : ∀ S : Set ℝ, (0 : ℝ) ∉ S →
      cnt (fun r => Dual.simA k A r c) S ≤ cnt (fun i => A i j) S := by
    intro S h0
    rcases hn with hn | hn
    · refine cnt_le_map _ _ S S (fun r => ⟨r.val - 4 * k, by omega⟩) ?_ ?_
      · intro r hr
        rcases hv r with h | ⟨_, h⟩
        · rw [h] at hr; exact absurd hr h0
        · rw [h] at hr; exact hr
      · intro r r' hr hr' e
        rcases hv r with h | ⟨h1, _⟩
        · rw [h] at hr; exact absurd hr h0
        rcases hv r' with h | ⟨h1', _⟩
        · rw [h] at hr'; exact absurd hr' h0
        have := congrArg Fin.val e; simp at this
        exact Fin.ext (by omega)
    · rw [cnt_eq_zero]; · omega
      intro r hr
      rcases hv r with h | ⟨h1, _⟩
      · rw [h] at hr; exact h0 hr
      · have := hn r; omega
  refine ⟨?_, le_trans (hmap _ (by norm_num)) hc12, le_trans (hmap _ (by norm_num)) hc2⟩
  intro r
  rcases hv r with h | ⟨_, h⟩
  · simp [h]
  · show Dual.simA k A r c ∈ _
    rw [h]; exact h012 _

lemma colP0 (c : Fin (5 * k + (m - 2 * k))) (hc : c.val < 5 * k) (h0 : c.val % 5 = 0) :
    Stage2Col (fun r => Dual.simA k A r c) := by
  have hkm : 2 * k ≤ m := hk.2.1
  have hkn : k ≤ n := hk.1
  have hv : ∀ r : Fin (4 * k + n), Dual.simA k A r c = 0 ∨
      ((r.val = 4 * (c.val / 5) ∨ r.val = 4 * (c.val / 5) + 2) ∧ Dual.simA k A r c = 1) ∨
      (r.val = 4 * k + c.val / 5 ∧ Dual.simA k A r c = 2) := by
    intro r
    by_cases hr : r.val < 4 * k
    · rw [DE1 r c hr]
      by_cases he : c.val / 5 = r.val / 4
      · rw [if_pos ⟨hc, he⟩, if_pos (by omega), h0]
        rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
        · right; left; exact ⟨by omega, by simp [Dual.S, hp]⟩
        · left; simp [Dual.S, hp]
      · left; rw [if_neg (by tauto)]
    · rw [DE2 r c (by omega) hc hkm, if_pos h0]
      by_cases ha : A ⟨r.val - 4 * k, by omega⟩ ⟨2 * (c.val / 5), by omega⟩ = 2
      · right; right
        have := F2 hA hk ⟨c.val / 5, by omega⟩ (by simp; omega) _ (by simp) _ ha
        have := congrArg Fin.val this; simp at this
        exact ⟨by omega, by simp [ha]⟩
      · left; simp [ha]
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_card _ _ {⟨4 * (c.val / 5), by omega⟩, ⟨4 * (c.val / 5) + 2, by omega⟩,
      ⟨4 * k + c.val / 5, by omega⟩} ?_) (le_trans Finset.card_le_three (by norm_num))
    intro r hr
    rcases hv r with h | ⟨he, _⟩ | ⟨he, _⟩
    · rw [h] at hr; norm_num at hr
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  · refine le_trans (cnt_le_card _ _ {⟨4 * k + c.val / 5, by omega⟩} ?_) (by simp)
    intro r hr
    rcases hv r with h | ⟨_, h⟩ | ⟨he, _⟩
    · rw [h] at hr; norm_num at hr
    · rw [h] at hr; norm_num at hr
    · simp [Fin.ext_iff, he]

lemma colP12 (c : Fin (5 * k + (m - 2 * k))) (hc : c.val < 5 * k)
    (h12 : c.val % 5 = 1 ∨ c.val % 5 = 2) :
    Stage2Col (fun r => Dual.simA k A r c) := by
  have hkm : 2 * k ≤ m := hk.2.1
  have hkn : k ≤ n := hk.1
  let j : Fin m := ⟨2 * (c.val / 5) + (c.val % 5 - 1), by omega⟩
  have hv : ∀ r : Fin (4 * k + n), Dual.simA k A r c = 0 ∨
      ((r.val = 4 * (c.val / 5) + 1 ∨ r.val = 4 * (c.val / 5) + 3) ∧ Dual.simA k A r c = 1) ∨
      ((∃ h : 4 * k ≤ r.val, A ⟨r.val - 4 * k, by omega⟩ j = 1) ∧ Dual.simA k A r c = 1) := by
    intro r
    by_cases hr : r.val < 4 * k
    · rw [DE1 r c hr]
      by_cases he : c.val / 5 = r.val / 4
      · rw [if_pos ⟨hc, he⟩, if_pos (by omega)]
        rcases Nat.mod_two_eq_zero_or_one r.val with hp | hp
        · left; simp [Dual.S, hp, show c.val % 5 ≠ 0 by omega]
        · right; left
          exact ⟨by omega, by simp [Dual.S, hp, show c.val % 5 ≠ 0 by omega]⟩
      · left; rw [if_neg (by tauto)]
    · rw [DE2 r c (by omega) hc hkm, if_neg (by omega)]
      rcases h12 with h1 | h2
      · rw [if_pos h1]
        have ej : (⟨2 * (c.val / 5), by omega⟩ : Fin m) = j := Fin.ext (by simp [j]; omega)
        rw [ej]
        by_cases ha : A ⟨r.val - 4 * k, by omega⟩ j = 1
        · right; right; exact ⟨⟨by omega, ha⟩, by simp [ha]⟩
        · left; simp [ha]
      · rw [if_neg (by omega), if_pos h2]
        have ej : (⟨2 * (c.val / 5) + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp [j]; omega)
        rw [ej]
        by_cases ha : A ⟨r.val - 4 * k, by omega⟩ j = 1
        · right; right; exact ⟨⟨by omega, ha⟩, by simp [ha]⟩
        · left; simp [ha]
  have h1c : cnt (fun r => A r j) {1} = 1 :=
    F3 hA hk ⟨c.val / 5, by omega⟩ (by simp; omega) j (by simp [j]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_add _ (fun i => A i j) {1, 2} {1}
      {⟨4 * (c.val / 5) + 1, by omega⟩, ⟨4 * (c.val / 5) + 3, by omega⟩}
      (fun i => ⟨4 * k + i.val, by omega⟩) ?_)
      (by have := Finset.card_le_two (a := (⟨4 * (c.val / 5) + 1, by omega⟩ : Fin (4 * k + n)))
            (b := ⟨4 * (c.val / 5) + 3, by omega⟩); omega)
    intro r hr
    rcases hv r with h | ⟨he, _⟩ | ⟨⟨h1, ha⟩, _⟩
    · rw [h] at hr; norm_num at hr
    · left; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · right; exact ⟨⟨r.val - 4 * k, by omega⟩, by simp [ha], Fin.ext (by simp; omega)⟩
  · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
    intro r hr
    rcases hv r with h | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hr <;> norm_num at hr

omit hA in
lemma colP34 (c : Fin (5 * k + (m - 2 * k))) (hc : c.val < 5 * k) (h34 : 3 ≤ c.val % 5) :
    Stage2Col (fun r => Dual.simA k A r c) := by
  have hkm : 2 * k ≤ m := hk.2.1
  have hv : ∀ r : Fin (4 * k + n), Dual.simA k A r c = 0 ∨
      ((r.val = 4 * (c.val / 5) + 2 * (c.val % 5 - 3) ∨
        r.val = 4 * (c.val / 5) + 2 * (c.val % 5 - 3) + 1) ∧ Dual.simA k A r c = 1) := by
    intro r
    by_cases hr : r.val < 4 * k
    · rw [DE1 r c hr]
      by_cases he : c.val / 5 = r.val / 4
      · rw [if_pos ⟨hc, he⟩, if_neg (by omega)]
        by_cases h3 : c.val % 5 = 3
        · rw [if_pos h3]
          by_cases hq : r.val % 4 < 2
          · right; exact ⟨by omega, by rw [if_pos hq]⟩
          · left; rw [if_neg hq]
        · rw [if_neg h3]
          by_cases hq : 2 ≤ r.val % 4
          · right; exact ⟨by omega, by rw [if_pos hq]⟩
          · left; rw [if_neg hq]
      · left; rw [if_neg (by tauto)]
    · left; rw [DE2 r c (by omega) hc hkm, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro r; rcases hv r with h | ⟨_, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_card _ _ {⟨4 * (c.val / 5) + 2 * (c.val % 5 - 3), by omega⟩,
      ⟨4 * (c.val / 5) + 2 * (c.val % 5 - 3) + 1, by omega⟩} ?_)
      (le_trans Finset.card_le_two (by norm_num))
    intro r hr
    rcases hv r with h | ⟨he, _⟩
    · rw [h] at hr; norm_num at hr
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
    intro r hr
    rcases hv r with h | ⟨_, h⟩ <;> rw [h] at hr <;> norm_num at hr


omit hA in
lemma rowTop (r : Fin (4 * k + n)) (hr : r.val < 4 * k) :
    Stage3Row (Dual.simA k A r) := by
  have hkm : 2 * k ≤ m := hk.2.1
  have hv : ∀ c : Fin (5 * k + (m - 2 * k)), Dual.simA k A r c = 0 ∨
      ((c.val = 5 * (r.val / 4) + r.val % 2 ∨ c.val = 5 * (r.val / 4) + 2 * (r.val % 2) ∨
        c.val = 5 * (r.val / 4) + 3 + (r.val % 4) / 2) ∧ Dual.simA k A r c = 1) := by
    intro c
    rw [DE1 r c hr]
    by_cases he : c.val < 5 * k ∧ c.val / 5 = r.val / 4
    · rw [if_pos he]
      by_cases hp : c.val % 5 < 3
      · rw [if_pos hp]
        rcases Nat.mod_two_eq_zero_or_one r.val with ha | ha
        · by_cases h0 : c.val % 5 = 0
          · right; exact ⟨by omega, by simp [Dual.S, ha, h0]⟩
          · left; simp [Dual.S, ha, h0]
        · by_cases h0 : c.val % 5 = 0
          · left; simp [Dual.S, ha, h0]
          · right; exact ⟨by omega, by simp [Dual.S, ha, h0]⟩
      · rw [if_neg hp]
        by_cases h3 : c.val % 5 = 3
        · rw [if_pos h3]
          by_cases hq : r.val % 4 < 2
          · right; exact ⟨by omega, by rw [if_pos hq]⟩
          · left; rw [if_neg hq]
        · rw [if_neg h3]
          by_cases hq : 2 ≤ r.val % 4
          · right; exact ⟨by omega, by rw [if_pos hq]⟩
          · left; rw [if_neg hq]
    · left; rw [if_neg he]
  left
  refine ⟨?_, ?_⟩
  · intro c; rcases hv c with h | ⟨_, h⟩ <;> simp [h]
  · refine le_trans (cnt_le_card _ _ {⟨5 * (r.val / 4) + r.val % 2, by omega⟩,
      ⟨5 * (r.val / 4) + 2 * (r.val % 2), by omega⟩,
      ⟨5 * (r.val / 4) + 3 + (r.val % 4) / 2, by omega⟩} ?_) Finset.card_le_three
    intro c hc
    rcases hv c with h | ⟨he, _⟩
    · rw [h] at hc; norm_num at hc
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

lemma rowLow (r : Fin (4 * k + n)) (hr : 4 * k ≤ r.val) (hr' : r.val - 4 * k < k) :
    Stage3Row (Dual.simA k A r) := by
  have hkm : 2 * k ≤ m := hk.2.1
  let i : Fin n := ⟨r.val - 4 * k, by omega⟩
  have hF := F1 hA hk i hr'
  have hv : ∀ c : Fin (5 * k + (m - 2 * k)), (c.val = 5 * (r.val - 4 * k) ∧ Dual.simA k A r c = 2) ∨
      (c.val ≠ 5 * (r.val - 4 * k) ∧ Dual.simA k A r c = 0) := by
    intro c
    by_cases hc : c.val < 5 * k
    · rw [DE2 r c hr hc hkm]
      have e1 := hF ⟨2 * (c.val / 5), by omega⟩
      have e2 := hF ⟨2 * (c.val / 5) + 1, by omega⟩
      simp only [i, Fin.val_mk] at e1 e2
      by_cases h0 : c.val % 5 = 0
      · rw [if_pos h0, e1]
        by_cases hci : c.val / 5 = r.val - 4 * k
        · left; refine ⟨by omega, ?_⟩
          rw [if_pos (show 2 * (c.val / 5) = 2 * (r.val - 4 * k) ∨
            2 * (c.val / 5) = 2 * (r.val - 4 * k) + 1 by omega)]; norm_num
        · right; refine ⟨by omega, ?_⟩
          rw [if_neg (show ¬ (2 * (c.val / 5) = 2 * (r.val - 4 * k) ∨
            2 * (c.val / 5) = 2 * (r.val - 4 * k) + 1) by omega)]; norm_num
      · right; refine ⟨by omega, ?_⟩
        rw [if_neg h0, e1, e2]
        split_ifs <;> norm_num at *
    · right; refine ⟨by omega, ?_⟩
      rw [DE3 r c hr (by omega) hkm, hF]
      rw [if_neg (by simp only [i, Fin.val_mk]; omega)]
  right
  refine ⟨?_, ?_, ?_⟩
  · intro c; rcases hv c with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  · apply cnt_one_of _ _ ⟨5 * (r.val - 4 * k), by omega⟩
    intro c
    constructor
    · intro hc
      rcases hv c with ⟨he, _⟩ | ⟨_, h⟩
      · exact Fin.ext he
      · rw [h] at hc; norm_num at hc
    · rintro rfl
      rcases hv ⟨5 * (r.val - 4 * k), by omega⟩ with ⟨_, h⟩ | ⟨he, _⟩
      · simp [h]
      · simp at he
  · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
    intro c hc
    rcases hv c with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] at hc <;> norm_num at hc

lemma rowHigh (r : Fin (4 * k + n)) (hr : 4 * k ≤ r.val) (hr' : k ≤ r.val - 4 * k) :
    Stage3Row (Dual.simA k A r) := by
  have hkm : 2 * k ≤ m := hk.2.1
  let i : Fin n := ⟨r.val - 4 * k, by omega⟩
  have hF4 : ∀ j : Fin m, A i j = 2 → 2 * k ≤ j.val := F4 hA hk i hr'
  have hv : ∀ c : Fin (5 * k + (m - 2 * k)), Dual.simA k A r c = 0 ∨
      ((∃ h : c.val < 5 * k, c.val % 5 = 1 ∧ A i ⟨2 * (c.val / 5), by omega⟩ = 1) ∧
        Dual.simA k A r c = 1) ∨
      ((∃ h : c.val < 5 * k, c.val % 5 = 2 ∧ A i ⟨2 * (c.val / 5) + 1, by omega⟩ = 1) ∧
        Dual.simA k A r c = 1) ∨
      ((∃ h : 5 * k ≤ c.val, A i ⟨2 * k + (c.val - 5 * k), by omega⟩ = 1) ∧ Dual.simA k A r c = 1) ∨
      ((∃ h : 5 * k ≤ c.val, A i ⟨2 * k + (c.val - 5 * k), by omega⟩ = 2) ∧ Dual.simA k A r c = 2) := by
    intro c
    by_cases hc : c.val < 5 * k
    · rw [DE2 r c hr hc hkm]
      by_cases h0 : c.val % 5 = 0
      · left; rw [if_pos h0]
        have : A i ⟨2 * (c.val / 5), by omega⟩ ≠ 2 := fun h => by
          have := hF4 _ h; simp at this; omega
        simp only [i] at this; rw [if_neg this]
      · rw [if_neg h0]
        by_cases h1 : c.val % 5 = 1
        · rw [if_pos h1]
          by_cases ha : A i ⟨2 * (c.val / 5), by omega⟩ = 1
          · right; left; exact ⟨⟨hc, h1, ha⟩, by simp only [i] at ha; rw [if_pos ha]⟩
          · left; simp only [i] at ha; rw [if_neg ha]
        · rw [if_neg h1]
          by_cases h2 : c.val % 5 = 2
          · rw [if_pos h2]
            by_cases ha : A i ⟨2 * (c.val / 5) + 1, by omega⟩ = 1
            · right; right; left; exact ⟨⟨hc, h2, ha⟩, by simp only [i] at ha; rw [if_pos ha]⟩
            · left; simp only [i] at ha; rw [if_neg ha]
          · left; rw [if_neg h2]
    · rw [DE3 r c hr (by omega) hkm]
      obtain ⟨h012, _, _⟩ := hA.1 ⟨2 * k + (c.val - 5 * k), by omega⟩
      rcases h012 i with h | h | h
      · left; exact h
      · right; right; right; left; exact ⟨⟨by omega, h⟩, h⟩
      · right; right; right; right; exact ⟨⟨by omega, h⟩, h⟩
  let g : Fin (5 * k + (m - 2 * k)) → Fin m := fun c =>
    if hc : c.val < 5 * k then
      (if c.val % 5 = 2 then ⟨2 * (c.val / 5) + 1, by omega⟩ else ⟨2 * (c.val / 5), by omega⟩)
    else ⟨2 * k + (c.val - 5 * k), by omega⟩
  have hone : cnt (Dual.simA k A r) {1} ≤ cnt (A i) {1} := by
    refine cnt_le_map _ (A i) {1} {1} g ?_ ?_
    · intro c hc
      rcases hv c with h | ⟨⟨hc3, h1, ha⟩, _⟩ | ⟨⟨hc3, h2, ha⟩, _⟩ | ⟨⟨hc3, ha⟩, _⟩ | ⟨_, h⟩
      · rw [h] at hc; norm_num at hc
      · simp [g, hc3, h1, ha]
      · simp [g, hc3, h2, ha]
      · simp [g, show ¬ c.val < 5 * k by omega, ha]
      · rw [h] at hc; norm_num at hc
    · intro c c' hc hc' e
      have key : ∀ d : Fin (5 * k + (m - 2 * k)), Dual.simA k A r d ∈ ({1} : Set ℝ) →
          (d.val < 5 * k ∧ d.val % 5 = 1) ∨ (d.val < 5 * k ∧ d.val % 5 = 2) ∨ (5 * k ≤ d.val) := by
        intro d hd
        rcases hv d with h | ⟨⟨a1, a2, _⟩, _⟩ | ⟨⟨a1, a2, _⟩, _⟩ | ⟨⟨a1, _⟩, _⟩ | ⟨_, h⟩
        · rw [h] at hd; norm_num at hd
        · left; exact ⟨a1, a2⟩
        · right; left; exact ⟨a1, a2⟩
        · right; right; exact a1
        · rw [h] at hd; norm_num at hd
      have ev := congrArg Fin.val e
      rcases key c hc with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1 <;>
        rcases key c' hc' with ⟨b1, b2⟩ | ⟨b1, b2⟩ | b1
      all_goals simp only [g, dif_pos, dif_neg, a1, b1, not_lt.mpr, not_false_eq_true] at ev
      all_goals (try simp only [a2, if_true, if_false, show (1 : ℕ) ≠ 2 by norm_num] at ev)
      all_goals (try simp only [b2, if_true, if_false, show (1 : ℕ) ≠ 2 by norm_num] at ev)
      all_goals first
        | exact Fin.ext (by omega)
        | (exfalso; omega)
        | exact Fin.ext (by simp at ev; omega)
        | (exfalso; simp at ev; omega)
  have hrow : ¬ cnt (A i) {2} = 2 := fun h => by
    have := (hk.2.2.1 i).mpr h; simp [i] at this; omega
  rcases hA.2.1 i with h3 | ⟨_, h2⟩
  · rcases h3 with ⟨h01, h1⟩ | ⟨h012, h2, h1⟩
    · left
      refine ⟨?_, le_trans hone h1⟩
      intro c
      rcases hv c with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨⟨_, ha⟩, _⟩
      · left; exact h
      · right; exact h
      · right; exact h
      · right; exact h
      · rcases h01 ⟨2 * k + (c.val - 5 * k), by omega⟩ with h | h <;> rw [ha] at h <;> norm_num at h
    · right
      let f : Fin m → Fin (5 * k + (m - 2 * k)) := fun j =>
        if hj : 2 * k ≤ j.val then ⟨5 * k + (j.val - 2 * k), by omega⟩ else ⟨5 * (j.val / 2), by omega⟩
      refine ⟨?_, ?_, le_trans hone h1⟩
      · intro c
        rcases hv c with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      · refine (cnt_eq_of_bij _ (A i) {2} {2} f ?_ ?_ ?_).trans h2
        · intro j hj
          have hj2 := hF4 j (by simpa using hj)
          simp only [f, dif_pos hj2, Set.mem_singleton_iff]
          rw [DE3 r _ hr (by simp) hkm]
          have e : (⟨2 * k + (5 * k + (j.val - 2 * k) - 5 * k), by omega⟩ : Fin m) = j :=
            Fin.ext (by simp; omega)
          simp only [Fin.val_mk] at e ⊢
          rw [e]; simpa using hj
        · intro j j' hj hj' e
          have := hF4 j (by simpa using hj); have := hF4 j' (by simpa using hj')
          simp only [f, dif_pos (hF4 j (by simpa using hj)), dif_pos (hF4 j' (by simpa using hj'))] at e
          exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)
        · intro c hc
          rcases hv c with h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨⟨hc5, ha⟩, _⟩
          · rw [h] at hc; norm_num at hc
          · rw [h] at hc; norm_num at hc
          · rw [h] at hc; norm_num at hc
          · rw [h] at hc; norm_num at hc
          · refine ⟨⟨2 * k + (c.val - 5 * k), by omega⟩, by simpa using ha, ?_⟩
            simp only [f, dif_pos (show 2 * k ≤ 2 * k + (c.val - 5 * k) by omega)]
            exact Fin.ext (by simp; omega)
  · exact absurd h2 hrow

end SparseWinLose.L8

open SparseWinLose in
theorem solution (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (hAB : IsStage2Game A B)
    (hk : Dual.TwoTwosFirst k A) :
    Stage3Side (Dual.simA k A) := by
  refine ⟨fun c => ?_, fun r => ?_⟩
  · by_cases hc : c.val < 5 * k
    · have : c.val % 5 = 0 ∨ c.val % 5 = 1 ∨ c.val % 5 = 2 ∨ 3 ≤ c.val % 5 := by omega
      rcases this with h | h | h | h
      · exact SparseWinLose.L8.colP0 hAB.1 hk c hc h
      · exact SparseWinLose.L8.colP12 hAB.1 hk c hc (Or.inl h)
      · exact SparseWinLose.L8.colP12 hAB.1 hk c hc (Or.inr h)
      · exact SparseWinLose.L8.colP34 hk c hc h
    · exact SparseWinLose.L8.colCopy hAB.1 hk c (by omega)
  · by_cases hr : r.val < 4 * k
    · exact SparseWinLose.L8.rowTop hk r hr
    · by_cases hr' : r.val - 4 * k < k
      · exact SparseWinLose.L8.rowLow hAB.1 hk r (by omega) hr'
      · exact SparseWinLose.L8.rowHigh hAB.1 hk r (by omega) (by omega)
