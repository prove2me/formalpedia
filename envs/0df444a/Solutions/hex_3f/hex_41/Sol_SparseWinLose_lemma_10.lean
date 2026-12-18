-- Prove2me | solution 1 for SparseWinLose.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:19:59.560436+00:00
-- url     : https://prove2.me/submissions/c38661b0-491b-4c1f-85a1-d2d260f7e243

import Mathlib
import Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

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

namespace SparseWinLose.CntT

lemma cnt_le_add_map {N M : ℕ} (v : Fin N → ℝ) (w : Fin M → ℝ) (S S' : Set ℝ) (T : Finset (Fin N))
    (g : Fin N → Fin M) (hg : ∀ c, v c ∈ S → c ∉ T → w (g c) ∈ S')
    (hinj : ∀ c c', v c ∈ S → c ∉ T → v c' ∈ S → c' ∉ T → g c = g c' → c = c') :
    cnt v S ≤ T.card + cnt w S' := by
  classical
  unfold cnt
  have hsplit : Finset.univ.filter (fun i => v i ∈ S) ⊆
      T ∪ (Finset.univ.filter (fun i => v i ∈ S ∧ i ∉ T)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hT : c ∈ T
    · exact Finset.mem_union_left _ hT
    · exact Finset.mem_union_right _ (by simp [hc, hT])
  refine le_trans (Finset.card_le_card hsplit) (le_trans (Finset.card_union_le _ _) ?_)
  gcongr
  rw [← Finset.card_image_of_injOn (f := g) (fun c hc c' hc' e => by
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hc hc'
    exact hinj c c' hc.1 hc.2 hc'.1 hc'.2 e)]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨c, ⟨hc, hcT⟩, rfl⟩ := hx
  simpa using hg c hc hcT

lemma cnt_pair {N : ℕ} (v : Fin N → ℝ) (a b : ℝ) (hab : a ≠ b) :
    cnt v {a, b} = cnt v {a} + cnt v {b} := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext i; simp [or_comm]
  · rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at h1 h2
    exact hab (h1.symm.trans h2)

end SparseWinLose.CntT

namespace SparseWinLose.L10
open SparseWinLose SparseWinLose.CntT

variable {n m : ℕ} (A : Fin n → Fin m → ℝ)

/-- rank of row `i` among the `1`s of column `j` -/
noncomputable def tc (j i : ℕ) : ℕ :=
  open Classical in ((Finset.range i).filter (fun r' => getE A r' j = 1)).card

lemma tc_lt (j i i' : ℕ) (hii : i < i') (h1 : getE A i j = 1) : tc A j i < tc A j i' := by
  classical
  unfold tc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, by simp [hii, h1], by simp⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩

lemma tc_le_cnt (j : Fin m) (N : ℕ) (hN : N ≤ n) :
    tc A j N ≤ cnt (fun r => A r j) {1} := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have : N = 0 := by omega
    subst this; simp [tc]
  unfold tc cnt
  rw [← Finset.card_image_of_injOn (s := (Finset.range N).filter (fun r' => getE A r' j = 1))
    (f := fun r' => if h : r' < n then (⟨r', h⟩ : Fin n) else ⟨0, by omega⟩)]
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨r', ⟨hr', h1⟩, rfl⟩ := hx
    simp only [getE] at h1
    rw [dif_pos ⟨by omega, j.isLt⟩] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos (show r' < n by omega)]
    exact h1
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at ha hb
    simp only [dif_pos (show a < n by omega), dif_pos (show b < n by omega)] at e
    exact congrArg Fin.val e

lemma tc_lt_cnt (j : Fin m) (i : Fin n) (h1 : A i j = 1) :
    tc A j i.val < cnt (fun r => A r j) {1} := by
  have h1' : getE A i.val j.val = 1 := by
    simp only [getE]; rw [dif_pos ⟨i.isLt, j.isLt⟩]; exact h1
  have := tc_lt A j.val i.val (i.val + 1) (by omega) h1'
  have := tc_le_cnt A j (i.val + 1) (by omega)
  omega

/-- the number of `1`s of column `j` whose rank satisfies `P` -/
lemma rank_count (j : Fin m) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin n => A i j = 1 ∧ P (tc A j i.val))).card ≤
      ((Finset.range (cnt (fun r => A r j) {1})).filter P).card := by
  classical
  rw [← Finset.card_image_of_injOn (f := fun i : Fin n => tc A j i.val)]
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, ⟨h1, hp⟩, rfl⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨tc_lt_cnt A j i h1, hp⟩
  · intro a ha b hb e
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
    simp only at e
    have ha' : getE A a.val j.val = 1 := by
      simp only [getE]; rw [dif_pos ⟨a.isLt, j.isLt⟩]; exact ha.1
    have hb' : getE A b.val j.val = 1 := by
      simp only [getE]; rw [dif_pos ⟨b.isLt, j.isLt⟩]; exact hb.1
    rcases lt_trichotomy a.val b.val with h | h | h
    · have := tc_lt A j.val a.val b.val h ha'; omega
    · exact Fin.ext h
    · have := tc_lt A j.val b.val a.val h hb'; omega

lemma range_lt2 (c : ℕ) : ((Finset.range c).filter (fun x => x < 2)).card ≤ 2 := by
  calc _ ≤ (Finset.range 2).card := Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact hx.2)
    _ = 2 := by simp

lemma range_eq2 (c : ℕ) : ((Finset.range c).filter (fun x => x = 2)).card ≤ 1 := by
  calc _ ≤ ({2} : Finset ℕ).card := Finset.card_le_card (by
          intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; simp [hx.2])
    _ = 1 := by simp

lemma range_ge3 (c : ℕ) : ((Finset.range c).filter (fun x => 3 ≤ x)).card ≤ c - 3 := by
  have : (Finset.range c).filter (fun x => 3 ≤ x) = Finset.Ico 3 c := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this]; simp

lemma enc_one (r j p : ℕ) :
    TypeTwo.enc A r j p = 1 ↔ (getE A r j = 2 ∧ (p = 1 ∨ p = 2)) ∨
      (getE A r j = 1 ∧ p = (if tc A j r < 2 then 0 else if tc A j r = 2 then 1 else 2)) := by
  unfold TypeTwo.enc tc
  by_cases h2 : getE A r j = 2
  · simp only [h2, if_true, true_and]
    have : ¬ ((2 : ℝ) = 1) := by norm_num
    simp only [this, false_and, or_false]
    split_ifs <;> simp_all
  · simp only [h2, if_false, false_and, false_or]
    by_cases h1 : getE A r j = 1
    · simp only [h1, if_true, true_and]
      split_ifs <;> simp_all
    · simp only [h1, if_false, false_and]; norm_num


variable {A} {k : ℕ}

lemma getE_eq (i : Fin n) (j : ℕ) (hj : j < m) : getE A i.val j = A i ⟨j, hj⟩ := by
  simp only [getE]; rw [dif_pos ⟨i.isLt, hj⟩]

/-- number of rows whose encoding has a `1` at block position `p` of column `j < k` -/
lemma enc_col (hA : Stage3Side A) (hk : TypeTwo.NonSimpleFirst k A) (j : Fin m) (hj : j.val < k)
    (p : ℕ) (hp : p < 3) :
    cnt (fun i : Fin n => TypeTwo.enc A i.val j.val p) {1} ≤ 2 := by
  classical
  obtain ⟨hvals, h12, h2⟩ := hA.1 j
  have hsplit : cnt (fun r => A r j) {1, 2} = cnt (fun r => A r j) {1} + cnt (fun r => A r j) {2} :=
    cnt_pair _ 1 2 (by norm_num)
  have key : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∀ i : Fin n, TypeTwo.enc A i.val j.val p = 1 → A i j = 2 ∨ (A i j = 1 ∧ P (tc A j i.val))) →
      cnt (fun i : Fin n => TypeTwo.enc A i.val j.val p) {1} ≤
        cnt (fun r => A r j) {2} + ((Finset.range (cnt (fun r => A r j) {1})).filter P).card := by
    intro P _ hP
    have hA2 : (Finset.univ.filter (fun i : Fin n => A i j = 2)).card ≤ cnt (fun r => A r j) {2} := by
      unfold cnt
      exact Finset.card_le_card (fun i hi => by simpa using hi)
    calc cnt (fun i : Fin n => TypeTwo.enc A i.val j.val p) {1}
        ≤ (Finset.univ.filter (fun i : Fin n => A i j = 2) ∪
            Finset.univ.filter (fun i : Fin n => A i j = 1 ∧ P (tc A j i.val))).card := by
          apply cnt_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact hP i hi
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := add_le_add hA2 (rank_count A j P)
  have encP : ∀ i : Fin n, TypeTwo.enc A i.val j.val p = 1 → A i j = 2 ∨
      (A i j = 1 ∧ p = (if tc A j i.val < 2 then 0 else if tc A j i.val = 2 then 1 else 2)) := by
    intro i hi
    rw [enc_one, getE_eq i j.val j.isLt] at hi
    rcases hi with ⟨h, _⟩ | h
    · left; exact h
    · right; exact h
  have hp3 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp3 with rfl | rfl | rfl
  · -- p = 0: only the first two 1s
    have h := key (fun x => x < 2) (by
      intro i hi
      rcases encP i hi with h | ⟨h1, hpos⟩
      · rw [enc_one, getE_eq i j.val j.isLt] at hi
        rcases hi with ⟨_, hp⟩ | ⟨h1', _⟩
        · omega
        · rw [h] at h1'; norm_num at h1'
      · right; refine ⟨h1, ?_⟩; split_ifs at hpos with ha <;> omega)
    have := range_lt2 (cnt (fun r => A r j) {1})
    -- here A = 2 is impossible, so drop that term
    have h2' : ∀ i : Fin n, TypeTwo.enc A i.val j.val 0 = 1 → A i j = 1 ∧ tc A j i.val < 2 := by
      intro i hi
      rw [enc_one, getE_eq i j.val j.isLt] at hi
      rcases hi with ⟨_, hp⟩ | ⟨h1, hpos⟩
      · omega
      · refine ⟨h1, ?_⟩; split_ifs at hpos with ha <;> omega
    calc cnt (fun i : Fin n => TypeTwo.enc A i.val j.val 0) {1}
        ≤ (Finset.univ.filter (fun i : Fin n => A i j = 1 ∧ tc A j i.val < 2)).card := by
          unfold cnt
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hi ⊢
          exact h2' i hi
      _ ≤ _ := rank_count A j (fun x => x < 2)
      _ ≤ 2 := range_lt2 _
  · have h := key (fun x => x = 2) (by
      intro i hi
      rcases encP i hi with h | ⟨h1, hpos⟩
      · left; exact h
      · right; refine ⟨h1, ?_⟩; split_ifs at hpos with ha hb <;> omega)
    have := range_eq2 (cnt (fun r => A r j) {1})
    omega
  · have h := key (fun x => 3 ≤ x) (by
      intro i hi
      rcases encP i hi with h | ⟨h1, hpos⟩
      · left; exact h
      · right; refine ⟨h1, ?_⟩; split_ifs at hpos with ha hb <;> omega)
    have := range_ge3 (cnt (fun r => A r j) {1})
    -- either the column has its 2, or it has four 1s
    have hns : ¬ TypeTwo.IsSimpleCol (fun r => A r j) := (hk.2 j).mp hj
    by_cases hz : cnt (fun r => A r j) {2} = 0
    · have h01 : ∀ i, A i j = 0 ∨ A i j = 1 := by
        intro i
        have hvi : A i j = 0 ∨ A i j = 1 ∨ A i j = 2 := by simpa using hvals i
        rcases hvi with h | h | h
        · left; exact h
        · right; exact h
        · exfalso
          have : 0 < cnt (fun r => A r j) {2} := by
            unfold cnt; exact Finset.card_pos.mpr ⟨i, by simp [h]⟩
          omega
      have : 3 < cnt (fun r => A r j) {1} := by
        by_contra hc
        exact hns ⟨h01, by omega⟩
      omega
    · omega


lemma TE1 (r : Fin (3 * k + n)) (c : Fin (4 * k + (m - k))) (hr : r.val < 3 * k) :
    TypeTwo.simA k A r c = if c.val < 4 * k ∧ c.val / 4 = r.val / 3 then
      (if c.val % 4 = 3 then 1 else TypeTwo.S (r.val % 3) (c.val % 4)) else 0 := by
  simp only [TypeTwo.simA, if_pos hr]

lemma TE2 (r : Fin (3 * k + n)) (c : Fin (4 * k + (m - k))) (hr : 3 * k ≤ r.val)
    (hc : c.val < 4 * k) :
    TypeTwo.simA k A r c = if c.val % 4 = 3 then 0 else
      TypeTwo.enc A (r.val - 3 * k) (c.val / 4) (c.val % 4) := by
  simp only [TypeTwo.simA, if_neg (show ¬ r.val < 3 * k by omega), if_pos hc]

lemma TE3 (r : Fin (3 * k + n)) (c : Fin (4 * k + (m - k))) (hr : 3 * k ≤ r.val)
    (hc : 4 * k ≤ c.val) (hkm : k ≤ m) :
    TypeTwo.simA k A r c = A ⟨r.val - 3 * k, by omega⟩ ⟨k + (c.val - 4 * k), by omega⟩ := by
  simp only [TypeTwo.simA, if_neg (show ¬ r.val < 3 * k by omega),
    if_neg (show ¬ c.val < 4 * k by omega), getE]
  rw [dif_pos ⟨by omega, by omega⟩]

lemma simple_of_ge (hk : TypeTwo.NonSimpleFirst k A) (j : Fin m) (hj : k ≤ j.val) :
    TypeTwo.IsSimpleCol (fun r => A r j) := by
  by_contra h
  have := (hk.2 j).mpr h
  omega

lemma col_bound (hA : Stage3Side A) (hk : TypeTwo.NonSimpleFirst k A) (c : Fin (4 * k + (m - k))) :
    cnt (fun r => TypeTwo.simA k A r c) {1} ≤ 3 := by
  have hkm : k ≤ m := hk.1
  by_cases hc : c.val < 4 * k
  · by_cases h3 : c.val % 4 = 3
    · refine le_trans (cnt_le_card _ _ {⟨3 * (c.val / 4), by omega⟩, ⟨3 * (c.val / 4) + 1, by omega⟩,
        ⟨3 * (c.val / 4) + 2, by omega⟩} ?_) Finset.card_le_three
      intro r hr
      simp only [Set.mem_singleton_iff] at hr
      by_cases hr3 : r.val < 3 * k
      · rw [TE1 r c hr3] at hr
        by_cases he : c.val < 4 * k ∧ c.val / 4 = r.val / 3
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        · rw [if_neg he] at hr; norm_num at hr
      · rw [TE2 r c (by omega) hc, if_pos h3] at hr; norm_num at hr
    · let j : Fin m := ⟨c.val / 4, by omega⟩
      have hb := enc_col hA hk j (by simp [j]; omega) (c.val % 4) (by omega)
      refine le_trans (cnt_le_add _ (fun i : Fin n => TypeTwo.enc A i.val j.val (c.val % 4)) {1} {1}
        {⟨3 * (c.val / 4) + c.val % 4, by omega⟩} (fun i => ⟨3 * k + i.val, by omega⟩) ?_)
        (by simp; omega)
      intro r hr
      simp only [Set.mem_singleton_iff] at hr
      by_cases hr3 : r.val < 3 * k
      · left
        rw [TE1 r c hr3] at hr
        by_cases he : c.val < 4 * k ∧ c.val / 4 = r.val / 3
        · rw [if_pos he, if_neg h3] at hr
          simp only [TypeTwo.S] at hr
          split_ifs at hr with hs
          · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
          · norm_num at hr
        · rw [if_neg he] at hr; norm_num at hr
      · right
        rw [TE2 r c (by omega) hc, if_neg h3] at hr
        exact ⟨⟨r.val - 3 * k, by omega⟩, by simpa [j] using hr, Fin.ext (by simp; omega)⟩
  · let j : Fin m := ⟨k + (c.val - 4 * k), by omega⟩
    obtain ⟨h01, h3⟩ := simple_of_ge hk j (by simp [j])
    rcases Nat.eq_zero_or_pos n with hn | hn
    · refine le_trans (le_of_eq (cnt_eq_zero _ _ ?_)) (by omega)
      intro r hr
      simp only [Set.mem_singleton_iff] at hr
      by_cases hr3 : r.val < 3 * k
      · rw [TE1 r c hr3, if_neg (by omega)] at hr; norm_num at hr
      · omega
    refine le_trans (cnt_le_map _ (fun r => A r j) {1} {1} (fun r => ⟨r.val - 3 * k, by omega⟩) ?_ ?_) h3
    · intro r hr
      simp only [Set.mem_singleton_iff] at hr ⊢
      by_cases hr3 : r.val < 3 * k
      · rw [TE1 r c hr3, if_neg (by omega)] at hr; norm_num at hr
      · rw [TE3 r c (by omega) (by omega) hkm] at hr; exact hr
    · intro r r' hr hr' e
      simp only [Set.mem_singleton_iff] at hr hr'
      have g1 : 3 * k ≤ r.val := by
        by_contra hr3; rw [TE1 r c (by omega), if_neg (by omega)] at hr; norm_num at hr
      have g2 : 3 * k ≤ r'.val := by
        by_contra hr3; rw [TE1 r' c (by omega), if_neg (by omega)] at hr'; norm_num at hr'
      have := congrArg Fin.val e; simp at this
      exact Fin.ext (by omega)


lemma row_bound (hA : Stage3Side A) (hk : TypeTwo.NonSimpleFirst k A) (r : Fin (3 * k + n)) :
    cnt (TypeTwo.simA k A r) {1} ≤ 3 := by
  have hkm : k ≤ m := hk.1
  by_cases hr : r.val < 3 * k
  · refine le_trans (cnt_le_card _ _ {⟨4 * (r.val / 3) + r.val % 3, by omega⟩,
      ⟨4 * (r.val / 3) + 3, by omega⟩} ?_) (le_trans Finset.card_le_two (by norm_num))
    intro c hc
    simp only [Set.mem_singleton_iff] at hc
    rw [TE1 r c hr] at hc
    by_cases he : c.val < 4 * k ∧ c.val / 4 = r.val / 3
    · rw [if_pos he] at hc
      split_ifs at hc with h3
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
      · simp only [TypeTwo.S] at hc
        split_ifs at hc with hs
        · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        · norm_num at hc
    · rw [if_neg he] at hc; norm_num at hc
  · let i : Fin n := ⟨r.val - 3 * k, by omega⟩
    -- classification of the 1s of the row
    have hv : ∀ c : Fin (4 * k + (m - k)), TypeTwo.simA k A r c = 1 →
        (∃ hc : c.val < 4 * k, c.val % 4 < 3 ∧
          ((A i ⟨c.val / 4, by omega⟩ = 2 ∧ (c.val % 4 = 1 ∨ c.val % 4 = 2)) ∨
           (A i ⟨c.val / 4, by omega⟩ = 1 ∧ c.val % 4 = (if tc A (c.val / 4) i.val < 2 then 0
              else if tc A (c.val / 4) i.val = 2 then 1 else 2)))) ∨
        (∃ hc : 4 * k ≤ c.val, A i ⟨k + (c.val - 4 * k), by omega⟩ = 1) := by
      intro c hc1
      by_cases hc : c.val < 4 * k
      · left
        rw [TE2 r c (by omega) hc] at hc1
        split_ifs at hc1 with h3
        · norm_num at hc1
        · refine ⟨hc, by omega, ?_⟩
          rw [enc_one, getE_eq i (c.val / 4) (by omega)] at hc1
          exact hc1
      · right
        rw [TE3 r c (by omega) (by omega) hkm] at hc1
        exact ⟨by omega, hc1⟩
    let g : Fin (4 * k + (m - k)) → Fin m := fun c =>
      if hc : c.val < 4 * k then ⟨c.val / 4, by omega⟩ else ⟨k + (c.val - 4 * k), by omega⟩
    -- injectivity on positions whose column entry is 1
    have hinj1 : ∀ c c' : Fin (4 * k + (m - k)), TypeTwo.simA k A r c = 1 →
        TypeTwo.simA k A r c' = 1 → A i (g c) = 1 → A i (g c') = 1 → g c = g c' → c = c' := by
      intro c c' hc hc' ha ha' e
      have ev := congrArg Fin.val e
      rcases hv c hc with ⟨h1, hp1, ⟨hA2, _⟩ | ⟨_, hpos⟩⟩ | ⟨h1, _⟩ <;>
        rcases hv c' hc' with ⟨h2, hp2, ⟨hA2', _⟩ | ⟨_, hpos'⟩⟩ | ⟨h2, _⟩
      all_goals simp only [g, dif_pos, dif_neg, h1, h2, not_lt.mpr, not_false_eq_true] at ev ha ha'
      all_goals first
        | (exfalso; rw [hA2] at ha; norm_num at ha)
        | (exfalso; rw [hA2'] at ha'; norm_num at ha')
        | (exfalso; omega)
        | exact Fin.ext (by omega)
        | skip
      · have e4 : c.val / 4 = c'.val / 4 := ev
        rw [e4] at hpos
        exact Fin.ext (by omega)
    rcases hA.2 i with ⟨h01, h1⟩ | ⟨h012, h2, h1⟩
    · refine le_trans (cnt_le_add_map _ (A i) {1} {1} ∅ g ?_ ?_) (by simpa using h1)
      · intro c hc _
        simp only [Set.mem_singleton_iff] at hc ⊢
        rcases hv c hc with ⟨h1c, _, ⟨hA2, _⟩ | ⟨hA1, _⟩⟩ | ⟨h1c, hA1⟩
        · rcases h01 ⟨c.val / 4, by omega⟩ with h | h <;> rw [hA2] at h <;> norm_num at h
        · simp only [g, dif_pos h1c]; exact hA1
        · simp only [g, dif_neg (show ¬ c.val < 4 * k by omega)]; exact hA1
      · intro c c' hc _ hc' _ e
        simp only [Set.mem_singleton_iff] at hc hc'
        have ha : ∀ d, TypeTwo.simA k A r d = 1 → A i (g d) = 1 := by
          intro d hd
          rcases hv d hd with ⟨h1d, _, ⟨hA2, _⟩ | ⟨hA1, _⟩⟩ | ⟨h1d, hA1⟩
          · rcases h01 ⟨d.val / 4, by omega⟩ with h | h <;> rw [hA2] at h <;> norm_num at h
          · simp only [g, dif_pos h1d]; exact hA1
          · simp only [g, dif_neg (show ¬ d.val < 4 * k by omega)]; exact hA1
        exact hinj1 c c' hc hc' (ha c hc) (ha c' hc') e
    · obtain ⟨j0, hj0, hu⟩ := cnt_one_unique (A i) {2} h2
      have hj0' : A i j0 = 2 := by simpa using hj0
      have hj0k : j0.val < k := by
        by_contra hge
        obtain ⟨h01, _⟩ := simple_of_ge hk j0 (by omega)
        have h01i : A i j0 = 0 ∨ A i j0 = 1 := h01 i
        rcases h01i with h | h <;> rw [hj0'] at h <;> norm_num at h
      let T : Finset (Fin (4 * k + (m - k))) := {⟨4 * j0.val + 1, by omega⟩, ⟨4 * j0.val + 2, by omega⟩}
      have ha : ∀ d, TypeTwo.simA k A r d = 1 → d ∉ T → A i (g d) = 1 := by
        intro d hd hdT
        rcases hv d hd with ⟨h1d, hp, ⟨hA2, hp12⟩ | ⟨hA1, _⟩⟩ | ⟨h1d, hA1⟩
        · exfalso
          have := hu ⟨d.val / 4, by omega⟩ (by simp [hA2])
          have hv' := congrArg Fin.val this; simp at hv'
          apply hdT
          simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        · simp only [g, dif_pos h1d]; exact hA1
        · simp only [g, dif_neg (show ¬ d.val < 4 * k by omega)]; exact hA1
      refine le_trans (cnt_le_add_map _ (A i) {1} {1} T g ?_ ?_)
        (le_trans (add_le_add Finset.card_le_two h1) (by norm_num))
      · intro c hc hcT
        simp only [Set.mem_singleton_iff] at hc ⊢
        exact ha c hc hcT
      · intro c c' hc hcT hc' hcT' e
        simp only [Set.mem_singleton_iff] at hc hc'
        exact hinj1 c c' hc hc' (ha c hc hcT) (ha c' hc' hcT') e

end SparseWinLose.L10

open SparseWinLose in
theorem solution (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (hAB : IsStage3Game A B)
    (hk : TypeTwo.NonSimpleFirst k A) :
    (∀ r, cnt (TypeTwo.simA k A r) {1} ≤ 3) ∧
      ∀ c, cnt (fun r => TypeTwo.simA k A r c) {1} ≤ 3 :=
  ⟨fun r => SparseWinLose.L10.row_bound hAB.1 hk r, fun c => SparseWinLose.L10.col_bound hAB.1 hk c⟩
