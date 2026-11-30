-- Prove2me | solution 1 for CentralStrQ.lemma_9_12
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:34:58.805271+00:00
-- url     : https://prove2.me/submissions/36ef50ef-7d45-4a35-a971-83fe51137c60

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_a5.hex_c0.Def_CentralStrQ_SyncSet

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CSQ912
open CentralStrQ
section Lex
variable {α : Type} [LinearOrder α]
@[simp] theorem lcp_nil_left (Y : List α) : lcp [] Y = 0 := by cases Y <;> rfl
@[simp] theorem lcp_nil_right (X : List α) : lcp X [] = 0 := by cases X <;> rfl
theorem lcp_cons_cons (a b : α) (as bs : List α) :
    lcp (a :: as) (b :: bs) = if a = b then lcp as bs + 1 else 0 := rfl
theorem lcp_comm : ∀ (X Y : List α), lcp X Y = lcp Y X
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    simp only [lcp_cons_cons, lcp_comm as bs]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
theorem lcp_le_length_left : ∀ (X Y : List α), lcp X Y ≤ X.length
  | [], Y => by simp
  | a :: as, [] => by simp
  | a :: as, b :: bs => by
    rw [lcp_cons_cons]; split_ifs
    · have := lcp_le_length_left as bs; simp; omega
    · simp
theorem lcp_le_length_right (X Y : List α) : lcp X Y ≤ Y.length := by
  rw [lcp_comm]; exact lcp_le_length_left Y X
@[simp] theorem lcp_self : ∀ (X : List α), lcp X X = X.length
  | [] => by simp
  | a :: as => by simp [lcp_cons_cons, lcp_self as]
theorem le_lcp_iff : ∀ (X Y : List α) (k : ℕ),
    k ≤ lcp X Y ↔ k ≤ X.length ∧ k ≤ Y.length ∧ X.take k = Y.take k
  | [], Y, k => by simp; intro h; subst h; simp
  | a :: as, [], k => by simp; intro h; subst h; simp
  | a :: as, b :: bs, 0 => by simp
  | a :: as, b :: bs, k + 1 => by
    rw [lcp_cons_cons]
    by_cases h : a = b
    · subst h; simp [le_lcp_iff as bs k]
    · simp [h]
theorem take_lcp (X Y : List α) : X.take (lcp X Y) = Y.take (lcp X Y) :=
  ((le_lcp_iff X Y _).1 le_rfl).2.2
theorem lcp_eq_length_left_iff (X Y : List α) : lcp X Y = X.length ↔ X <+: Y := by
  constructor
  · intro h
    have := ((le_lcp_iff X Y X.length).1 (by omega))
    rw [List.take_length] at this
    rw [this.2.2]; exact List.take_prefix _ _
  · intro h
    apply le_antisymm (lcp_le_length_left X Y)
    rw [le_lcp_iff]
    refine ⟨le_rfl, h.length_le, ?_⟩
    obtain ⟨t, rfl⟩ := h; simp
theorem lcp_eq_length_right_iff (X Y : List α) : lcp X Y = Y.length ↔ Y <+: X := by
  rw [lcp_comm]; exact lcp_eq_length_left_iff Y X
theorem cons_le_cons' {a b : α} {as bs : List α} :
    a :: as ≤ b :: bs ↔ a < b ∨ a = b ∧ as ≤ bs := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, List.cons_lt_cons_iff]
  constructor
  · rintro ((h | ⟨rfl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Or.inl h⟩
    · cases h; exact Or.inr ⟨rfl, Or.inr rfl⟩
  · rintro (h | ⟨rfl, h | rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨rfl, h⟩)
    · exact Or.inr rfl
theorem nil_le' (X : List α) : ([] : List α) ≤ X := by
  cases X with
  | nil => exact le_rfl
  | cons a as => exact le_of_lt (List.nil_lt_cons a as)
theorem prefix_le : ∀ {X Y : List α}, X <+: Y → X ≤ Y
  | [], Y, _ => nil_le' Y
  | a :: as, [], h => absurd h.length_le (by simp)
  | a :: as, b :: bs, h => by
    rw [List.cons_prefix_cons] at h
    rw [cons_le_cons']; exact Or.inr ⟨h.1, prefix_le h.2⟩
theorem lcp_lt_length_right_of_lt {X Y : List α} (h : X < Y) : lcp X Y < Y.length := by
  rcases lt_or_eq_of_le (lcp_le_length_right X Y) with h' | h'
  · exact h'
  · exact absurd h (not_lt.2 (prefix_le ((lcp_eq_length_right_iff X Y).1 h')))
theorem lcp_triple : ∀ {X Y Z : List α}, X ≤ Y → Y ≤ Z → lcp X Z = min (lcp X Y) (lcp Y Z)
  | [], Y, Z, _, _ => by simp
  | a :: as, [], Z, h, _ => absurd h (not_le.2 (List.nil_lt_cons a as))
  | a :: as, b :: bs, [], _, h => absurd h (not_le.2 (List.nil_lt_cons b bs))
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rw [cons_le_cons'] at h1 h2
    simp only [lcp_cons_cons]
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rw [if_neg (ne_of_lt h1)]
      rcases h2 with h2 | ⟨rfl, _⟩
      · rw [if_neg (ne_of_lt (h1.trans h2))]; simp
      · rw [if_neg (ne_of_lt h1)]; simp
    · rcases h2 with h2 | ⟨rfl, h2⟩
      · rw [if_neg (ne_of_lt h2)]; simp [ne_of_lt h2]
      · simp [lcp_triple h1 h2]
theorem lcp_le_of_le_of_le {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp Y Z := by
  rw [lcp_triple h1 h2]; exact min_le_right _ _
theorem lcp_le_of_le_of_le' {X Y Z : List α} (h1 : X ≤ Y) (h2 : Y ≤ Z) : lcp X Z ≤ lcp X Y := by
  rw [lcp_triple h1 h2]; exact min_le_left _ _
end Lex
section SA
variable {α : Type} [LinearOrder α]
theorem suffix_length (T : List α) (j : ℕ) : (suffix T j).length = T.length - (j - 1) := by
  simp [suffix]
theorem suffix_cons (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) :
    suffix T j = T[j - 1]'(by omega) :: suffix T (j + 1) := by
  unfold suffix
  rw [List.drop_eq_getElem_cons (by omega)]
  congr 2; omega
theorem suffix_eq_nil (T : List α) {j : ℕ} (h : T.length < j) : suffix T j = [] := by
  unfold suffix; simp; omega
theorem suffix_ne_nil (T : List α) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ T.length) : suffix T j ≠ [] := by
  rw [suffix_cons T h1 h2]; simp
theorem suffix_inj {T : List α} {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length + 1) (hj : 1 ≤ j)
    (hj' : j ≤ T.length + 1) (h : suffix T i = suffix T j) : i = j := by
  have := congrArg List.length h; simp only [suffix_length] at this; omega
theorem LCE_def (T : List α) (i j : ℕ) : LCE T i j = lcp (suffix T i) (suffix T j) := rfl
theorem LCE_comm (T : List α) (i j : ℕ) : LCE T i j = LCE T j i := lcp_comm _ _
theorem LCE_cons (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ T.length) (hj : 1 ≤ j)
    (hj' : j ≤ T.length) :
    LCE T i j = if T[i - 1]'(by omega) = T[j - 1]'(by omega) then LCE T (i + 1) (j + 1) + 1
      else 0 := by
  rw [LCE_def, suffix_cons T hi hi', suffix_cons T hj hj', lcp_cons_cons]; rfl
theorem LCE_succ (T : List α) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : 1 ≤ LCE T i j) :
    LCE T (i + 1) (j + 1) = LCE T i j - 1 := by
  have hi' : i ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (by omega)] at h; simp at h
  have hj' : j ≤ T.length := by
    by_contra hc; rw [LCE_def, suffix_eq_nil T (j := j) (by omega)] at h; simp at h
  rw [LCE_cons T hi hi' hj hj'] at h ⊢
  split_ifs at h ⊢ <;> simp_all
theorem LCE_le (T : List α) (i j : ℕ) : LCE T i j ≤ T.length - (j - 1) := by
  rw [LCE_def, ← suffix_length]; exact lcp_le_length_right _ _
theorem rangeBeg_suffix (T : List α) (j : ℕ) :
    rangeBeg (suffix T j) T = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card :=
  rfl
theorem ISA_eq (T : List α) (j : ℕ) :
    ISA T j = 1 + ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card := rfl
theorem one_le_ISA (T : List α) (j : ℕ) : 1 ≤ ISA T j := by rw [ISA_eq]; omega
theorem ISA_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : ISA T j ≤ T.length := by
  rw [ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) ⊆
      (Finset.Icc 1 T.length).erase j := by
    intro p hp; simp only [Finset.mem_filter] at hp
    refine Finset.mem_erase.2 ⟨?_, hp.1⟩
    rintro rfl; exact lt_irrefl _ hp.2
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem hj] at h2; simp at h2 hj; omega
theorem ISA_mem (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    ISA T j ∈ Finset.Icc 1 T.length :=
  Finset.mem_Icc.2 ⟨one_le_ISA T j, ISA_le T hj⟩
theorem ISA_lt_ISA (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (h : suffix T i < suffix T j) : ISA T i < ISA T j := by
  rw [ISA_eq, ISA_eq]
  have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T i) ⊂
      ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, ?_⟩
      simp
    · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.trans h⟩
  have := Finset.card_lt_card this; omega
theorem ISA_lt_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i < ISA T j ↔ suffix T i < suffix T j := by
  refine ⟨fun h => ?_, ISA_lt_ISA T hi⟩
  rcases lt_trichotomy (suffix T i) (suffix T j) with h' | h' | h'
  · exact h'
  · simp at hi hj
    have := suffix_inj (by omega) (by omega) (by omega) (by omega) h'; subst this
    exact absurd h (lt_irrefl _)
  · exact absurd (ISA_lt_ISA T hj h') (by omega)
theorem ISA_le_iff (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) : ISA T i ≤ ISA T j ↔ suffix T i ≤ suffix T j := by
  rw [← not_lt, ← not_lt, ISA_lt_iff T hj hi]
theorem ISA_inj (T : List α) {i j : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T i = ISA T j) : i = j := by
  have h1 := (ISA_le_iff T hi hj).1 h.le
  have h2 := (ISA_le_iff T hj hi).1 h.ge
  simp at hi hj
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) (le_antisymm h1 h2)
theorem ISA_surj (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    ∃ j ∈ Finset.Icc 1 T.length, ISA T j = i := by
  have hsub : (Finset.Icc 1 T.length).image (ISA T) ⊆ Finset.Icc 1 T.length := by
    intro x hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx; exact ISA_mem T hj
  have hcard : ((Finset.Icc 1 T.length).image (ISA T)).card = (Finset.Icc 1 T.length).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => ISA_inj T ha hb h)
  have := Finset.eq_of_subset_of_card_le hsub hcard.ge
  rw [← this] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact ⟨j, hj, rfl⟩
theorem SA_spec (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length ∧ ISA T (SA T i) = i := by
  obtain ⟨j, hj, hji⟩ := ISA_surj T hi
  have hsome : ((List.range' 1 T.length).find? fun j => ISA T j == i).isSome := by
    rw [List.find?_isSome]
    refine ⟨j, ?_, by simp [hji]⟩
    simp [List.mem_range'] at hj ⊢; exact ⟨j - 1, by omega, by omega⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have h1 := List.find?_some hx
  have h2 := List.mem_of_find?_eq_some hx
  unfold SA; rw [hx]
  simp [List.mem_range'] at h1 h2 ⊢
  exact ⟨⟨by omega, by omega⟩, h1⟩
theorem SA_mem (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) :
    SA T i ∈ Finset.Icc 1 T.length := (SA_spec T hi).1
theorem ISA_SA (T : List α) {i : ℕ} (hi : i ∈ Finset.Icc 1 T.length) : ISA T (SA T i) = i :=
  (SA_spec T hi).2
theorem SA_ISA (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) : SA T (ISA T j) = j :=
  ISA_inj T (SA_mem T (ISA_mem T hj)) hj (ISA_SA T (ISA_mem T hj))
theorem SA_lt_iff (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) : i < i' ↔ suffix T (SA T i) < suffix T (SA T i') := by
  rw [← ISA_lt_iff T (SA_mem T hi) (SA_mem T hi'), ISA_SA T hi, ISA_SA T hi']
theorem SA_inj (T : List α) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 T.length)
    (hi' : i' ∈ Finset.Icc 1 T.length) (h : SA T i = SA T i') : i = i' := by
  rw [← ISA_SA T hi, ← ISA_SA T hi', h]
theorem ISA_eq_one_iff (T : List α) (j : ℕ) :
    ISA T j = 1 ↔ ∀ p ∈ Finset.Icc 1 T.length, ¬ suffix T p < suffix T j := by
  rw [ISA_eq]
  constructor
  · intro h p hp hlt
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).card = 0 := by omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this hp hlt
  · intro h
    have : ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j) = ∅ :=
      Finset.filter_eq_empty_iff.2 h
    rw [this]; simp
def phi (T : List α) (j : ℕ) : ℕ := SA T (ISA T j - 1)
theorem PLCP_eq (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = if ISA T j = 1 then 0 else LCE T (phi T j) j := by
  unfold PLCP LCP phi
  have := one_le_ISA T j
  by_cases h : ISA T j = 1
  · simp [h]
  · rw [if_neg (by omega), if_neg h, SA_ISA T hj]
theorem phi_spec (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) (h : ISA T j ≠ 1) :
    phi T j ∈ Finset.Icc 1 T.length ∧ suffix T (phi T j) < suffix T j ∧
      ∀ p ∈ Finset.Icc 1 T.length, suffix T p < suffix T j → suffix T p ≤ suffix T (phi T j) := by
  have h1 := one_le_ISA T j
  have h2 := ISA_le T hj
  have hm : ISA T j - 1 ∈ Finset.Icc 1 T.length := by simp; omega
  have hpm := SA_mem T hm
  refine ⟨hpm, ?_, ?_⟩
  · rw [phi, ← ISA_lt_iff T hpm hj, ISA_SA T hm]; omega
  · intro p hp hlt
    rw [phi, ← ISA_le_iff T hp hpm, ISA_SA T hm]
    have := (ISA_lt_iff T hp hj).2 hlt; omega
theorem phi_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    ISA T j ≠ 1 ∧ phi T j = p := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨h1, h2, h3⟩ := phi_spec T hj hne
  refine ⟨hne, ?_⟩
  have e := le_antisymm (hmax _ h1 h2) (h3 p hp hlt)
  simp at h1 hp
  exact suffix_inj (by omega) (by omega) (by omega) (by omega) e
theorem PLCP_eq_of_pred (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j)
    (hmax : ∀ q ∈ Finset.Icc 1 T.length, suffix T q < suffix T j → suffix T q ≤ suffix T p) :
    PLCP T j = LCE T p j := by
  obtain ⟨hne, he⟩ := phi_eq_of_pred T hj hp hlt hmax
  rw [PLCP_eq T hj, if_neg hne, he]
theorem PLCP_eq_zero_of_ISA_one (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (h : ISA T j = 1) : PLCP T j = 0 := by
  rw [PLCP_eq T hj, if_pos h]
theorem LCE_le_PLCP (T : List α) {j p : ℕ} (hj : j ∈ Finset.Icc 1 T.length)
    (hp : p ∈ Finset.Icc 1 T.length) (hlt : suffix T p < suffix T j) :
    LCE T p j ≤ PLCP T j := by
  have hne : ISA T j ≠ 1 := fun h => (ISA_eq_one_iff T j).1 h p hp hlt
  obtain ⟨_, h2, h3⟩ := phi_spec T hj hne
  rw [PLCP_eq T hj, if_neg hne]
  exact lcp_le_of_le_of_le (h3 p hp hlt) (le_of_lt h2)
theorem PLCP_eq_sup (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    PLCP T j = ((Finset.Icc 1 T.length).filter fun p => suffix T p < suffix T j).sup
      (fun p => LCE T p j) := by
  apply le_antisymm
  · by_cases h : ISA T j = 1
    · rw [PLCP_eq_zero_of_ISA_one T hj h]; exact Nat.zero_le _
    · obtain ⟨h1, h2, _⟩ := phi_spec T hj h
      rw [PLCP_eq T hj, if_neg h]
      exact Finset.le_sup (f := fun p => LCE T p j) (Finset.mem_filter.2 ⟨h1, h2⟩)
  · apply Finset.sup_le
    intro p hp; simp only [Finset.mem_filter] at hp
    exact LCE_le_PLCP T hj hp.1 hp.2
theorem PLCP_add_le (T : List α) {j : ℕ} (hj : j ∈ Finset.Icc 1 T.length) :
    j + PLCP T j ≤ T.length := by
  by_cases h : ISA T j = 1
  · rw [PLCP_eq_zero_of_ISA_one T hj h]; simp at hj; omega
  · obtain ⟨_, h2, _⟩ := phi_spec T hj h
    rw [PLCP_eq T hj, if_neg h]
    have := lcp_lt_length_right_of_lt h2
    rw [suffix_length] at this; rw [LCE_def]; simp at hj; omega
end SA
section Gen
variable {α : Type} [LinearOrder α]
theorem append_lt_append_left_iff : ∀ (X : List α) {A B : List α}, X ++ A < X ++ B ↔ A < B
  | [], _, _ => Iff.rfl
  | x :: X, A, B => by
    simp only [List.cons_append, List.cons_lt_cons_iff, lt_irrefl, false_or, true_and]
    exact append_lt_append_left_iff X
theorem lcp_append_left : ∀ (X A B : List α), lcp (X ++ A) (X ++ B) = X.length + lcp A B
  | [], A, B => by simp
  | x :: X, A, B => by
    simp only [List.cons_append, lcp_cons_cons, if_true, lcp_append_left X A B, List.length_cons]
    omega
theorem prefix_of_le_of_le {D Y Z : List α} (h1 : D ≤ Y) (h2 : Y ≤ Z) (h : D <+: Z) : D <+: Y := by
  have e := lcp_triple h1 h2
  rw [(lcp_eq_length_left_iff D Z).2 h] at e
  have := lcp_le_length_left D Y
  exact (lcp_eq_length_left_iff D Y).1 (by omega)
theorem suffix_add (T : List α) {x : ℕ} (hx : 1 ≤ x) (t : ℕ) :
    suffix T (x + t) = (suffix T x).drop t := by
  unfold suffix; rw [List.drop_drop]; congr 1; omega
theorem factor_eq_take (T : List α) (x m : ℕ) : factor T x (x + m) = (suffix T x).take m := by
  unfold factor suffix; congr 1; omega
theorem factor_append (T : List α) {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    factor T a b ++ factor T b c = factor T a c := by
  unfold factor
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, List.take_add, List.drop_drop]
  congr 3; omega
theorem factor_length (T : List α) (a b : ℕ) :
    (factor T a b).length = min (b - a) (T.length - (a - 1)) := by
  simp [factor]
theorem window_eq (T : List α) {D : List α} {q : ℕ} (hq : 1 ≤ q) (hD : D <+: suffix T q)
    {t m : ℕ} (htm : t + m ≤ D.length) :
    factor T (q + t) (q + t + m) = (D.take (t + m)).drop t := by
  have e : (suffix T q).take (t + m) = D.take (t + m) := by
    obtain ⟨u, hu⟩ := hD; rw [← hu, List.take_append_of_le_length htm]
  rw [factor_eq_take, suffix_add T hq, List.take_drop, e]
theorem occ_shift (T : List α) {q q' δ : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hl : δ ≤ (suffix T q).length) (hl' : δ ≤ (suffix T q').length)
    (he : (suffix T q).take δ = (suffix T q').take δ) :
    LCE T q q' = δ + LCE T (q + δ) (q' + δ) ∧
      (suffix T q < suffix T q' ↔ suffix T (q + δ) < suffix T (q' + δ)) := by
  have e1 : suffix T q = (suffix T q).take δ ++ suffix T (q + δ) := by
    rw [suffix_add T hq, List.take_append_drop]
  have e2 : suffix T q' = (suffix T q).take δ ++ suffix T (q' + δ) := by
    rw [he, suffix_add T hq', List.take_append_drop]
  have hlen : ((suffix T q).take δ).length = δ := by simp; omega
  constructor
  · rw [LCE_def, LCE_def, e1, e2, lcp_append_left, hlen]
  · conv_lhs => rw [e1, e2]
    exact append_lt_append_left_iff _
end Gen
section Lex
variable {α : Type} [LinearOrder α]
theorem lexSorted_perm (T : List α) (S : Finset ℕ) :
    (lexSorted T S).Perm ((List.range (S.sup id + 1)).filter (· ∈ S)) := by
  unfold lexSorted; exact List.perm_insertionSort _ _
theorem mem_lexSorted (T : List α) (S : Finset ℕ) {x : ℕ} : x ∈ lexSorted T S ↔ x ∈ S := by
  rw [(lexSorted_perm T S).mem_iff]
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro hx; exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hx), hx⟩
theorem lexSorted_nodup (T : List α) (S : Finset ℕ) : (lexSorted T S).Nodup :=
  (lexSorted_perm T S).nodup_iff.2 (List.nodup_range.filter _)
theorem length_lexSorted (T : List α) (S : Finset ℕ) : (lexSorted T S).length = S.card := by
  have : (lexSorted T S).toFinset = S := by ext; simp [mem_lexSorted]
  rw [← List.toFinset_card_of_nodup (lexSorted_nodup T S), this]
theorem lexSorted_pairwise (T : List α) (S : Finset ℕ) :
    (lexSorted T S).Pairwise (fun a b => suffix T a ≤ suffix T b) := by
  have : Std.Total (fun a b : ℕ => suffix T a ≤ suffix T b) := ⟨fun a b => le_total _ _⟩
  have : IsTrans ℕ (fun a b : ℕ => suffix T a ≤ suffix T b) := ⟨fun _ _ _ => le_trans⟩
  unfold lexSorted; exact List.pairwise_insertionSort _ _
theorem sAt_eq (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i = (lexSorted T S)[i - 1]'(by rw [length_lexSorted]; simp at hi; omega) := by
  unfold sAt; rw [List.getD_eq_getElem]
theorem sAt_mem (T : List α) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    sAt T S i ∈ S := by
  rw [sAt_eq T S hi, ← mem_lexSorted T S]; exact List.getElem_mem _
theorem exists_sAt (T : List α) (S : Finset ℕ) {x : ℕ} (hx : x ∈ S) :
    ∃ i ∈ Finset.Icc 1 S.card, sAt T S i = x := by
  rw [← mem_lexSorted T S, List.mem_iff_getElem] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  have hn' := hn; rw [length_lexSorted] at hn'
  refine ⟨n + 1, by simp; omega, ?_⟩
  rw [sAt_eq T S (by simp; omega)]; rfl
theorem sAt_inj (T : List α) (S : Finset ℕ) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card)
    (hi' : i' ∈ Finset.Icc 1 S.card) (h : sAt T S i = sAt T S i') : i = i' := by
  rw [sAt_eq T S hi, sAt_eq T S hi'] at h
  have := (List.Nodup.getElem_inj_iff (lexSorted_nodup T S)).1 h
  simp at hi hi'; omega
theorem sAt_le_of_le (T : List α) (S : Finset ℕ) {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card)
    (hi' : i' ∈ Finset.Icc 1 S.card) (h : i ≤ i') : suffix T (sAt T S i) ≤ suffix T (sAt T S i') := by
  rcases eq_or_lt_of_le h with rfl | h
  · exact le_rfl
  rw [sAt_eq T S hi, sAt_eq T S hi']
  exact List.pairwise_iff_getElem.1 (lexSorted_pairwise T S) _ _ _ _ (by simp at hi hi'; omega)
theorem sAt_lt_iff (T : List α) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (T.length + 1)) {i i' : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hi' : i' ∈ Finset.Icc 1 S.card) :
    i < i' ↔ suffix T (sAt T S i) < suffix T (sAt T S i') := by
  have hne : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 S.card → b ∈ Finset.Icc 1 S.card → a ≠ b →
      suffix T (sAt T S a) ≠ suffix T (sAt T S b) := by
    intro a b ha hb hab e
    have h1 := Finset.mem_Icc.1 (hS (sAt_mem T S ha))
    have h2 := Finset.mem_Icc.1 (hS (sAt_mem T S hb))
    exact hab (sAt_inj T S ha hb (suffix_inj h1.1 h1.2 h2.1 h2.2 e))
  constructor
  · intro h
    exact lt_of_le_of_ne (sAt_le_of_le T S hi hi' h.le) (hne hi hi' (by omega))
  · intro h
    by_contra hc
    exact absurd h (not_lt.2 (sAt_le_of_le T S hi' hi (by omega)))
end Lex
section Owned
variable {α : Type} [LinearOrder α]
theorem mem_Icc_labelStart_iff (S : Finset ℕ) (τ s j : ℕ) :
    j ∈ Finset.Icc (max (sMinus S s) (s - τ) + 1) s ↔
      1 ≤ j ∧ j ≤ s ∧ s < j + τ ∧ ∀ x ∈ S, x < s → x < j := by
  have key : sMinus S s < j ↔ 0 < j ∧ ∀ x ∈ S, x < s → x < j := by
    by_cases hj : 0 < j
    · unfold sMinus
      rw [Finset.sup_lt_iff (bot_lt_iff_ne_bot.2 (by simp; omega))]
      simp only [Finset.mem_filter, id]
      exact ⟨fun h => ⟨hj, fun x hx hxs => h x ⟨hx, hxs⟩⟩, fun h x hx => h.2 x hx.1 hx.2⟩
    · constructor
      · intro h; omega
      · intro h; omega
  rw [Finset.mem_Icc, Nat.add_one_le_iff, max_lt_iff, key]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h4, by omega, h2⟩
  · rintro ⟨h1, h4, h3, h2⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4⟩
theorem mem_owned_iff (T : List α) (τ : ℕ) (S : Finset ℕ) (i j : ℕ) :
    j ∈ owned T τ S i ↔ 1 ≤ j ∧ j ≤ sAt T S i ∧ sAt T S i < j + τ ∧
      ∀ x ∈ S, x < sAt T S i → x < j := by
  unfold owned labelStart; exact mem_Icc_labelStart_iff S τ _ j
theorem one_le_labelStart (T : List α) (τ : ℕ) (S : Finset ℕ) (i : ℕ) : 1 ≤ labelStart T τ S i := by
  unfold labelStart; omega
theorem owned_disjoint (T : List α) (τ : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 (T.length + 1))
    {i i' : ℕ} (hi : i ∈ Finset.Icc 1 S.card) (hi' : i' ∈ Finset.Icc 1 S.card) (hne : i ≠ i') :
    Disjoint (owned T τ S i) (owned T τ S i') := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_owned_iff] at h1 h2
  have m1 := sAt_mem T S hi
  have m2 := sAt_mem T S hi'
  have : sAt T S i = sAt T S i' := by
    rcases lt_trichotomy (sAt T S i) (sAt T S i') with h | h | h
    · have := h2.2.2.2 _ m1 h; omega
    · exact h
    · have := h1.2.2.2 _ m2 h; omega
  have hsuf : ∀ {a b : ℕ}, a ∈ Finset.Icc 1 S.card → b ∈ Finset.Icc 1 S.card →
      sAt T S a = sAt T S b → a = b := fun ha hb e => sAt_inj T S ha hb e
  exact hne (hsuf hi hi' this)
theorem biUnion_owned (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) :
    (Finset.Icc 1 S.card).biUnion (fun i => owned T τ S i ∩ Finset.Icc 1 (T.length + 2 - 3 * τ)) =
      Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T := by
  obtain ⟨_, _, _, _, _, hdens⟩ := hsync
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi, hjo, hjI⟩
    refine ⟨hjI, fun hR => ?_⟩
    have e := (hdens j hjI).2 hR
    rw [mem_owned_iff] at hjo
    have : sAt T S i ∈ S ∩ Finset.Ico j (j + τ) :=
      Finset.mem_inter.2 ⟨sAt_mem T S hi, Finset.mem_Ico.2 ⟨hjo.2.1, hjo.2.2.1⟩⟩
    rw [e] at this; simp at this
  · rintro ⟨hjI, hR⟩
    have hne : (S ∩ Finset.Ico j (j + τ)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; exact fun e => hR ((hdens j hjI).1 e)
    obtain ⟨x, hx⟩ := hne
    rw [Finset.mem_inter, Finset.mem_Ico] at hx
    have hF : (S.filter (j ≤ ·)).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx.1, hx.2.1⟩⟩
    set s := (S.filter (j ≤ ·)).min' hF with hs
    have hsm := Finset.min'_mem _ hF
    rw [← hs, Finset.mem_filter] at hsm
    have hsx : s ≤ x := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hx.1, hx.2.1⟩)
    obtain ⟨i, hi, hsi⟩ := exists_sAt T S hsm.1
    refine ⟨i, hi, ?_, hjI⟩
    rw [mem_owned_iff, hsi]
    refine ⟨(Finset.mem_Icc.1 hjI).1, hsm.2, by omega, fun y hy hys => ?_⟩
    by_contra hc
    have : s ≤ y := Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, by omega⟩)
    omega
theorem strAt_labels (T : List α) (τ : ℕ) (S : Finset ℕ) {i : ℕ} (hi : i ∈ Finset.Icc 1 S.card) :
    strAt (labels T τ S) i = (factor T (labelStart T τ S i) (sAt T S i + 2 * τ)).reverse := by
  simp at hi
  unfold strAt labels
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  rw [show 1 + 1 * (i - 1) = i by omega]
theorem seqAt_cappedLCE (T : List α) (S : Finset ℕ) (C : ℕ) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 (S.card - 1)) :
    seqAt (cappedLCE T S C) x = min C (LCE T (sAt T S x) (sAt T S (x + 1))) := by
  simp at hx
  unfold seqAt cappedLCE
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']
  congr 3 <;> omega
theorem rangeMin_single (A : List ℕ) (h : ℕ) : rangeMin A h (h + 1) = seqAt A h := by
  unfold rangeMin
  rw [dif_pos (by simp)]
  simp
theorem rangeMin_succ (A : List ℕ) {h i : ℕ} (hhi : h < i) :
    rangeMin A h (i + 1) = min (rangeMin A h i) (seqAt A i) := by
  unfold rangeMin
  have hne : (Finset.Ico h i).Nonempty := ⟨h, by simp; omega⟩
  rw [dif_pos hne, dif_pos ⟨h, by simp; omega⟩]
  have e : Finset.Ico h (i + 1) = insert i (Finset.Ico h i) := by
    ext x; simp; omega
  simp only [e]
  rw [Finset.inf'_insert hne]
  exact min_comm _ _
theorem rangeMin_cappedLCE (T : List α) (S : Finset ℕ) (C : ℕ)
    (hS : S ⊆ Finset.Icc 1 (T.length + 1)) {h i : ℕ} (hh : 1 ≤ h) (hhi : h < i)
    (hik : i ≤ S.card) :
    rangeMin (cappedLCE T S C) h i = min C (LCE T (sAt T S h) (sAt T S i)) := by
  induction i, hhi using Nat.le_induction with
  | base =>
    rw [rangeMin_single, seqAt_cappedLCE T S C (by simp; omega)]
  | succ n hn ih =>
    rw [rangeMin_succ _ (by omega), ih (by omega), seqAt_cappedLCE T S C (by simp; omega)]
    have hmem : ∀ x, 1 ≤ x → x ≤ S.card → x ∈ Finset.Icc 1 S.card := fun x a b => by simp; omega
    have e := lcp_triple (sAt_le_of_le T S (hmem h hh (by omega)) (hmem n (by omega) (by omega))
      (by omega : h ≤ n))
      (sAt_le_of_le T S (hmem n (by omega) (by omega)) (hmem (n + 1) (by omega) hik) (by omega))
    rw [LCE_def, LCE_def, LCE_def, e]
    omega
end Owned
section Occ
variable {α : Type} [LinearOrder α]
theorem occ_to_label (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hj : j ∈ owned T τ S i) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : factor T j (sAt T S i + 2 * τ) <+: suffix T q) :
    ∃ h ∈ Finset.Icc 1 S.card, sAt T S h = q + (sAt T S i - j) ∧ q ∈ owned T τ S h ∧
      (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) h := by
  obtain ⟨_, _, _, hSsub, hcons, _⟩ := hsync
  have hsS := sAt_mem T S hi
  have hs := Finset.mem_Icc.1 (hSsub hsS)
  have hjo := (mem_owned_iff T τ S i j).1 hj
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  have hDpre : D <+: suffix T j := by rw [hDj]; exact List.take_prefix _ _
  have hqlen := hq.length_le
  rw [hDlen, suffix_length] at hqlen
  have hwin : ∀ t, t ≤ δ → (q + t ∈ S ↔ j + t ∈ S) := by
    intro t ht
    apply hcons
    · simp; omega
    · simp; omega
    · rw [window_eq T hq1 hq (by omega), window_eq T hjo.1 hDpre (by omega)]
  have hqδ : q + δ ∈ S := (hwin δ le_rfl).2 (by rw [show j + δ = s by omega]; exact hsS)
  have hgap : ∀ x ∈ S, x < q + δ → x < q := by
    intro x hx hxl
    by_contra hc
    have hx' := (hwin (x - q) (by omega)).1 (by rw [show q + (x - q) = x by omega]; exact hx)
    have := hjo.2.2.2 _ hx' (by omega)
    omega
  obtain ⟨h, hh, hsh⟩ := exists_sAt T S hqδ
  have hqo : q ∈ owned T τ S h := by
    rw [mem_owned_iff, hsh]; exact ⟨hq1, by omega, by omega, hgap⟩
  refine ⟨h, hh, hsh, hqo, ?_⟩
  rw [strAt_labels T τ S hh]
  have ha := (Finset.mem_Icc.1 hqo).1
  rw [← factor_append T (one_le_labelStart T τ S h) ha (by omega)]
  have : factor T q (sAt T S h + 2 * τ) = D := by
    rw [hsh, show q + δ + 2 * τ = q + (2 * τ + δ) by omega, factor_eq_take, ← hDlen,
      ← List.prefix_iff_eq_take.1 hq]
  rw [this, List.reverse_append]
  exact List.prefix_append _ _
theorem label_to_occ (T : List α) (τ : ℕ) (S : Finset ℕ) (hsync : IsSyncSet τ T S) {i j : ℕ}
    (hi : i ∈ Finset.Icc 1 S.card) (hj : j ∈ owned T τ S i) {h : ℕ}
    (hh : h ∈ Finset.Icc 1 S.card)
    (hpre : (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) h) :
    sAt T S i - j + 1 ≤ sAt T S h ∧
      factor T j (sAt T S i + 2 * τ) <+: suffix T (sAt T S h - (sAt T S i - j)) := by
  obtain ⟨_, _, _, hSsub, _, _⟩ := hsync
  have hs := Finset.mem_Icc.1 (hSsub (sAt_mem T S hi))
  have hsh := Finset.mem_Icc.1 (hSsub (sAt_mem T S hh))
  have hjo := (mem_owned_iff T τ S i j).1 hj
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  rw [strAt_labels T τ S hh, List.reverse_prefix] at hpre
  have hl := hpre.length_le
  rw [hDlen, factor_length] at hl
  have ha1 := one_le_labelStart T τ S h
  set a := labelStart T τ S h
  set sh := sAt T S h
  have hle : a + δ ≤ sh := by omega
  refine ⟨by omega, ?_⟩
  rw [← factor_append T ha1 (by omega : a ≤ sh - δ) (by omega : sh - δ ≤ sh + 2 * τ)] at hpre
  obtain ⟨u, hu⟩ := hpre
  have hlen2 : D.length = (factor T (sh - δ) (sh + 2 * τ)).length := by
    rw [hDlen, factor_length]; omega
  have e := (List.append_inj' hu hlen2).2
  rw [e, show sh + 2 * τ = (sh - δ) + (2 * τ + δ) by omega, factor_eq_take]
  exact List.take_prefix _ _
end Occ
section Part2
variable {α : Type} [LinearOrder α]
theorem owned_profile (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    ∀ i ∈ Finset.Icc 1 S.card, ∀ j ∈ owned T τ S i,
      (j = SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) = 0 ∧
        PLCP T j < 2 * τ + (sAt T S i - j)) ∧
      (j ≠ SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        ((profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T j : ℤ) - ((sAt T S i - j : ℕ) : ℤ)) ∧
        2 * τ ≤ profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j))) := by
  intro i hi j hj
  have hsync' := hsync
  obtain ⟨_, hτ1, _, hSsub, _, _⟩ := hsync'
  have hS1 : S ⊆ Finset.Icc 1 (T.length + 1) := by
    intro x hx; have := Finset.mem_Icc.1 (hSsub hx); simp; omega
  have hik := Finset.mem_Icc.1 hi
  have hsS := sAt_mem T S hi
  have hs := Finset.mem_Icc.1 (hSsub hsS)
  have hjo := (mem_owned_iff T τ S i j).1 hj
  have hoT := fun q => occ_to_label T τ S hsync hi hj (q := q)
  have hloT := fun h => label_to_occ T τ S hsync hi hj (h := h)
  have hpre_i : (factor T j (sAt T S i + 2 * τ)).reverse <+: strAt (labels T τ S) i := by
    obtain ⟨h, _, hsh, _, hpr⟩ := hoT j hjo.1 (by
      rw [show sAt T S i + 2 * τ = j + (sAt T S i + 2 * τ - j) by omega, factor_eq_take]
      exact List.take_prefix _ _)
    have : h = i := sAt_inj T S (by assumption) hi (by rw [hsh]; omega)
    subst this; exact hpr
  set W := labels T τ S with hW
  set A := cappedLCE T S C with hA
  set s := sAt T S i with hsdef
  set δ := s - j with hδ
  set D := factor T j (s + 2 * τ) with hD
  have hDj : D = (suffix T j).take (2 * τ + δ) := by
    rw [hD, ← factor_eq_take]; congr 1; omega
  have hDlen : D.length = 2 * τ + δ := by
    rw [hDj, List.length_take, suffix_length]; omega
  have hDpre : D <+: suffix T j := by rw [hDj]; exact List.take_prefix _ _
  have hjN : j ∈ Finset.Icc 1 T.length := by simp; omega
  have hjδ : j + δ = s := by omega
  have occN : ∀ q, 1 ≤ q → D <+: suffix T q → q ∈ Finset.Icc 1 T.length := by
    intro q hq1 hq
    have := hq.length_le; rw [hDlen, suffix_length] at this; simp; omega
  have pre_of_lce : ∀ q, 2 * τ + δ ≤ LCE T q j → D <+: suffix T q := by
    intro q hl
    obtain ⟨_, _, e⟩ := (le_lcp_iff _ _ _).1 hl
    rw [hDj, ← e]; exact List.take_prefix _ _
  have shift : ∀ q q', 1 ≤ q → D <+: suffix T q → 1 ≤ q' → D <+: suffix T q' →
      LCE T q q' = δ + LCE T (q + δ) (q' + δ) ∧
        (suffix T q < suffix T q' ↔ suffix T (q + δ) < suffix T (q' + δ)) := by
    intro q q' hq1 hq hq1' hq'
    have l1 := hq.length_le; have l2 := hq'.length_le
    rw [hDlen] at l1 l2
    refine occ_shift T hq1 hq1' (by omega) (by omega) ?_
    obtain ⟨u, hu⟩ := hq; obtain ⟨u', hu'⟩ := hq'
    rw [← hu, ← hu', List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega)]
  have hX : (strAt W i).take (2 * τ + δ) = D.reverse := by
    obtain ⟨u, hu⟩ := hpre_i
    rw [← hu, List.take_left' (by rw [List.length_reverse, hDlen])]
  have lab_lt : ∀ h ∈ Finset.Icc 1 S.card, D.reverse <+: strAt W h → h < i →
      1 ≤ sAt T S h - δ ∧ D <+: suffix T (sAt T S h - δ) ∧
        suffix T (sAt T S h - δ) < suffix T j ∧ sAt T S h - δ + δ = sAt T S h := by
    intro h hh hpr hlt
    obtain ⟨h1, h2⟩ := hloT h hh hpr
    refine ⟨by omega, h2, ?_, by omega⟩
    rw [(shift _ _ (by omega) h2 hjo.1 hDpre).2, show sAt T S h - δ + δ = sAt T S h by omega, hjδ]
    exact (sAt_lt_iff T S hS1 hh hi).1 hlt
  have occ_lt : ∀ q, 1 ≤ q → D <+: suffix T q → suffix T q < suffix T j →
      ∃ h ∈ Finset.Icc 1 S.card, h < i ∧ sAt T S h = q + δ ∧ D.reverse <+: strAt W h := by
    intro q hq1 hq hlt
    obtain ⟨h, hh, hsh, _, hpr⟩ := hoT q hq1 hq
    refine ⟨h, hh, ?_, hsh, hpr⟩
    rw [sAt_lt_iff T S hS1 hh hi, hsh, show sAt T S i = j + δ by rw [← hsdef]; omega]
    exact (shift _ _ hq1 hq hjo.1 hDpre).2.1 hlt
  set P : Prop := ∃ q, 1 ≤ q ∧ D <+: suffix T q ∧ suffix T q < suffix T j with hP
  have hSA : j = SA T (rangeBeg D T + 1) ↔ ¬ P := by
    have hsub : ((Finset.Icc 1 T.length).filter fun q => suffix T q < D) ⊆
        ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) := by
      intro q hq; simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, lt_of_lt_of_le hq.2 (prefix_le hDpre)⟩
    have hcard := Finset.card_le_card hsub
    have hISA : ISA T j = 1 + ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j).card :=
      rfl
    have hISAle := ISA_le T hjN
    have hrb : rangeBeg D T = ((Finset.Icc 1 T.length).filter fun q => suffix T q < D).card := rfl
    have step1 : j = SA T (rangeBeg D T + 1) ↔ ISA T j = rangeBeg D T + 1 := by
      constructor
      · intro e
        have hm : rangeBeg D T + 1 ∈ Finset.Icc 1 T.length := by simp; omega
        rw [e, ISA_SA T hm]
      · intro e; rw [← e, SA_ISA T hjN]
    rw [step1]
    constructor
    · rintro e ⟨q, hq1, hq, hlt⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hmem : q ∈ ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) :=
        Finset.mem_filter.2 ⟨occN q hq1 hq, hlt⟩
      rw [← heq, Finset.mem_filter] at hmem
      exact absurd hmem.2 (not_lt.2 (prefix_le hq))
    · intro hnP
      have heq : ((Finset.Icc 1 T.length).filter fun q => suffix T q < D) =
          ((Finset.Icc 1 T.length).filter fun q => suffix T q < suffix T j) := by
        apply Finset.Subset.antisymm hsub
        intro q hq; simp only [Finset.mem_filter] at hq ⊢
        refine ⟨hq.1, ?_⟩
        by_contra hc
        exact hnP ⟨q, (Finset.mem_Icc.1 hq.1).1,
          prefix_of_le_of_le (not_lt.1 hc) hq.2.le hDpre, hq.2⟩
      rw [hISA, hrb, heq]; omega
  have hpsp : prefixSpecialPred W i (2 * τ + δ) =
      ((Finset.Icc 1 (i - 1)).filter fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h).max :=
    rfl
  by_cases hPc : P
  ·
    refine ⟨fun e => absurd hPc (hSA.1 e), fun _ => ?_⟩
    obtain ⟨q, hq1, hq, hlt⟩ := hPc
    obtain ⟨h0, hh0, h0i, _, hpr0⟩ := occ_lt q hq1 hq hlt
    have hmemF : h0 ∈ (Finset.Icc 1 (i - 1)).filter
        (fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) := by
      rw [Finset.mem_filter, hX]; exact ⟨by simp at hh0 ⊢; omega, hpr0⟩
    obtain ⟨i', hi'⟩ := Finset.max_of_nonempty ⟨h0, hmemF⟩
    have hi'F := Finset.mem_of_max hi'
    rw [Finset.mem_filter, hX, Finset.mem_Icc] at hi'F
    have hi'k : i' ∈ Finset.Icc 1 S.card := by simp; omega
    have hi'i : i' < i := by omega
    obtain ⟨q'1, q'pre, q'lt, q'eq⟩ := lab_lt i' hi'k hi'F.2 hi'i
    set q' := sAt T S i' - δ
    have hprof : profile A W i (2 * τ + δ) = rangeMin A i' i := by
      unfold profile; rw [hpsp, hi']
    rw [hprof, hA, rangeMin_cappedLCE T S C hS1 hi'F.1.1 hi'i hik.2]
    set L := LCE T (sAt T S i') s with hL
    have hLq : LCE T q' j = δ + L := by
      rw [(shift _ _ q'1 q'pre hjo.1 hDpre).1, q'eq, hjδ]
    have hL2 : 2 * τ ≤ L := by
      have : 2 * τ + δ ≤ LCE T q' j := by
        rw [LCE_def, le_lcp_iff]
        refine ⟨?_, ?_, ?_⟩
        · have := q'pre.length_le; omega
        · have := hDpre.length_le; omega
        · rw [← hDlen, ← List.prefix_iff_eq_take.1 q'pre, ← List.prefix_iff_eq_take.1 hDpre]
      omega
    have hPLCP : PLCP T j = δ + L := by
      apply le_antisymm
      · rw [PLCP_eq T hjN]
        split_ifs with h1
        · omega
        · obtain ⟨hpm, hplt, _⟩ := phi_spec T hjN h1
          by_cases hlarge : 2 * τ + δ ≤ LCE T (phi T j) j
          · have hpp := pre_of_lce _ hlarge
            have hp1 := (Finset.mem_Icc.1 hpm).1
            obtain ⟨h, hh, hhi, hsh, hpr⟩ := occ_lt _ hp1 hpp hplt
            have hhF : h ∈ (Finset.Icc 1 (i - 1)).filter
                (fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) := by
              rw [Finset.mem_filter, hX]; exact ⟨by simp at hh ⊢; omega, hpr⟩
            have hhi' := Finset.le_max_of_eq hhF hi'
            rw [(shift _ _ hp1 hpp hjo.1 hDpre).1, ← hsh, hjδ]
            have := lcp_le_of_le_of_le (sAt_le_of_le T S hh hi'k hhi')
              (sAt_le_of_le T S hi'k hi hi'i.le)
            rw [← LCE_def, ← LCE_def] at this
            have e1 : LCE T (sAt T S h) s = LCE T (sAt T S h) (sAt T S i) := rfl
            have e2 : L = LCE T (sAt T S i') (sAt T S i) := rfl
            omega
          · omega
      · have := LCE_le_PLCP T hjN (occN q' q'1 q'pre) q'lt
        omega
    refine ⟨?_, ?_⟩
    · rw [hPLCP]; push_cast; omega
    · omega
  ·
    refine ⟨fun _ => ⟨?_, ?_⟩, fun e => absurd (hSA.2 hPc) e⟩
    · have hempty : ((Finset.Icc 1 (i - 1)).filter
          fun h => (strAt W i).take (2 * τ + δ) <+: strAt W h) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro h hh hpr
        rw [hX] at hpr
        have hh' : h ∈ Finset.Icc 1 S.card := by simp at hh ⊢; omega
        obtain ⟨a1, a2, a3, _⟩ := lab_lt h hh' hpr (by simp at hh; omega)
        exact hPc ⟨_, a1, a2, a3⟩
      unfold profile; rw [hpsp, hempty, Finset.max_empty]
    · rw [PLCP_eq T hjN]
      split_ifs with h1
      · omega
      · obtain ⟨hpm, hplt, _⟩ := phi_spec T hjN h1
        by_contra hc
        exact hPc ⟨_, (Finset.mem_Icc.1 hpm).1, pre_of_lce _ (by omega), hplt⟩
theorem lemma_9_12_full (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    ((∀ i ∈ Finset.Icc 1 S.card, ∀ i' ∈ Finset.Icc 1 S.card, i ≠ i' →
        Disjoint (owned T τ S i) (owned T τ S i')) ∧
      (Finset.Icc 1 S.card).biUnion (fun i => owned T τ S i ∩ Finset.Icc 1 (T.length + 2 - 3 * τ)) =
        Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T) ∧
    ∀ i ∈ Finset.Icc 1 S.card, ∀ j ∈ owned T τ S i,
      (j = SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) = 0 ∧
        PLCP T j < 2 * τ + (sAt T S i - j)) ∧
      (j ≠ SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        ((profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T j : ℤ) - ((sAt T S i - j : ℕ) : ℤ)) ∧
        2 * τ ≤ profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j))) := by
  have hS1 : S ⊆ Finset.Icc 1 (T.length + 1) := by
    intro x hx; have := Finset.mem_Icc.1 (hsync.2.2.2.1 hx); simp; omega
  exact ⟨⟨fun i hi i' hi' hne => owned_disjoint T τ S hS1 hi hi' hne, biUnion_owned T τ S hsync⟩,
    owned_profile T τ S C hsync hC⟩
end Part2

end CSQ912

open CentralStrQ

theorem solution {α : Type} [LinearOrder α] (T : List α) (τ : ℕ) (S : Finset ℕ) (C : ℕ)
    (hτ : 1 ≤ τ) (hτN : 3 * τ ≤ T.length) (hS : S.Nonempty) (hsync : IsSyncSet τ T S)
    (hC : 2 * τ ≤ C) :
    ((∀ i ∈ Finset.Icc 1 S.card, ∀ i' ∈ Finset.Icc 1 S.card, i ≠ i' →
        Disjoint (owned T τ S i) (owned T τ S i')) ∧
      (Finset.Icc 1 S.card).biUnion (fun i => owned T τ S i ∩ Finset.Icc 1 (T.length + 2 - 3 * τ)) =
        Finset.Icc 1 (T.length + 2 - 3 * τ) \ periodicPositions τ T) ∧
    ∀ i ∈ Finset.Icc 1 S.card, ∀ j ∈ owned T τ S i,
      (j = SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) = 0 ∧
        PLCP T j < 2 * τ + (sAt T S i - j)) ∧
      (j ≠ SA T (rangeBeg (factor T j (sAt T S i + 2 * τ)) T + 1) →
        ((profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j)) : ℕ) : ℤ) =
          min (C : ℤ) ((PLCP T j : ℤ) - ((sAt T S i - j : ℕ) : ℤ)) ∧
        2 * τ ≤ profile (cappedLCE T S C) (labels T τ S) i (2 * τ + (sAt T S i - j))) :=
  CSQ912.lemma_9_12_full T τ S C hsync hC
