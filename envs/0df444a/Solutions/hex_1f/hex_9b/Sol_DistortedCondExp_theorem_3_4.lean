-- Prove2me | solution 1 for DistortedCondExp.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:52:55.406264+00:00
-- url     : https://prove2.me/submissions/dad91c50-681c-49e8-a1b0-eb1b3737112b

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo
import Theorems.hex_a9.hex_e0.Thm_DistortedCondExp_lemma_3_3
import Theorems.hex_89.hex_1c.Thm_DistortedCondExp_eq_3_18
import Theorems.hex_e8.hex_27.Thm_DistortedCondExp_exists_distortion_interp
import Theorems.hex_06.hex_26.Thm_DistortedCondExp_condE_eq_condExpQ_of_eq_3_17
import Theorems.hex_60.hex_a9.Thm_DistortedCondExp_tower_of_eq_3_12
import Theorems.hex_6e.hex_c2.Thm_DistortedCondExp_uniqueness_condE

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  calc (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
      ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.1
    _ = ((Finset.univ.filter fun m : Fin N => (m : ℕ) < i).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range i).card := by
        apply Finset.card_le_card
        intro m hm
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rcases hm with ⟨k, hk, rfl⟩
        exact Finset.mem_range.mpr hk
    _ = i := Finset.card_range i

private lemma lev_zero {N : ℕ} (ω : Path N) : lev 0 ω = 0 := by
  simp [lev]

private lemma lev_succ {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    lev (i + 1) ω = lev i ω + if ω ⟨i, hi⟩ = true then 1 else 0 := by
  unfold lev
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i ∧ ω m = true)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1 ∧ ω m = true)
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  by_cases hω : ω ⟨i, hi⟩ = true
  · rw [if_pos hω]
    have heq : S' = insert ⟨i, hi⟩ S := by
      ext m
      simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact Or.inr ⟨hlt, hmt⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hmt⟩)
        · exact ⟨Nat.lt_succ_self i, hω⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    rw [show S'.card = (insert ⟨i, hi⟩ S).card from congrArg Finset.card heq,
      Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hω, add_zero]
    have heq : S' = S := by
      ext m
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hm, hmt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
        · exact ⟨hlt, hmt⟩
        · exfalso
          have hm' : m = ⟨i, hi⟩ := Fin.ext heq
          subst hm'
          exact hω hmt
      · rintro ⟨hlt, hmt⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hmt⟩
    exact congrArg Finset.card heq

private lemma lev_congr_histAtom {N : ℕ} {i j : ℕ} (hji : j ≤ i) {ω ω' : Path N}
    (h : ω' ∈ histAtom i ω) : lev j ω' = lev j ω := by
  unfold lev
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [← h m (lt_of_lt_of_le hm hji)]; exact hmt⟩
  · rintro ⟨hm, hmt⟩
    exact ⟨hm, by rw [h m (lt_of_lt_of_le hm hji)]; exact hmt⟩

private lemma exists_path_with_lev {N : ℕ} {i j : ℕ} (hji : j ≤ i) (hiN : i ≤ N) :
    ∃ ω : Path N, lev i ω = j := by
  refine ⟨fun m => decide ((m : ℕ) < j), ?_⟩
  unfold lev
  have himg : (Finset.univ.filter (fun m : Fin N => (m : ℕ) < i ∧ decide ((m : ℕ) < j) = true)).image
      Fin.val = Finset.range j := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_range]
    constructor
    · rintro ⟨m, ⟨_, hmj⟩, rfl⟩; exact hmj
    · intro hkj
      exact ⟨⟨k, by omega⟩, ⟨by simp; omega, hkj⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

private lemma X_eq_iff_lev_eq {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {i : ℕ} (hi : i ≤ N) (ω₁ ω₂ : Path N) :
    X x i ω₁ = X x i ω₂ ↔ lev i ω₁ = lev i ω₂ := by
  constructor
  · intro h; exact (htree.1 i hi).injOn (lev_le i ω₁) (lev_le i ω₂) h
  · intro h; simp [X, h]

private lemma pathWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (ω : Path N) :
    0 < pathWeight r ω := by
  unfold pathWeight
  apply Finset.prod_pos
  intro m _
  have hrm := hr m.1 (lev m.1 ω) (lev_le m.1 ω) m.2
  split_ifs
  · exact hrm.1
  · linarith

private lemma prob_pos_of_mem {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    {A : Set (Path N)} {ω₀ : Path N} (hω₀ : ω₀ ∈ A) :
    0 < prob r A := by
  classical
  unfold prob
  apply Finset.sum_pos
  · intro ω _; exact pathWeight_pos hr ω
  · exact ⟨ω₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩⟩

private def prefixWeight {N : ℕ} (r : ℕ → ℕ → ℝ) (i : ℕ) (ω : Path N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N => (m : ℕ) < i),
    if ω m = true then r m (lev m ω) else 1 - r m (lev m ω)

private lemma prefixWeight_succ_update {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N)
    (ω : Path N) (b : Bool) :
    prefixWeight r (i + 1) (Function.update ω ⟨i, hi⟩ b) =
      (if b = true then r i (lev i ω) else 1 - r i (lev i ω)) * prefixWeight r i ω := by
  unfold prefixWeight
  let S := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i)
  let S' := Finset.univ.filter (fun m : Fin N => (m : ℕ) < i + 1)
  have hS' : S' = insert ⟨i, hi⟩ S := by
    ext m
    simp only [S', S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self i
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : ⟨i, hi⟩ ∉ S := by simp [S]
  have hmem_ha : Function.update ω ⟨i, hi⟩ b ∈ histAtom i ω := by
    intro m hm
    have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
    exact Function.update_of_ne hne b ω
  change (∏ m ∈ S', _) = _
  rw [hS', Finset.prod_insert hnotmem]
  have hlev_i : lev i (Function.update ω ⟨i, hi⟩ b) = lev i ω :=
    lev_congr_histAtom le_rfl hmem_ha
  simp only [Function.update_self, hlev_i]
  congr 1
  apply Finset.prod_congr rfl
  intro m hm
  have hm_lt : (m : ℕ) < i := (Finset.mem_filter.mp hm).2
  have hne : m ≠ ⟨i, hi⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
  have hlev_m : lev m.1 (Function.update ω ⟨i, hi⟩ b) = lev m.1 ω :=
    lev_congr_histAtom (le_of_lt hm_lt) hmem_ha
  simp [Function.update_of_ne hne, hlev_m]

private lemma histAtom_split {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) ∪
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false) := by
  ext ω'
  simp [histAtom]
  constructor
  · intro h
    cases hval : ω' ⟨i, hi⟩
    · right
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq; subst hm'; simpa using hval
    · left
      intro m hm
      rcases Nat.lt_or_eq_of_le hm with hlt | heq
      · rw [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)]
        exact h m hlt
      · have hm' : m = ⟨i, hi⟩ := Fin.ext heq; subst hm'; simpa using hval
  · rintro (h | h) m hm
    · have := h m (le_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this
    · have := h m (le_of_lt hm)
      rwa [Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega)] at this

private lemma histAtom_split_disjoint {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    Disjoint (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true))
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  rw [Set.disjoint_left]
  intro ω' h1 h2
  have ht := h1 ⟨i, hi⟩ (Nat.lt_succ_self i)
  have hf := h2 ⟨i, hi⟩ (Nat.lt_succ_self i)
  simp only [Function.update_self] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (hAB : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  classical
  unfold prob
  rw [← Finset.sum_union]
  · congr 1; ext ω; simp [Finset.mem_union, Finset.mem_filter]
  · rw [Finset.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.mp hAB (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2

private lemma prob_histAtom {N : ℕ} (r : ℕ → ℕ → ℝ) :
    ∀ d, d ≤ N → ∀ ω : Path N, prob r (histAtom (N - d) ω) = prefixWeight r (N - d) ω := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    classical
    simp only [Nat.sub_zero]
    have hha : histAtom N ω = {ω} := by
      ext ω'; simp only [histAtom, mem_singleton_iff]
      constructor
      · intro h; funext m; exact h m m.2
      · rintro rfl m _; rfl
    have hfilt : Finset.univ.filter (fun m : Fin N => (m : ℕ) < N) = Finset.univ := by
      ext m; simp
    unfold prob prefixWeight
    rw [hha, hfilt]
    simp [Finset.sum_filter, pathWeight]
  | succ d ih =>
    intro hd ω
    have hi : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [histAtom_split hi ω, prob_union_disjoint r (histAtom_split_disjoint hi ω)]
    rw [hsucc, ih (by omega), ih (by omega), ← hsucc]
    rw [prefixWeight_succ_update r hi ω true, prefixWeight_succ_update r hi ω false]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

private lemma prob_histAtom_eq {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ≤ N) (ω : Path N) :
    prob r (histAtom i ω) = prefixWeight r i ω := by
  have h := prob_histAtom r (N - i) (by omega) ω
  have heq : N - (N - i) = i := by omega
  rwa [heq] at h

private lemma prob_univ {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (univ : Set (Path N)) = 1 := by
  have h := prob_histAtom_eq r (Nat.zero_le N) (fun _ => false)
  have hha : histAtom 0 (fun _ : Fin N => false) = univ := by ext ω; simp [histAtom]
  have hpw : prefixWeight r 0 (fun _ : Fin N => false) = 1 := by
    unfold prefixWeight
    have : Finset.univ.filter (fun m : Fin N => (m : ℕ) < 0) = ∅ := by ext m; simp
    rw [this, Finset.prod_empty]
  rwa [hha, hpw] at h

private lemma cexp_histAtom_step {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    {i : ℕ} (hi : i < N) (f : Path N → ℝ) (ω : Path N) :
    cexp r f (histAtom i ω) =
      r i (lev i ω) * cexp r f (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true)) +
      (1 - r i (lev i ω)) * cexp r f (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  classical
  let ωT := Function.update ω ⟨i, hi⟩ true
  let ωF := Function.update ω ⟨i, hi⟩ false
  have hsplit := histAtom_split hi ω
  have hdisj := histAtom_split_disjoint hi ω
  have hsum : ∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom i ω), pathWeight r ω' * f ω' =
      (∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωT), pathWeight r ω' * f ω') +
      (∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωF), pathWeight r ω' * f ω') := by
    rw [← Finset.sum_union]
    · congr 1; ext ω'; simp [hsplit, Finset.mem_union, Finset.mem_filter, ωT, ωF]
    · rw [Finset.disjoint_left]
      intro ω' h1 h2
      exact Set.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hpI : prob r (histAtom i ω) ≠ 0 :=
    ne_of_gt (prob_pos_of_mem hr (fun _ _ => rfl))
  have hpT : prob r (histAtom (i + 1) ωT) = r i (lev i ω) * prob r (histAtom i ω) := by
    rw [prob_histAtom_eq r (by omega), prob_histAtom_eq r (by omega),
      prefixWeight_succ_update r hi ω true]
    simp
  have hpF : prob r (histAtom (i + 1) ωF) = (1 - r i (lev i ω)) * prob r (histAtom i ω) := by
    rw [prob_histAtom_eq r (by omega), prob_histAtom_eq r (by omega),
      prefixWeight_succ_update r hi ω false]
    simp
  have hpT_ne : prob r (histAtom (i + 1) ωT) ≠ 0 :=
    ne_of_gt (prob_pos_of_mem hr (fun _ _ => rfl))
  have hpF_ne : prob r (histAtom (i + 1) ωF) ≠ 0 :=
    ne_of_gt (prob_pos_of_mem hr (fun _ _ => rfl))
  have hr_pos : r i (lev i ω) ≠ 0 := ne_of_gt (hr i (lev i ω) (lev_le i ω) hi).1
  have hr_sub : 1 - r i (lev i ω) ≠ 0 := ne_of_gt (sub_pos.mpr (hr i (lev i ω) (lev_le i ω) hi).2)
  unfold cexp
  rw [hsum, add_div]
  have h1 : (∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωT), pathWeight r ω' * f ω') /
      prob r (histAtom i ω) =
      r i (lev i ω) *
        ((∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωT), pathWeight r ω' * f ω') /
          prob r (histAtom (i + 1) ωT)) := by
    rw [hpT]; field_simp [hpI, hr_pos]
  have h2 : (∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωF), pathWeight r ω' * f ω') /
      prob r (histAtom i ω) =
      (1 - r i (lev i ω)) *
        ((∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom (i + 1) ωF), pathWeight r ω' * f ω') /
          prob r (histAtom (i + 1) ωF)) := by
    rw [hpF]; field_simp [hpI, hr_sub]
  rw [h1, h2]

private noncomputable def uGen (r : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, j => f j
  | d + 1, j =>
      r (n - (d + 1)) j * uGen r f n d (j + 1) + (1 - r (n - (d + 1)) j) * uGen r f n d j

private lemma cexp_lev_eq_uGen {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    (f : ℕ → ℝ) {n : ℕ} (hnN : n ≤ N) :
    ∀ d, d ≤ n → ∀ ω : Path N,
      cexp r (fun ω' => f (lev n ω')) (histAtom (n - d) ω) =
        uGen r f n d (lev (n - d) ω) := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    classical
    simp only [Nat.sub_zero, uGen]
    have hp : prob r (histAtom n ω) ≠ 0 := ne_of_gt (prob_pos_of_mem hr (fun _ _ => rfl))
    unfold cexp
    have hcongr : ∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom n ω),
        pathWeight r ω' * f (lev n ω') = prob r (histAtom n ω) * f (lev n ω) := by
      unfold prob
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ω' hω'
      rw [lev_congr_histAtom le_rfl (Finset.mem_filter.mp hω').2]
    rw [hcongr, mul_div_cancel_left₀ _ hp]
  | succ d ih =>
    intro hd ω
    have hi : n - (d + 1) < N := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    rw [cexp_histAtom_step hr hi _ ω, hsucc, ih (by omega), ih (by omega), ← hsucc]
    have hT : lev (n - (d + 1) + 1) (Function.update ω ⟨n - (d + 1), hi⟩ true) =
        lev (n - (d + 1)) ω + 1 := by
      rw [lev_succ hi]
      have hha : Function.update ω ⟨n - (d + 1), hi⟩ true ∈ histAtom (n - (d + 1)) ω := fun m hm =>
        Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _ _
      rw [lev_congr_histAtom le_rfl hha, Function.update_self]
      simp
    have hF : lev (n - (d + 1) + 1) (Function.update ω ⟨n - (d + 1), hi⟩ false) =
        lev (n - (d + 1)) ω := by
      rw [lev_succ hi]
      have hha : Function.update ω ⟨n - (d + 1), hi⟩ false ∈ histAtom (n - (d + 1)) ω := fun m hm =>
        Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _ _
      rw [lev_congr_histAtom le_rfl hha, Function.update_self]
      simp
    rw [hT, hF]
    rfl

private def truncPath {N : ℕ} (i : ℕ) (ω : Path N) : Path N :=
  fun m => if (m : ℕ) < i then ω m else false

private lemma lev_truncPath {N : ℕ} (i : ℕ) (ω : Path N) :
    lev i (truncPath i ω) = lev i ω := by
  unfold lev truncPath
  congr 1; ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, h⟩; rw [if_pos hm] at h; exact ⟨hm, h⟩
  · rintro ⟨hm, h⟩; exact ⟨hm, by rw [if_pos hm]; exact h⟩

private lemma cexp_node_eq_const {N : ℕ} {x p r : ℕ → ℕ → ℝ}
    (htree : IsBinomialTree N x p)
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1)
    {i : ℕ} (hi : i ≤ N) (f : Path N → ℝ) (c : ℝ) (ω₀ : Path N)
    (hconst : ∀ ω : Path N, X x i ω = X x i ω₀ → cexp r f (histAtom i ω) = c) :
    cexp r f {ω' : Path N | X x i ω' = X x i ω₀} = c := by
  classical
  let A : Set (Path N) := {ω' : Path N | X x i ω' = X x i ω₀}
  let S : Finset (Path N) := Finset.univ.filter (fun ω' => ω' ∈ A)
  let T : Finset (Path N) := S.image (truncPath i)
  have hfiber : ∀ π ∈ T,
      S.filter (fun ω' => truncPath i ω' = π) =
        Finset.univ.filter (fun ω' => ω' ∈ histAtom i π) := by
    intro π hπ
    rcases Finset.mem_image.mp hπ with ⟨ω₁, hω₁, rfl⟩
    have hω₁A : X x i ω₁ = X x i ω₀ := (Finset.mem_filter.mp hω₁).2
    ext ω'
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    change (X x i ω' = X x i ω₀ ∧ truncPath i ω' = truncPath i ω₁) ↔
      ∀ m : Fin N, (m : ℕ) < i → ω' m = truncPath i ω₁ m
    constructor
    · rintro ⟨_, htr⟩ m hm
      have := congrFun htr m
      simpa [truncPath, hm] using this
    · intro hha
      have htr : truncPath i ω' = truncPath i ω₁ := by
        funext m; simp only [truncPath]
        split_ifs with hm
        · have := hha m hm; simpa [truncPath, hm] using this
        · rfl
      refine ⟨?_, htr⟩
      rw [X_eq_iff_lev_eq htree hi, ← lev_truncPath i ω', htr, lev_truncPath i ω₁]
      exact (X_eq_iff_lev_eq htree hi _ _).mp hω₁A
  have hnum : ∑ ω' ∈ S, pathWeight r ω' * f ω' = c * prob r A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := truncPath i) (t := T)
      (fun ω' hω' => Finset.mem_image_of_mem _ hω')]
    have hterm : ∀ π ∈ T,
        ∑ ω' ∈ S.filter (fun ω' => truncPath i ω' = π), pathWeight r ω' * f ω' =
          c * prob r (histAtom i π) := by
      intro π hπ
      rw [hfiber π hπ]
      rcases Finset.mem_image.mp hπ with ⟨ω₁, hω₁, rfl⟩
      have hω₁A : X x i ω₁ = X x i ω₀ := (Finset.mem_filter.mp hω₁).2
      have hπA : X x i (truncPath i ω₁) = X x i ω₀ := by
        rw [X_eq_iff_lev_eq htree hi, lev_truncPath]
        exact (X_eq_iff_lev_eq htree hi _ _).mp hω₁A
      have hc := hconst (truncPath i ω₁) hπA
      have hp : prob r (histAtom i (truncPath i ω₁)) ≠ 0 :=
        ne_of_gt (prob_pos_of_mem hr (fun _ _ => rfl))
      unfold cexp at hc
      exact (div_eq_iff hp).mp hc
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    unfold prob
    change ∑ π ∈ T, ∑ ω' ∈ Finset.univ.filter (fun ω' => ω' ∈ histAtom i π), pathWeight r ω' =
      ∑ ω' ∈ S, pathWeight r ω'
    rw [← Finset.sum_fiberwise_of_maps_to (g := truncPath i) (t := T)
      (fun ω' hω' => Finset.mem_image_of_mem _ hω')]
    apply Finset.sum_congr rfl
    intro π hπ
    rw [hfiber π hπ]
  have hpA : prob r A ≠ 0 := ne_of_gt (prob_pos_of_mem hr (ω₀ := ω₀) (by simp [A]))
  unfold cexp
  change (∑ ω' ∈ S, pathWeight r ω' * f ω') / prob r A = c
  rw [hnum, mul_div_cancel_right₀ c hpA]

private lemma cexp_indicator_eq_cprob {N : ℕ} (r : ℕ → ℕ → ℝ) (A B : Set (Path N))
    [DecidablePred (· ∈ A)] :
    cexp r (fun ω => if ω ∈ A then 1 else 0) B = cprob r A B := by
  classical
  unfold cexp cprob prob
  congr 1
  simp only [Finset.sum_filter, mem_inter_iff]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

private noncomputable def ramp (a b : ℝ) (y : ℝ) : ℝ :=
  if y ≤ a then 0 else if y ≤ b then (y - a) / (b - a) else 1

private lemma ramp_InI {a b : ℝ} (hab : a < b) : InI (ramp a b) := by
  have hdenom : 0 < b - a := sub_pos.mpr hab
  let lin : ℝ → ℝ := fun y => (y - a) / (b - a)
  have hlin_cont : Continuous lin := by unfold lin; fun_prop
  have hlin_mono : Monotone lin := fun y₁ y₂ hy =>
    div_le_div_of_nonneg_right (sub_le_sub_right hy a) (le_of_lt hdenom)
  have hlin_a : lin a = 0 := by simp [lin]
  have hlin_b : lin b = 1 := by simp [lin, div_self (ne_of_gt hdenom)]
  have hcont_r : Continuous (fun y => if y ≤ b then lin y else 1) :=
    Continuous.if_le hlin_cont continuous_const continuous_id continuous_const
      (fun y hy => by rw [hy, hlin_b])
  have hcont : Continuous (ramp a b) :=
    Continuous.if_le continuous_const hcont_r continuous_id continuous_const
      (fun y hy => by simp [hy, if_pos (le_of_lt hab)])
  have hmono : Monotone (ramp a b) := by
    intro y₁ y₂ hy
    unfold ramp
    by_cases h1 : y₁ ≤ a
    · rw [if_pos h1]
      split_ifs with h2 h2'
      · exact le_rfl
      · exact div_nonneg (by linarith) (le_of_lt hdenom)
      · exact zero_le_one
    · rw [if_neg h1, if_neg (fun h => h1 (le_trans hy h))]
      by_cases h1' : y₁ ≤ b
      · rw [if_pos h1']
        by_cases h2' : y₂ ≤ b
        · rw [if_pos h2']; exact hlin_mono hy
        · rw [if_neg h2']; rw [← hlin_b]; exact hlin_mono h1'
      · rw [if_neg h1', if_neg (fun h => h1' (le_trans hy h))]
  have hnonneg : ∀ y, 0 ≤ ramp a b y := by
    intro y; unfold ramp; split_ifs with h1 h2
    · exact le_rfl
    · exact div_nonneg (by linarith) (le_of_lt hdenom)
    · exact zero_le_one
  have hbdd : BddAbove (range (ramp a b)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    unfold ramp; split_ifs with h1 h2
    · exact zero_le_one
    · rw [← hlin_b]; exact hlin_mono h2
    · exact le_rfl
  exact ⟨hcont, hmono, hnonneg, hbdd⟩

private lemma ramp_eq_zero {a b y : ℝ} (hy : y ≤ a) : ramp a b y = 0 := by simp [ramp, hy]

private lemma ramp_eq_one {a b y : ℝ} (hab : a < b) (hy : b ≤ y) : ramp a b y = 1 := by
  unfold ramp; rw [if_neg (by linarith)]
  split_ifs with h
  · rw [le_antisymm h hy, div_self (ne_of_gt (sub_pos.mpr hab))]
  · rfl

private lemma integral_one_step (c : ℝ) :
    ∫ y in Ioi (0 : ℝ), (if y ≤ 1 then c else 0) = c := by
  let f : ℝ → ℝ := fun y => if y ≤ 1 then c else 0
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext y; simp only [mem_union, mem_Ioi, mem_Ioc]; constructor
    · intro hy; by_cases h : y ≤ 1
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hy, _⟩ | hy)
      · exact hy
      · linarith
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, mem_Ioi.mp h2]
  have hf_Ioc : EqOn f (fun _ => c) (Ioc 0 1) := fun y hy => by simp [f, hy.2]
  have hf_Ioi : EqOn f (fun _ => (0 : ℝ)) (Ioi 1) := fun y hy => by
    simp [f, not_le.mpr (mem_Ioi.mp hy)]
  have hint1 : IntegrableOn f (Ioc 0 1) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_Ioc.symm measurableSet_Ioc
  have hint2 : IntegrableOn f (Ioi 1) volume :=
    (integrableOn_zero (μ := volume) (s := Ioi 1)).congr_fun hf_Ioi.symm measurableSet_Ioi
  change ∫ y in Ioi (0 : ℝ), f y = c
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  rw [setIntegral_congr_fun measurableSet_Ioc hf_Ioc,
    setIntegral_congr_fun measurableSet_Ioi hf_Ioi, integral_zero, add_zero]
  simp [Real.volume_real_Ioc_of_le zero_le_one]

private lemma isDistortion_id : IsDistortion id :=
  ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩

theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ) :
    (∃ Φ : ℕ → ℕ → ℝ → ℝ → ℝ, IsDynamicDistortion N Φ ∧ IsTimeConsistent N x p Φ ∧
      InitialCondition N x φ Φ ∧ Satisfies317 N x p φ Φ ∧ Satisfies312 N x p φ Φ) ∧
    ∀ Ψ : ℕ → ℕ → ℝ → ℝ → ℝ, IsDynamicDistortion N Ψ → IsTimeConsistent N x p Ψ →
      InitialCondition N x φ Ψ → Satisfies317 N x p φ Ψ ∧ Satisfies312 N x p φ Ψ := by
  classical
  let q := qPlus N x p φ
  have hq : ∀ i j, j ≤ i → i < N → 0 < q i j ∧ q i j < 1 :=
    q_mem_Ioo N x p φ htree hφ h314
  constructor
  · -- Part 1: Existence of Φ
    let fInterp : ℕ → ℕ → ℕ → ℝ → ℝ := fun s t j =>
      if h : s < t ∧ t ≤ N ∧ j ≤ s then
        Classical.choose (exists_distortion_interp N x p φ htree hφ h314 s t j h.1 h.2.1 h.2.2)
      else id
    have hfInterp_dist : ∀ s t j, s < t → t ≤ N → j ≤ s → IsDistortion (fInterp s t j) := by
      intro s t j hst htN hjs
      simp only [fInterp, hst, htN, hjs, and_self, ↓reduceDIte]
      exact (Classical.choose_spec
        (exists_distortion_interp N x p φ htree hφ h314 s t j hst htN hjs)).1
    have hfInterp_317 : ∀ s t j k, s < t → t ≤ N → j ≤ s → k ≤ t →
        fInterp s t j (cprob p {ω : Path N | x t k ≤ X x t ω} {ω : Path N | X x s ω = x s j}) =
          cprob q {ω : Path N | x t k ≤ X x t ω} {ω : Path N | X x s ω = x s j} := by
      intro s t j k hst htN hjs hkt
      simp only [fInterp, hst, htN, hjs, and_self, ↓reduceDIte]
      exact (Classical.choose_spec
        (exists_distortion_interp N x p φ htree hφ h314 s t j hst htN hjs)).2 k hkt
    let Φ : ℕ → ℕ → ℝ → ℝ → ℝ := fun s t y u =>
      if s = 0 then φ t u
      else if hj : ∃ j, j ≤ s ∧ y = x s j then fInterp s t (Classical.choose hj) u
      else u
    have hΦ_dyn : IsDynamicDistortion N Φ := by
      intro s t hst htN
      constructor
      · by_cases hs0 : s = 0
        · subst hs0
          have hcont : ContinuousOn (fun z : ℝ × ℝ => φ t z.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
            (hφ t (by omega) htN).1.comp continuous_snd.continuousOn (fun z hz => hz.2)
          have hms : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
            MeasurableSet.univ.prod measurableSet_Icc
          simpa [Φ] using (hcont.aemeasurable hms).nullMeasurable
        · let E : Set (ℝ × ℝ) := ⋃ j ∈ Finset.range (s + 1), ({x s j} : Set ℝ) ×ˢ (univ : Set ℝ)
          have hE_zero : (volume : Measure (ℝ × ℝ)) E = 0 := by
            have hbi : (volume : Measure (ℝ × ℝ)) E ≤
                ∑ j ∈ Finset.range (s + 1), (volume : Measure (ℝ × ℝ)) ({x s j} ×ˢ (univ : Set ℝ)) :=
              measure_biUnion_finset_le _ _
            have hterm : ∀ j ∈ Finset.range (s + 1),
                (volume : Measure (ℝ × ℝ)) ({x s j} ×ˢ (univ : Set ℝ)) = 0 := by
              intro j _
              rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
            rw [Finset.sum_eq_zero hterm] at hbi
            exact nonpos_iff_eq_zero.mp hbi
          have hE_rest : ((volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ Icc (0 : ℝ) 1)) E = 0 :=
            nonpos_iff_eq_zero.mp (le_trans (Measure.restrict_apply_le _ _) (le_of_eq hE_zero))
          have hae : (fun z : ℝ × ℝ => z.2) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict
              (univ ×ˢ Icc (0 : ℝ) 1)] (fun z : ℝ × ℝ => Φ s t z.1 z.2) := by
            filter_upwards [compl_mem_ae_iff.mpr hE_rest] with z hz
            simp only [Φ, hs0, ↓reduceIte]
            split_ifs with hj
            · exfalso
              apply hz
              rcases hj with ⟨j, hjs, hzx⟩
              exact mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hzx, mem_univ _⟩
            · rfl
          exact measurable_snd.nullMeasurable.congr hae
      · intro y
        by_cases hs0 : s = 0
        · subst hs0
          simpa [Φ] using hφ t (by omega) htN
        · simp only [Φ, hs0, ↓reduceIte]
          split_ifs with hj
          · exact hfInterp_dist s t (Classical.choose hj) hst htN (Classical.choose_spec hj).1
          · exact isDistortion_id
    have hΦ_init : InitialCondition N x φ Φ := by
      intro n _ _ u _; simp [Φ]
    have hΦ_317 : Satisfies317 N x p φ Φ := by
      intro i n j k hin hnN hji hkn
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j = 0 := Nat.le_zero.mp hji
        subst hj0
        have huniv : {ω : Path N | X x 0 ω = x 0 0} = univ := by
          ext ω; simp [X, lev_zero]
        simp only [Φ, ↓reduceIte, cprob, huniv, inter_univ, prob_univ, div_one]
        have h318 := eq_3_18 N x p φ htree hφ h314 n hnN k hkn
        have hn0 : n ≠ 0 := by omega
        simpa [phiExt, hn0] using h318
      · have hjex : ∃ j', j' ≤ i ∧ x i j = x i j' := ⟨j, hji, rfl⟩
        have hchoose : Classical.choose hjex = j := by
          have hspec := Classical.choose_spec hjex
          exact ((htree.1 i (by omega)).injOn hji hspec.1 hspec.2).symm
        simp only [Φ, hi0, ↓reduceIte, dif_pos hjex, hchoose]
        exact hfInterp_317 i n j k hin hnN hji hkn
    have hΦ_312 : Satisfies312 N x p φ Φ := by
      intro i n hin hnN g hg ω
      let j := lev i ω
      have hji : j ≤ i := lev_le i ω
      have hX : X x i ω = x i j := rfl
      rw [hX]
      exact condE_eq_condExpQ_of_eq_3_17 N x p φ htree hφ h314 Φ hΦ_dyn i n j hin hnN hji
        (fun k hk => hΦ_317 i n j k hin hnN hji hk) g hg ω hX
    have hΦ_TC : IsTimeConsistent N x p Φ :=
      tower_of_eq_3_12 N x p φ htree hφ h314 Φ hΦ_dyn hΦ_312
    exact ⟨Φ, hΦ_dyn, hΦ_TC, hΦ_init, hΦ_317, hΦ_312⟩
  · -- Part 2: Uniqueness for arbitrary Ψ
    intro Ψ hΨ hTC hinit
    have hΨ_312 : Satisfies312 N x p φ Ψ := by
      intro i n hin hnN g hg ω
      rw [uniqueness_condE N x p φ htree hφ h314 Ψ hΨ hTC hinit i n hin hnN g hg ω]
      have hL33 := lemma_3_3 N x p φ htree hφ h314 g hg n (by omega) hnN
      rw [hL33.2 i (by omega) ω]
      symm
      apply cexp_node_eq_const htree hq (by omega)
      intro ω₁ hω₁
      rw [hL33.2 i (by omega) ω₁, (X_eq_iff_lev_eq htree (by omega) ω₁ ω).mp hω₁]
    have hΨ_317 : Satisfies317 N x p φ Ψ := by
      intro i n j k hin hnN hji hkn
      rcases exists_path_with_lev (N := N) hji (by omega) with ⟨ω₀, hω₀⟩
      have hXω₀ : X x i ω₀ = x i j := by simp [X, hω₀]
      by_cases hk0 : k = 0
      · subst hk0
        have hsub : {ω : Path N | x n 0 ≤ X x n ω} = univ := by
          ext ω
          simp only [mem_univ, iff_true]
          change x n 0 ≤ x n (lev n ω)
          exact (htree.1 n hnN).monotoneOn (Nat.zero_le n) (lev_le n ω) (Nat.zero_le _)
        have hp_ne : prob p {ω : Path N | X x i ω = x i j} ≠ 0 :=
          ne_of_gt (prob_pos_of_mem htree.2 hXω₀)
        have hq_ne : prob (qPlus N x p φ) {ω : Path N | X x i ω = x i j} ≠ 0 :=
          ne_of_gt (prob_pos_of_mem hq hXω₀)
        simp only [cprob, hsub, univ_inter, div_self hp_ne, div_self hq_ne]
        exact (hΨ i n hin hnN).2 (x i j) |>.2.2.2
      · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hxk : x n (k - 1) < x n k :=
          htree.1 n hnN (show k - 1 ≤ n by omega) hkn (by omega)
        let g : ℝ → ℝ := ramp (x n (k - 1)) (x n k)
        have hg : InI g := ramp_InI hxk
        have hg_ind : ∀ ω : Path N,
            g (X x n ω) = if ω ∈ {ω' : Path N | x n k ≤ X x n ω'} then 1 else 0 := by
          intro ω
          change g (X x n ω) = if x n k ≤ X x n ω then 1 else 0
          split_ifs with hle
          · exact ramp_eq_one hxk hle
          · have hlt : lev n ω ≤ k - 1 := by
              have hnot : ¬ k ≤ lev n ω := fun hk' =>
                hle ((htree.1 n hnN).monotoneOn hkn (lev_le n ω) hk')
              omega
            apply ramp_eq_zero
            exact (htree.1 n hnN).monotoneOn (lev_le n ω) (show k - 1 ≤ n by omega) hlt
        have heq := hΨ_312 i n hin hnN g hg ω₀
        rw [hXω₀] at heq
        -- Compute RHS of heq = cprob q {x n k ≤ X x n} {X x i = x i j}
        have hRHS : cexp q (fun ω' => g (X x n ω')) {ω' : Path N | X x i ω' = x i j} =
            cprob q {ω' : Path N | x n k ≤ X x n ω'} {ω' : Path N | X x i ω' = x i j} := by
          have hfn : (fun ω' : Path N => g (X x n ω')) =
              fun ω' => if ω' ∈ {ω'' : Path N | x n k ≤ X x n ω''} then 1 else 0 :=
            funext hg_ind
          rw [hfn]
          exact cexp_indicator_eq_cprob q _ _
        -- Compute LHS of heq = Ψ i n (x i j) (cprob p {x n k ≤ X x n} (histAtom i ω₀))
        have hLHS : condE x p Ψ i n (fun ω' => g (X x n ω')) ω₀ =
            Ψ i n (x i j) (cprob p {ω' : Path N | x n k ≤ X x n ω'} (histAtom i ω₀)) := by
          unfold condE
          rw [hXω₀]
          have hdist := (hΨ i n hin hnN).2 (x i j)
          have hcongr : EqOn
              (fun y : ℝ => Ψ i n (x i j)
                (cprob p {ω' | y ≤ g (X x n ω')} (histAtom i ω₀)))
              (fun y : ℝ => if y ≤ 1 then
                Ψ i n (x i j) (cprob p {ω' | x n k ≤ X x n ω'} (histAtom i ω₀)) else 0) (Ioi 0) := by
            intro y hy
            dsimp only
            have hy_pos : 0 < y := mem_Ioi.mp hy
            by_cases hy1 : y ≤ 1
            · rw [if_pos hy1]
              have hset : {ω' : Path N | y ≤ g (X x n ω')} = {ω' : Path N | x n k ≤ X x n ω'} := by
                ext ω'
                change y ≤ g (X x n ω') ↔ x n k ≤ X x n ω'
                rw [hg_ind]
                change y ≤ (if x n k ≤ X x n ω' then 1 else 0) ↔ x n k ≤ X x n ω'
                split_ifs with h
                · exact ⟨fun _ => h, fun _ => hy1⟩
                · exact ⟨fun hy0 => absurd hy0 (not_le.mpr hy_pos), fun hh => absurd hh h⟩
              rw [hset]
            · rw [if_neg hy1]
              have hset : {ω' : Path N | y ≤ g (X x n ω')} = ∅ := by
                ext ω'
                simp only [mem_empty_iff_false, iff_false]
                change ¬ y ≤ g (X x n ω')
                rw [hg_ind]
                split_ifs <;> linarith
              have hp0 : prob p (∅ : Set (Path N)) = 0 := by simp [prob]
              simp only [cprob, hset, empty_inter, hp0, zero_div, hdist.2.2.1]
          rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_one_step]
        -- Markov property under p: cprob p {x n k ≤ X x n} (histAtom i ω₀) = cprob p {x n k ≤ X x n} {X x i = x i j}
        have hmarkov : cprob p {ω' : Path N | x n k ≤ X x n ω'} (histAtom i ω₀) =
            cprob p {ω' : Path N | x n k ≤ X x n ω'} {ω' : Path N | X x i ω' = x i j} := by
          let f : ℕ → ℝ := fun m => if k ≤ m then 1 else 0
          have hfn : (fun ω' : Path N => f (lev n ω')) =
              fun ω' => if ω' ∈ {ω'' : Path N | x n k ≤ X x n ω''} then 1 else 0 := by
            funext ω'
            change (if k ≤ lev n ω' then (1 : ℝ) else 0) = if x n k ≤ x n (lev n ω') then 1 else 0
            have hiff : k ≤ lev n ω' ↔ x n k ≤ x n (lev n ω') :=
              ((htree.1 n hnN).le_iff_le hkn (lev_le n ω')).symm
            simp [hiff]
          have h1 : cprob p {ω' : Path N | x n k ≤ X x n ω'} (histAtom i ω₀) =
              uGen p f n (n - i) j := by
            rw [← cexp_indicator_eq_cprob p, ← hfn]
            have h := cexp_lev_eq_uGen htree.2 f hnN (n - i) (by omega) ω₀
            have heqi : n - (n - i) = i := by omega
            rwa [heqi, hω₀] at h
          have h2 : cprob p {ω' : Path N | x n k ≤ X x n ω'} {ω' : Path N | X x i ω' = x i j} =
              uGen p f n (n - i) j := by
            rw [← cexp_indicator_eq_cprob p, ← hfn, ← hXω₀]
            apply cexp_node_eq_const htree htree.2 (by omega)
            intro ω₁ hω₁
            have h := cexp_lev_eq_uGen htree.2 f hnN (n - i) (by omega) ω₁
            have heqi : n - (n - i) = i := by omega
            rw [heqi, (X_eq_iff_lev_eq htree (by omega) ω₁ ω₀).mp hω₁, hω₀] at h
            exact h
          rw [h1, h2]
        rw [hLHS, hRHS, hmarkov] at heq
        exact heq
    exact ⟨hΨ_317, hΨ_312⟩
