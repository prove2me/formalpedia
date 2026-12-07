-- Prove2me | solution 1 for DistortedCondExp.condE_eq_condExpQ_of_eq_3_17
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T17:29:25.532663+00:00
-- url     : https://prove2.me/submissions/f8946283-71a9-4287-a1ac-31140d2c40cb

import Mathlib
import Definitions.hex_f3.hex_71.Def_DistortedCondExp_Distortion
import Definitions.hex_cc.hex_c3.Def_DistortedCondExp_Tree
import Definitions.hex_b3.hex_04.Def_DistortedCondExp_Dynamic
import Theorems.hex_4f.hex_f0.Thm_DistortedCondExp_q_mem_Ioo
import Theorems.hex_ed.hex_b5.Thm_DistortedCondExp_proposition_2_5_i

open MeasureTheory Set
open DistortedCondExp

private lemma lev_le {N : ℕ} (i : ℕ) (ω : Path N) : lev i ω ≤ i := by
  unfold lev
  have hsub : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) ⊆
      Finset.univ.filter fun m : Fin N => (m : ℕ) < i := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact hm.1
  calc
    (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true).card
        ≤ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i).card := Finset.card_le_card hsub
    _ ≤ (Finset.range i).card := by
      refine Finset.card_le_card_of_injOn (fun m : Fin N => (m : ℕ)) ?_ ?_
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at hm ⊢
        exact hm
      · intro m₁ _ m₂ _ h
        exact Fin.ext h
    _ = i := Finset.card_range i

private lemma lev_congr {N : ℕ} {i : ℕ} {ω₁ ω₂ : Path N}
    (h : ∀ m : Fin N, (m : ℕ) < i → ω₁ m = ω₂ m) : lev i ω₁ = lev i ω₂ := by
  unfold lev
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hm, hw⟩ <;> refine ⟨hm, ?_⟩
  · rw [← h m hm]; exact hw
  · rw [h m hm]; exact hw

private lemma lev_succ {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    lev (i + 1) ω = lev i ω + if ω ⟨i, hi⟩ = true then 1 else 0 := by
  unfold lev
  by_cases hω : ω ⟨i, hi⟩ = true
  · simp only [hω, ↓reduceIte]
    have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i + 1 ∧ ω m = true) =
        insert ⟨i, hi⟩ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hw⟩
        by_cases hEq : (m : ℕ) = i
        · exact Or.inl hEq
        · exact Or.inr ⟨by omega, hw⟩
      · rintro (hEq | ⟨hlt, hw⟩)
        · refine ⟨by omega, ?_⟩
          have : m = ⟨i, hi⟩ := Fin.ext hEq
          rw [this]; exact hω
        · exact ⟨by omega, hw⟩
    have hnotmem : (⟨i, hi⟩ : Fin N) ∉
        Finset.univ.filter fun m : Fin N => (m : ℕ) < i ∧ ω m = true := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · rw [if_neg hω, add_zero]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hw⟩
      refine ⟨?_, hw⟩
      by_contra hge
      have hEq : m = ⟨i, hi⟩ := Fin.ext (show (m : ℕ) = i by omega)
      rw [hEq] at hw
      exact hω hw
    · rintro ⟨hlt, hw⟩
      exact ⟨by omega, hw⟩

private def prefixWeight (r : ℕ → ℕ → ℝ) {N : ℕ} (i : ℕ) (ω : Path N) : ℝ :=
  ∏ m ∈ Finset.univ.filter (fun m : Fin N => (m : ℕ) < i),
    if ω m = true then r m (lev m ω) else 1 - r m (lev m ω)

private lemma pathWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (ω : Path N) :
    0 < pathWeight r ω := by
  unfold pathWeight
  refine Finset.prod_pos fun m _ => ?_
  have hrm := hr m (lev m ω) (lev_le m ω) m.isLt
  split_ifs
  · exact hrm.1
  · linarith

private lemma prefixWeight_pos {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (i : ℕ) (ω : Path N) :
    0 < prefixWeight r i ω := by
  unfold prefixWeight
  refine Finset.prod_pos fun m _ => ?_
  have hrm := hr m (lev m ω) (lev_le m ω) m.isLt
  split_ifs
  · exact hrm.1
  · linarith

private lemma prefixWeight_succ {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i < N) (ω : Path N) :
    prefixWeight r (i + 1) ω =
      prefixWeight r i ω * (if ω ⟨i, hi⟩ = true then r i (lev i ω) else 1 - r i (lev i ω)) := by
  unfold prefixWeight
  have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < i + 1) =
      insert ⟨i, hi⟩ (Finset.univ.filter fun m : Fin N => (m : ℕ) < i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem : (⟨i, hi⟩ : Fin N) ∉ Finset.univ.filter fun m : Fin N => (m : ℕ) < i := by
    simp
  rw [hset, Finset.prod_insert hnotmem, mul_comm]

private lemma prefixWeight_congr {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} {ω₁ ω₂ : Path N}
    (h : ∀ m : Fin N, (m : ℕ) < i → ω₁ m = ω₂ m) :
    prefixWeight r i ω₁ = prefixWeight r i ω₂ := by
  unfold prefixWeight
  refine Finset.prod_congr rfl fun m hm => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  rw [h m hm, lev_congr (fun m' hm' => h m' (lt_trans hm' hm))]

private lemma prefixWeight_N {N : ℕ} (r : ℕ → ℕ → ℝ) (ω : Path N) :
    prefixWeight r N ω = pathWeight r ω := by
  unfold prefixWeight pathWeight
  have hset : (Finset.univ.filter fun m : Fin N => (m : ℕ) < N) = Finset.univ := by
    ext m; simp
  rw [hset]

private lemma histAtom_N {N : ℕ} (ω : Path N) : histAtom N ω = {ω} := by
  ext ω'
  simp only [histAtom, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · intro h; funext m; exact h m m.isLt
  · rintro rfl m _; rfl

private lemma histAtom_split {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    histAtom i ω =
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true) ∪
      histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false) := by
  ext ω'
  simp only [histAtom, mem_union, mem_ofPred_eq]
  constructor
  · intro h
    cases hval : ω' ⟨i, hi⟩
    · right
      intro m hm
      by_cases hEq : m = ⟨i, hi⟩
      · subst hEq; simp [hval]
      · have hlt : (m : ℕ) < i := by
          have : (m : ℕ) ≠ i := fun heq => hEq (Fin.ext heq)
          omega
        simp [Function.update, hEq, h m hlt]
    · left
      intro m hm
      by_cases hEq : m = ⟨i, hi⟩
      · subst hEq; simp [hval]
      · have hlt : (m : ℕ) < i := by
          have : (m : ℕ) ≠ i := fun heq => hEq (Fin.ext heq)
          omega
        simp [Function.update, hEq, h m hlt]
  · rintro (h | h) m hm
    · have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
      have := h m (Nat.lt_succ_of_lt hm)
      simpa [Function.update, hne] using this
    · have hne : m ≠ ⟨i, hi⟩ := fun heq => by simp [heq] at hm
      have := h m (Nat.lt_succ_of_lt hm)
      simpa [Function.update, hne] using this

private lemma histAtom_disjoint {N : ℕ} {i : ℕ} (hi : i < N) (ω : Path N) :
    Disjoint
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ true))
      (histAtom (i + 1) (Function.update ω ⟨i, hi⟩ false)) := by
  rw [Set.disjoint_left]
  intro ω' h1 h2
  have ht := h1 ⟨i, hi⟩ (Nat.lt_succ_self i)
  have hf := h2 ⟨i, hi⟩ (Nat.lt_succ_self i)
  simp only [Function.update_self] at ht hf
  rw [ht] at hf
  exact Bool.noConfusion hf

private lemma prob_union_disjoint {N : ℕ} (r : ℕ → ℕ → ℝ) {A B : Set (Path N)}
    (h : Disjoint A B) : prob r (A ∪ B) = prob r A + prob r B := by
  unfold prob
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B
  · exact False.elim (Set.disjoint_left.mp h hA hB)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

private lemma prob_singleton {N : ℕ} (r : ℕ → ℕ → ℝ) (ω : Path N) :
    prob r {ω} = pathWeight r ω := by
  unfold prob
  simp only [Finset.sum_filter, mem_singleton_iff]
  simp

private lemma prob_empty {N : ℕ} (r : ℕ → ℕ → ℝ) : prob r (∅ : Set (Path N)) = 0 := by
  unfold prob
  simp only [Finset.sum_filter]
  simp

private lemma prob_nonneg {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) (A : Set (Path N)) :
    0 ≤ prob r A := by
  unfold prob
  refine Finset.sum_nonneg fun ω _ => le_of_lt (pathWeight_pos hr ω)

open Classical in
private lemma prob_pos_of_mem {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ i j, j ≤ i → i < N → 0 < r i j ∧ r i j < 1) {A : Set (Path N)} {ω₀ : Path N}
    (hω₀ : ω₀ ∈ A) : 0 < prob r A := by
  unfold prob
  simp only [Finset.sum_filter]
  have hle : (if ω₀ ∈ A then pathWeight r ω₀ else 0) ≤
      ∑ ω : Path N, if ω ∈ A then pathWeight r ω else 0 := by
    refine Finset.single_le_sum (f := fun ω : Path N => if ω ∈ A then pathWeight r ω else 0)
      (fun ω _ => ?_) (Finset.mem_univ ω₀)
    split_ifs
    · exact le_of_lt (pathWeight_pos hr ω)
    · exact le_rfl
  rw [if_pos hω₀] at hle
  exact lt_of_lt_of_le (pathWeight_pos hr ω₀) hle

private lemma prob_histAtom {N : ℕ} (r : ℕ → ℕ → ℝ) :
    ∀ d, d ≤ N → ∀ ω : Path N, prob r (histAtom (N - d) ω) = prefixWeight r (N - d) ω := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    simp only [Nat.sub_zero]
    rw [histAtom_N, prob_singleton, prefixWeight_N]
  | succ d ih =>
    intro hd ω
    have hi : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    rw [histAtom_split hi ω, prob_union_disjoint r (histAtom_disjoint hi ω)]
    rw [hsucc, ih (by omega), ih (by omega), ← hsucc]
    rw [prefixWeight_succ r hi, prefixWeight_succ r hi]
    simp only [Function.update_self, ↓reduceIte, Bool.false_eq_true]
    have hcongrT : ∀ m : Fin N, (m : ℕ) < N - (d + 1) →
        Function.update ω ⟨N - (d + 1), hi⟩ true m = ω m := by
      intro m hm
      have hne : m ≠ ⟨N - (d + 1), hi⟩ := fun heq => by simp [heq] at hm
      simp [hne]
    have hcongrF : ∀ m : Fin N, (m : ℕ) < N - (d + 1) →
        Function.update ω ⟨N - (d + 1), hi⟩ false m = ω m := by
      intro m hm
      have hne : m ≠ ⟨N - (d + 1), hi⟩ := fun heq => by simp [heq] at hm
      simp [hne]
    rw [prefixWeight_congr r hcongrT, prefixWeight_congr r hcongrF,
      lev_congr hcongrT, lev_congr hcongrF]
    ring

private lemma prob_histAtom_of_le {N : ℕ} (r : ℕ → ℕ → ℝ) {i : ℕ} (hi : i ≤ N) (ω : Path N) :
    prob r (histAtom i ω) = prefixWeight r i ω := by
  have hEq : N - (N - i) = i := by omega
  rw [← hEq, prob_histAtom r (N - i) (Nat.sub_le N i) ω]

private noncomputable def survRec (r : ℕ → ℕ → ℝ) (n k : ℕ) : ℕ → ℕ → ℝ
  | 0, j => if k ≤ j then 1 else 0
  | d + 1, j =>
      r (n - (d + 1)) j * survRec r n k d (j + 1) +
        (1 - r (n - (d + 1)) j) * survRec r n k d j

private lemma prob_inter_histAtom_survRec {N : ℕ} {r : ℕ → ℕ → ℝ}
    (n k : ℕ) (hnN : n ≤ N) :
    ∀ d, d ≤ n → ∀ ω : Path N,
      prob r ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom (n - d) ω) =
        survRec r n k d (lev (n - d) ω) * prob r (histAtom (n - d) ω) := by
  intro d
  induction d with
  | zero =>
    intro _ ω
    simp only [Nat.sub_zero, survRec]
    by_cases hk : k ≤ lev n ω
    · simp only [hk, ↓reduceIte, one_mul]
      congr 1
      ext ω'
      simp only [mem_inter_iff, mem_ofPred_eq, and_iff_right_iff_imp]
      intro hmem
      rw [lev_congr hmem]
      exact hk
    · simp only [hk, ↓reduceIte, zero_mul]
      have hempty : {ω' : Path N | k ≤ lev n ω'} ∩ histAtom n ω = ∅ := by
        ext ω'
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hle hmem
        rw [lev_congr hmem] at hle
        exact hk hle
      rw [hempty, prob_empty]
  | succ d ih =>
    intro hd ω
    set i := n - (d + 1)
    have hi_lt_n : i < n := by omega
    have hi_lt_N : i < N := lt_of_lt_of_le hi_lt_n hnN
    have hsucc : i + 1 = n - d := by omega
    set ωT := Function.update ω ⟨i, hi_lt_N⟩ true
    set ωF := Function.update ω ⟨i, hi_lt_N⟩ false
    have hcongrT : ∀ m : Fin N, (m : ℕ) < i → ωT m = ω m := by
      intro m hm
      have hne : m ≠ ⟨i, hi_lt_N⟩ := fun heq => by simp [heq] at hm
      simp [ωT, hne]
    have hcongrF : ∀ m : Fin N, (m : ℕ) < i → ωF m = ω m := by
      intro m hm
      have hne : m ≠ ⟨i, hi_lt_N⟩ := fun heq => by simp [heq] at hm
      simp [ωF, hne]
    have hsplit : {ω' : Path N | k ≤ lev n ω'} ∩ histAtom i ω =
        ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom (i + 1) ωT) ∪
        ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom (i + 1) ωF) := by
      rw [histAtom_split hi_lt_N ω, inter_union_distrib_left]
    have hdisj : Disjoint
        ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom (i + 1) ωT)
        ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom (i + 1) ωF) :=
      (histAtom_disjoint hi_lt_N ω).mono inter_subset_right inter_subset_right
    rw [hsplit, prob_union_disjoint r hdisj, hsucc, ih (by omega) ωT, ih (by omega) ωF, ← hsucc]
    have hlevT : lev (i + 1) ωT = lev i ω + 1 := by
      rw [lev_succ hi_lt_N ωT]; simp [ωT, lev_congr hcongrT]
    have hlevF : lev (i + 1) ωF = lev i ω := by
      rw [lev_succ hi_lt_N ωF]; simp [ωF, lev_congr hcongrF]
    rw [hlevT, hlevF]
    rw [prob_histAtom_of_le r (by omega) ωT, prob_histAtom_of_le r (by omega) ωF,
      prob_histAtom_of_le r (le_of_lt hi_lt_N) ω,
      prefixWeight_succ r hi_lt_N ωT, prefixWeight_succ r hi_lt_N ωF]
    simp only [ωT, ωF, Function.update_self, ↓reduceIte, Bool.false_eq_true, survRec]
    rw [prefixWeight_congr r hcongrT, prefixWeight_congr r hcongrF,
      lev_congr hcongrT, lev_congr hcongrF]
    change _ = (r i (lev i ω) * survRec r n k d (lev i ω + 1) +
      (1 - r i (lev i ω)) * survRec r n k d (lev i ω)) * prefixWeight r i ω
    ring

private def pref {N : ℕ} {i : ℕ} (hi : i ≤ N) (ω : Path N) : Fin i → Bool :=
  fun m => ω ⟨m, lt_of_lt_of_le m.isLt hi⟩

private def padPath (N : ℕ) (i : ℕ) (π : Fin i → Bool) : Path N :=
  fun m => if h : (m : ℕ) < i then π ⟨m, h⟩ else false

private lemma pref_eq_iff_mem_histAtom {N : ℕ} {i : ℕ} (hi : i ≤ N) (π : Fin i → Bool)
    (ω : Path N) : pref hi ω = π ↔ ω ∈ histAtom i (padPath N i π) := by
  constructor
  · intro h m hm
    have := congrFun h ⟨m, hm⟩
    simpa [pref, padPath, hm] using this
  · intro h
    funext m
    have := h ⟨m, lt_of_lt_of_le m.isLt hi⟩ m.isLt
    simpa [pref, padPath, m.isLt] using this

private lemma cprob_histAtom_eq_node {N : ℕ} {r : ℕ → ℕ → ℝ}
    (hr : ∀ m l, l ≤ m → m < N → 0 < r m l ∧ r m l < 1)
    {i n j k : ℕ} (hin : i ≤ n) (hnN : n ≤ N) {ω : Path N} (hω : lev i ω = j) :
    cprob r {ω' : Path N | k ≤ lev n ω'} (histAtom i ω) =
      cprob r {ω' : Path N | k ≤ lev n ω'} {ω' : Path N | lev i ω' = j} := by
  classical
  have hiN : i ≤ N := le_trans hin hnN
  have hsub : n - (n - i) = i := by omega
  have h1 : prob r ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom i ω) =
      survRec r n k (n - i) j * prob r (histAtom i ω) := by
    have h := prob_inter_histAtom_survRec (r := r) n k hnN (n - i) (Nat.sub_le n i) ω
    rw [hsub, hω] at h
    exact h
  have hpos_atom : 0 < prob r (histAtom i ω) := by
    rw [prob_histAtom_of_le r hiN ω]
    exact prefixWeight_pos hr i ω
  have hL : cprob r {ω' : Path N | k ≤ lev n ω'} (histAtom i ω) = survRec r n k (n - i) j := by
    unfold cprob
    rw [h1, mul_div_cancel_right₀ _ (ne_of_gt hpos_atom)]
  have hprob_inter : prob r ({ω' : Path N | k ≤ lev n ω'} ∩ {ω' : Path N | lev i ω' = j}) =
      ∑ π ∈ Finset.univ.filter (fun π : Fin i → Bool => lev i (padPath N i π) = j),
        prob r ({ω' : Path N | k ≤ lev n ω'} ∩ histAtom i (padPath N i π)) := by
    unfold prob
    simp only [Finset.sum_filter]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := pref hiN)]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : lev i (padPath N i π) = j
    · simp only [hπ, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hpref : pref hiN ω' = π
      · have hmem : ω' ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hiN π ω').mp hpref
        have hlev : lev i ω' = j := by rw [lev_congr hmem, hπ]
        simp [hpref, hmem, hlev]
      · have hnotmem : ω' ∉ histAtom i (padPath N i π) := by
          rwa [← pref_eq_iff_mem_histAtom hiN π ω']
        simp [hpref, hnotmem]
    · simp only [hπ, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω' hω' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
      have hmem : ω' ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hiN π ω').mp hω'
      have hne : lev i ω' ≠ j := by rw [lev_congr hmem]; exact hπ
      simp [hne]
  have hprob_node : prob r {ω' : Path N | lev i ω' = j} =
      ∑ π ∈ Finset.univ.filter (fun π : Fin i → Bool => lev i (padPath N i π) = j),
        prob r (histAtom i (padPath N i π)) := by
    unfold prob
    simp only [Finset.sum_filter]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := pref hiN)]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : lev i (padPath N i π) = j
    · simp only [hπ, ↓reduceIte]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω' _ => ?_
      by_cases hpref : pref hiN ω' = π
      · have hmem : ω' ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hiN π ω').mp hpref
        have hlev : lev i ω' = j := by rw [lev_congr hmem, hπ]
        simp [hpref, hmem, hlev]
      · have hnotmem : ω' ∉ histAtom i (padPath N i π) := by
          rwa [← pref_eq_iff_mem_histAtom hiN π ω']
        simp [hpref, hnotmem]
    · simp only [hπ, ↓reduceIte]
      refine Finset.sum_eq_zero fun ω' hω' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω'
      have hmem : ω' ∈ histAtom i (padPath N i π) := (pref_eq_iff_mem_histAtom hiN π ω').mp hω'
      have hne : lev i ω' ≠ j := by rw [lev_congr hmem]; exact hπ
      simp [hne]
  have h2 : prob r ({ω' : Path N | k ≤ lev n ω'} ∩ {ω' : Path N | lev i ω' = j}) =
      survRec r n k (n - i) j * prob r {ω' : Path N | lev i ω' = j} := by
    rw [hprob_inter, hprob_node, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π hπ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have h := prob_inter_histAtom_survRec (r := r) n k hnN (n - i) (Nat.sub_le n i) (padPath N i π)
    rw [hsub, hπ] at h
    exact h
  have hpos_node : 0 < prob r {ω' : Path N | lev i ω' = j} :=
    prob_pos_of_mem hr (show ω ∈ {ω' : Path N | lev i ω' = j} from hω)
  rw [hL]
  unfold cprob
  rw [h2, mul_div_cancel_right₀ _ (ne_of_gt hpos_node)]

private lemma X_eq_iff_lev_eq {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ i) (ω : Path N) :
    X x i ω = x i j ↔ lev i ω = j := by
  unfold X
  constructor
  · intro h; exact (htree.1 i hi).injOn (lev_le i ω) hj h
  · intro h; rw [h]

private lemma X_ge_iff_lev_ge {N : ℕ} {x p : ℕ → ℕ → ℝ} (htree : IsBinomialTree N x p)
    {n k : ℕ} (hn : n ≤ N) (hk : k ≤ n) (ω : Path N) :
    x n k ≤ X x n ω ↔ k ≤ lev n ω := by
  unfold X
  exact (htree.1 n hn).le_iff_le hk (lev_le n ω)

open Classical in
theorem solution (N : ℕ) (x p : ℕ → ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (htree : IsBinomialTree N x p) (hφ : ∀ n, 1 ≤ n → n ≤ N → IsDistortion (φ n))
    (h314 : Cond314 N x p φ)
    (Φ : ℕ → ℕ → ℝ → ℝ → ℝ) (hΦ : IsDynamicDistortion N Φ) :
    ∀ i n j, i < n → n ≤ N → j ≤ i →
      (∀ k, k ≤ n →
        Φ i n (x i j)
            (cprob p {ω : Path N | x n k ≤ X x n ω} {ω : Path N | X x i ω = x i j}) =
          cprob (qPlus N x p φ) {ω : Path N | x n k ≤ X x n ω}
            {ω : Path N | X x i ω = x i j}) →
      ∀ g : ℝ → ℝ, InI g → ∀ ω : Path N, X x i ω = x i j →
        condE x p Φ i n (fun ω' => g (X x n ω')) ω =
          cexp (qPlus N x p φ) (fun ω' => g (X x n ω')) {ω' : Path N | X x i ω' = x i j} := by
  intro i n j hin hnN hji h317 g hg ω hωX
  set q := qPlus N x p φ
  have hiN : i ≤ N := le_trans (le_of_lt hin) hnN
  have hω_lev : lev i ω = j := (X_eq_iff_lev_eq htree hiN hji ω).mp hωX
  have hΦ_dist : IsDistortion (Φ i n (x i j)) := (hΦ i n hin hnN).2 (x i j)
  letI : MeasurableSpace (Path N) := ⊤
  haveI : MeasurableSingletonClass (Path N) := ⟨fun _ => trivial⟩
  have hpos_atom : 0 < prob p (histAtom i ω) := by
    rw [prob_histAtom_of_le p hiN ω]
    exact prefixWeight_pos htree.2 i ω
  let w : Path N → ℝ := fun ω' =>
    if ω' ∈ histAtom i ω then pathWeight p ω' / prob p (histAtom i ω) else 0
  have hw_nonneg : ∀ ω', 0 ≤ w ω' := by
    intro ω'
    dsimp only [w]
    split_ifs
    · exact div_nonneg (le_of_lt (pathWeight_pos htree.2 ω')) (le_of_lt hpos_atom)
    · exact le_rfl
  let μ : Measure (Path N) := ∑ ω' : Path N, ENNReal.ofReal (w ω') • Measure.dirac ω'
  have hμ_apply : ∀ A : Set (Path N), μ A = ENNReal.ofReal (cprob p A (histAtom i ω)) := by
    intro A
    dsimp only [μ]
    rw [Measure.finsetSum_apply]
    have hA_meas : MeasurableSet A := trivial
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA_meas]
    have hterm : ∀ ω' : Path N,
        ENNReal.ofReal (w ω') * A.indicator 1 ω' =
          ENNReal.ofReal (if ω' ∈ A ∩ histAtom i ω then
            pathWeight p ω' / prob p (histAtom i ω) else 0) := by
      intro ω'
      by_cases hA : ω' ∈ A <;> by_cases hH : ω' ∈ histAtom i ω
      · simp [w, hA, hH]
      · simp [w, hA, hH]
      · rw [Set.indicator_of_notMem hA, mul_zero]; simp [hA]
      · rw [Set.indicator_of_notMem hA, mul_zero]; simp [hA]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω' _ => by
      split_ifs
      · exact div_nonneg (le_of_lt (pathWeight_pos htree.2 ω')) (le_of_lt hpos_atom)
      · exact le_rfl)]
    congr 1
    change (∑ ω' : Path N, if ω' ∈ A ∩ histAtom i ω then
        pathWeight p ω' / prob p (histAtom i ω) else 0) =
      prob p (A ∩ histAtom i ω) / prob p (histAtom i ω)
    rw [show prob p (A ∩ histAtom i ω) =
        ∑ ω' : Path N, if ω' ∈ A ∩ histAtom i ω then pathWeight p ω' else 0 by
      unfold prob; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    split_ifs <;> simp
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [hμ_apply Set.univ]
    have h1 : cprob p Set.univ (histAtom i ω) = 1 := by
      unfold cprob
      rw [Set.univ_inter, div_self (ne_of_gt hpos_atom)]
    rw [h1, ENNReal.ofReal_one]
  have hμ_real : ∀ A : Set (Path N), μ.real A = cprob p A (histAtom i ω) := by
    intro A
    rw [Measure.real_def, hμ_apply A, ENNReal.toReal_ofReal]
    unfold cprob
    exact div_nonneg (prob_nonneg htree.2 _) (le_of_lt hpos_atom)
  have hcondE_eq : condE x p Φ i n (fun ω' => g (X x n ω')) ω =
      distortedExp μ (Φ i n (x i j)) (fun ω' => g (X x n ω')) := by
    unfold condE distortedExp
    rw [hωX]
    congr 1
    ext y
    rw [hμ_real]
  rw [hcondE_eq]
  have hxv_strict : StrictMono (fun k : Fin (n + 1) => x n k) := by
    intro k₁ k₂ hlt
    exact htree.1 n hnN (Nat.lt_succ_iff.mp k₁.isLt) (Nat.lt_succ_iff.mp k₂.isLt) hlt
  have hmeas : Measurable (X x n : Path N → ℝ) := fun _ _ => trivial
  have hvals : ∀ ω' : Path N, ∃ k : Fin (n + 1), X x n ω' = x n k := fun ω' =>
    ⟨⟨lev n ω', Nat.lt_succ_of_le (lev_le n ω')⟩, rfl⟩
  have hprop := (proposition_2_5_i μ (Φ i n (x i j)) hΦ_dist).2 (n + 1)
    (fun k : Fin (n + 1) => x n k) (X x n) g hxv_strict hg hmeas hvals
  rw [hprop]
  set B : Set (Path N) := {ω' : Path N | X x i ω' = x i j}
  have hB_eq : B = {ω' : Path N | lev i ω' = j} := by
    ext ω'; exact X_eq_iff_lev_eq htree hiN hji ω'
  have hmarkov : ∀ k, k ≤ n →
      Φ i n (x i j) (μ.real {ω' : Path N | x n k ≤ X x n ω'}) =
        cprob q {ω' : Path N | x n k ≤ X x n ω'} B := by
    intro k hk
    rw [hμ_real]
    have hset : {ω' : Path N | x n k ≤ X x n ω'} = {ω' : Path N | k ≤ lev n ω'} := by
      ext ω'; exact X_ge_iff_lev_ge htree hnN hk ω'
    rw [hset, cprob_histAtom_eq_node htree.2 (le_of_lt hin) hnN hω_lev, ← hset, ← hB_eq]
    exact h317 k hk
  have hstep1 : (∑ k : Fin (n + 1), g (x n k) *
      (Φ i n (x i j) (μ.real {ω' : Path N | x n k ≤ X x n ω'}) -
        if h : (k : ℕ) + 1 < n + 1 then
          Φ i n (x i j) (μ.real {ω' : Path N | x n ((⟨(k : ℕ) + 1, h⟩ : Fin (n + 1)) : ℕ) ≤ X x n ω'})
        else Φ i n (x i j) 0)) =
      ∑ k : Fin (n + 1), g (x n k) *
        cprob q {ω' : Path N | lev n ω' = (k : ℕ)} B := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [hmarkov k (Nat.lt_succ_iff.mp k.isLt)]
    by_cases h : (k : ℕ) + 1 < n + 1
    · simp only [h, ↓reduceDIte]
      rw [hmarkov (k + 1) (by omega)]
      unfold cprob
      rw [← sub_div]
      congr 1
      have hsplit : {ω' : Path N | x n k ≤ X x n ω'} ∩ B =
          ({ω' : Path N | lev n ω' = (k : ℕ)} ∩ B) ∪
          ({ω' : Path N | x n ((k : ℕ) + 1) ≤ X x n ω'} ∩ B) := by
        ext ω'
        simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
        rw [X_ge_iff_lev_ge htree hnN (Nat.lt_succ_iff.mp k.isLt),
          X_ge_iff_lev_ge htree hnN (by omega)]
        constructor
        · rintro ⟨hle, hB⟩
          by_cases hEq : lev n ω' = (k : ℕ)
          · exact Or.inl ⟨hEq, hB⟩
          · exact Or.inr ⟨by omega, hB⟩
        · rintro (⟨hEq, hB⟩ | ⟨hle, hB⟩)
          · exact ⟨by omega, hB⟩
          · exact ⟨by omega, hB⟩
      have hdisj : Disjoint ({ω' : Path N | lev n ω' = (k : ℕ)} ∩ B)
          ({ω' : Path N | x n ((k : ℕ) + 1) ≤ X x n ω'} ∩ B) := by
        rw [Set.disjoint_left]
        intro ω' h1 h2
        simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2
        rw [X_ge_iff_lev_ge htree hnN (by omega)] at h2
        omega
      rw [hsplit, prob_union_disjoint q hdisj]
      ring
    · simp only [h, ↓reduceDIte, hΦ_dist.2.2.1, sub_zero]
      have hk_eq : (k : ℕ) = n := by omega
      have hset : {ω' : Path N | x n k ≤ X x n ω'} = {ω' : Path N | lev n ω' = (k : ℕ)} := by
        ext ω'
        simp only [mem_ofPred_eq]
        rw [X_ge_iff_lev_ge htree hnN (Nat.lt_succ_iff.mp k.isLt)]
        have := lev_le n ω'
        omega
      rw [hset]
  rw [hstep1]
  unfold cprob cexp prob
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  by_cases hB : ω' ∈ B
  · simp only [hB, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨lev n ω', Nat.lt_succ_of_le (lev_le n ω')⟩]
    · simp only [mem_inter_iff, mem_ofPred_eq, hB, and_self, ↓reduceIte, X]
      ring
    · intro k _ hne
      have hne' : lev n ω' ≠ (k : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · simp
  · simp only [hB, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [hB]
