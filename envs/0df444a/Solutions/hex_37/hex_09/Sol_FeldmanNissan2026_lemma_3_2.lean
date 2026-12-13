-- Prove2me | solution 1 for FeldmanNissan2026.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T13:46:45.978108+00:00
-- url     : https://prove2.me/submissions/a947424e-3f2a-41f3-813e-18674e091a7f

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Classical in
theorem len_filter_ofFn {N : ℕ} (f : Fin N → ℝ) (a : ℝ) :
    ((List.ofFn f).filter (fun x => decide (x ≤ a))).length = (Finset.univ.filter (fun j => f j ≤ a)).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]
  rfl

open Classical in
theorem lex_of_filter (a : ℝ) : ∀ (L1 L2 : List ℝ), L1.Pairwise (· ≤ ·) → L2.Pairwise (· ≤ ·) →
    L1.length = L2.length → L1.filter (fun x => decide (x < a)) = L2.filter (fun x => decide (x < a)) →
    (L2.filter (fun x => decide (x ≤ a))).length < (L1.filter (fun x => decide (x ≤ a))).length →
    List.Lex (· < ·) L1 L2
  | [], L2, _, _, _, _, h => by simp at h
  | x :: t, [], _, _, hl, _, _ => by simp at hl
  | x :: t, y :: s, h1, h2, hl, hf, hc => by
    rw [List.pairwise_cons] at h1 h2
    have hl' : t.length = s.length := by simpa using hl
    by_cases hxa : x < a
    · have hya : y < a := by
        by_contra hya
        have hya' : ¬ y < a := hya
        have : s.filter (fun x => decide (x < a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          have := h2.1 z hz
          simp; linarith
        simp [List.filter_cons, hxa, hya'] at hf
        rw [this] at hf
        simp at hf
      have hxy : x = y := by
        simp [List.filter_cons, hxa, hya] at hf
        exact hf.1
      subst hxy
      apply List.Lex.cons
      apply lex_of_filter a t s h1.2 h2.2 hl'
      · simp [List.filter_cons, hxa] at hf; exact hf
      · simp [List.filter_cons, hxa.le, hya.le] at hc
        exact hc
    · have hxa' : a ≤ x := not_lt.mp hxa
      have ht : t.filter (fun x => decide (x < a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        have := h1.1 z hz
        simp; linarith
      simp [List.filter_cons, hxa, ht] at hf
      have hf' := hf.symm
      have hy : ¬ y < a := by
        intro hya
        simp [List.filter_cons, hya] at hf'
      have hya : a ≤ y := not_lt.mp hy
      by_cases hxy : x < y
      · exact List.Lex.rel hxy
      by_cases hxy' : x = y
      · subst hxy'
        apply List.Lex.cons
        by_cases hxe : x = a
        · apply lex_of_filter a t s h1.2 h2.2 hl'
          · rw [ht]; symm; rw [List.filter_eq_nil_iff]
            intro z hz
            have := h2.1 z hz
            simp; linarith
          · simp [List.filter_cons, hxe] at hc
            simpa using hc
        · exfalso
          have hn : ¬ x ≤ a := fun h => hxe (le_antisymm h hxa')
          simp [List.filter_cons, hn] at hc
          have hz : t.filter (fun z => decide (z ≤ a)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro z hz
            have h3 := h1.1 z hz
            have h4 := not_le.mp hn
            simp; linarith
          simp [hz] at hc
      · exfalso
        have hyx : y < x := lt_of_le_of_ne (not_lt.mp hxy) (Ne.symm hxy')
        have : ¬ x ≤ a := by
          intro hxa2
          have : x = a := le_antisymm hxa2 hxa'
          have : y < a := by linarith
          exact hy this
        simp [List.filter_cons, this] at hc
        have hz : t.filter (fun z => decide (z ≤ a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          have := h1.1 z hz
          simp; linarith
        simp [hz] at hc

open Classical in
theorem lex_sorted_ofFn {N : ℕ} (f f' : Fin N → ℝ) (a : ℝ)
    (hag : ∀ j, (f j < a ∨ f' j < a) → f j = f' j)
    (hc : (Finset.univ.filter (fun j => f' j ≤ a)).card < (Finset.univ.filter (fun j => f j ≤ a)).card) :
    List.Lex (· < ·) ((List.ofFn f).mergeSort fun x y => decide (x ≤ y))
      ((List.ofFn f').mergeSort fun x y => decide (x ≤ y)) := by
  have hs : ∀ g : Fin N → ℝ, ((List.ofFn g).mergeSort fun x y => decide (x ≤ y)).Pairwise (· ≤ ·) := by
    intro g
    simpa using List.pairwise_mergeSort' (· ≤ ·) (List.ofFn g)
  have hp : ∀ g : Fin N → ℝ, ((List.ofFn g).mergeSort fun x y => decide (x ≤ y)).Perm (List.ofFn g) :=
    fun g => List.mergeSort_perm _ _
  apply lex_of_filter a _ _ (hs f) (hs f')
  · rw [(hp f).length_eq, (hp f').length_eq]; simp
  · have e1 := ((hp f).filter (fun x => decide (x < a)))
    have e2 := ((hp f').filter (fun x => decide (x < a)))
    have e3 : (List.ofFn f).filter (fun x => decide (x < a)) = (List.ofFn f').filter (fun x => decide (x < a)) := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.filter_map, List.filter_map]
      have : List.filter ((fun x => decide (x < a)) ∘ f) (List.finRange N) = List.filter ((fun x => decide (x < a)) ∘ f') (List.finRange N) := by
        apply List.filter_congr
        intro j _
        simp only [Function.comp, decide_eq_decide]
        constructor
        · intro h; rw [← hag j (Or.inl h)]; exact h
        · intro h; rw [hag j (Or.inr h)]; exact h
      rw [this]
      apply List.map_congr_left
      intro j hj
      have := List.mem_filter.mp hj
      simp at this
      exact hag j (Or.inr this)
    have := e1.trans (e3 ▸ e2.symm)
    exact this.eq_of_pairwise' ((hs f).filter _) ((hs f').filter _)
  · have e1 := ((hp f).filter (fun x => decide (x ≤ a))).length_eq
    have e2 := ((hp f').filter (fun x => decide (x ≤ a))).length_eq
    rw [e1, e2, len_filter_ofFn, len_filter_ofFn]
    exact hc

open Classical in
theorem leximin_pair {m N : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) (Y : Fin m → Fin N)
    (hY : FeldmanNissan2026.IsLeximin v S N Y) (i l : Fin N) (hil : i ≠ l)
    (hle : FeldmanNissan2026.val v (FeldmanNissan2026.part S Y i) ≤ FeldmanNissan2026.val v (FeldmanNissan2026.part S Y l))
    (P : Finset (Fin m)) (hP : P ⊆ FeldmanNissan2026.part S Y i ∪ FeldmanNissan2026.part S Y l) :
    min (FeldmanNissan2026.val v P) (FeldmanNissan2026.val v ((FeldmanNissan2026.part S Y i ∪ FeldmanNissan2026.part S Y l) \ P))
      ≤ FeldmanNissan2026.val v (FeldmanNissan2026.part S Y i) := by
  by_contra hcon
  push_neg at hcon
  set U := FeldmanNissan2026.part S Y i ∪ FeldmanNissan2026.part S Y l with hU
  set a := FeldmanNissan2026.val v (FeldmanNissan2026.part S Y i) with ha
  have hp : a < FeldmanNissan2026.val v P := lt_of_lt_of_le hcon (min_le_left _ _)
  have hq : a < FeldmanNissan2026.val v (U \ P) := lt_of_lt_of_le hcon (min_le_right _ _)
  let Y' : Fin m → Fin N := fun g => if g ∈ P then i else if g ∈ U then l else Y g
  have hparts : ∀ j, FeldmanNissan2026.part S Y' j =
      if j = i then P else if j = l then U \ P else FeldmanNissan2026.part S Y j := by
    intro j
    ext g
    have hUi : ∀ g, g ∈ U ↔ g ∈ S ∧ (Y g = i ∨ Y g = l) := by
      intro g; simp [hU, FeldmanNissan2026.part]; tauto
    have hPS : ∀ g, g ∈ P → g ∈ S ∧ (Y g = i ∨ Y g = l) := fun g hg => (hUi g).mp (hP hg)
    by_cases hji : j = i
    · subst hji
      simp only [if_true, FeldmanNissan2026.part, Finset.mem_filter, Y']
      constructor
      · rintro ⟨hgS, hg⟩
        by_cases hgP : g ∈ P
        · exact hgP
        · exfalso
          simp only [hgP, if_false] at hg
          by_cases hgU : g ∈ U
          · simp only [hgU, if_true] at hg; exact hil hg.symm
          · simp only [hgU, if_false] at hg
            exact hgU ((hUi g).mpr ⟨hgS, Or.inl hg⟩)
      · intro hgP
        exact ⟨(hPS g hgP).1, by simp [hgP]⟩
    · by_cases hjl : j = l
      · subst hjl
        simp only [hji, if_false, if_true, FeldmanNissan2026.part, Finset.mem_filter, Y', Finset.mem_sdiff]
        constructor
        · rintro ⟨hgS, hg⟩
          by_cases hgP : g ∈ P
          · simp only [hgP, if_true] at hg; exact absurd hg.symm hji
          · simp only [hgP, if_false] at hg
            by_cases hgU : g ∈ U
            · exact ⟨hgU, hgP⟩
            · simp only [hgU, if_false] at hg
              exact absurd ((hUi g).mpr ⟨hgS, Or.inr hg⟩) hgU
        · rintro ⟨hgU, hgP⟩
          exact ⟨((hUi g).mp hgU).1, by simp [hgP, hgU]⟩
      · simp only [hji, hjl, if_false, FeldmanNissan2026.part, Finset.mem_filter, Y']
        constructor
        · rintro ⟨hgS, hg⟩
          refine ⟨hgS, ?_⟩
          by_cases hgP : g ∈ P
          · simp only [hgP, if_true] at hg; exact absurd hg.symm hji
          · simp only [hgP, if_false] at hg
            by_cases hgU : g ∈ U
            · simp only [hgU, if_true] at hg; exact absurd hg.symm hjl
            · simpa [hgU] using hg
        · rintro ⟨hgS, hg⟩
          refine ⟨hgS, ?_⟩
          have hgP : g ∉ P := fun h => by
            rcases (hPS g h).2 with h1 | h1 <;> [exact hji (hg.symm.trans h1); exact hjl (hg.symm.trans h1)]
          have hgU : g ∉ U := fun h => by
            rcases ((hUi g).mp h).2 with h1 | h1 <;> [exact hji (hg.symm.trans h1); exact hjl (hg.symm.trans h1)]
          simp [hgP, hgU, hg]
  have key := hY Y'
  apply key
  unfold FeldmanNissan2026.sortedVals
  apply lex_sorted_ofFn _ _ a
  · intro j hj
    by_cases hji : j = i
    · subst hji
      exfalso
      rcases hj with h | h
      · exact lt_irrefl _ h
      · rw [hparts] at h; simp at h; linarith
    · by_cases hjl : j = l
      · subst hjl
        exfalso
        rcases hj with h | h
        · linarith
        · rw [hparts] at h; simp [hji] at h; linarith
      · rw [hparts]; simp [hji, hjl]
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp [ha]
      · simp [hparts]; linarith
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji; exact le_rfl
      · by_cases hjl : j = l
        · subst hjl; rw [hparts] at hj; simp [hji] at hj; linarith
        · rw [hparts] at hj; simpa [hji, hjl] using hj

namespace FeldmanNissan2026

theorem val_union {m : ℕ} (v : Fin m → ℝ) (A B : Finset (Fin m)) (h : Disjoint A B) :
    val v (A ∪ B) = val v A + val v B := by
  unfold val; exact Finset.sum_union h

theorem val_nonneg' {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (A : Finset (Fin m)) : 0 ≤ val v A :=
  Finset.sum_nonneg (fun g _ => hv g)

theorem val_mono {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) {A B : Finset (Fin m)} (h : A ⊆ B) :
    val v A ≤ val v B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

theorem mu2_le_iff {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) (w : ℝ) :
    mu2 v S ≤ w ↔ ∀ A ⊆ S, min (val v A) (val v (S \ A)) ≤ w := by
  unfold mu2
  rw [Finset.sup'_le_iff]
  simp

theorem mu2_nonneg {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (S : Finset (Fin m)) : 0 ≤ mu2 v S := by
  unfold mu2
  refine le_trans ?_ (Finset.le_sup' _ (Finset.empty_mem_powerset S))
  exact le_min (val_nonneg' v hv _) (val_nonneg' v hv _)

theorem mu2_half {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (S : Finset (Fin m)) :
    mu2 v S ≤ val v S / 2 := by
  rw [mu2_le_iff]
  intro A hA
  have h : val v A + val v (S \ A) = val v S := by
    unfold val; rw [add_comm]; exact Finset.sum_sdiff hA
  have := min_le_left (val v A) (val v (S \ A))
  have := min_le_right (val v A) (val v (S \ A))
  linarith

theorem mu2_le_val {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (S : Finset (Fin m)) :
    mu2 v S ≤ val v S := by
  have := mu2_half v hv S
  have := val_nonneg' v hv S
  linarith

theorem γ_le_one : γ ≤ 1 := by
  unfold γ
  have : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

theorem γ_nonneg : 0 ≤ γ := by
  unfold γ
  have : 1 ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 2 by norm_num)
    simpa using this
  linarith

theorem key_ineq (a w μ : ℝ) (ha : 0 ≤ a) (h1 : a < γ * μ) (h2 : μ ≤ (a + w) / 2) :
    Real.sqrt 2 * a < w := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  unfold γ at h1
  have h3 : a < (Real.sqrt 2 - 1) * (a + w) := by
    have : 2 * (Real.sqrt 2 - 1) * μ ≤ 2 * (Real.sqrt 2 - 1) * ((a + w) / 2) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have h4 : 0 < (Real.sqrt 2 - 1) * (w - Real.sqrt 2 * a) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (show 0 ≤ Real.sqrt 2 - 1 by linarith) (show 0 ≤ Real.sqrt 2 * a - w by linarith)]

theorem feasible_of_labelling {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (n : ℕ) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (A : Finset (Fin m)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι ≤ n - 1) (L : Fin m → Option ι) (hL : ∀ g, L g = none ↔ g ∈ A)
    (h : ∀ j : ι, α * mu2 v (A ∪ Finset.univ.filter fun g => L g = some j) ≤ val v A) :
    IsFeasible v n α A := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let emb : ι → Fin (n - 1) := fun j => Fin.castLE hcard (e j)
  have hinj : Function.Injective emb := by
    intro x y hxy
    apply e.injective
    exact Fin.castLE_injective hcard hxy
  refine ⟨fun g => (L g).map emb, ?_, ?_⟩
  · intro g
    rw [← hL g]
    simp
  · intro j
    by_cases hj : ∃ j0, emb j0 = j
    · obtain ⟨j0, rfl⟩ := hj
      have : (Finset.univ.filter fun g => (L g).map emb = some (emb j0)) =
          Finset.univ.filter fun g => L g = some j0 := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases hg : L g with
        | none => simp
        | some j1 => simp [hinj.eq_iff]
      rw [this]; exact h j0
    · push_neg at hj
      have : (Finset.univ.filter fun g => (L g).map emb = some j) = ∅ := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        cases hg : L g with
        | none => simp
        | some j1 => simp [hj j1]
      rw [this, Finset.union_empty]
      have h1 := mu2_le_val v hv A
      have h2 := mu2_nonneg v hv A
      nlinarith



theorem witness {m n : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) {K : Type} [Fintype K] [DecidableEq K]
    (hK : Fintype.card K ≤ n) (Bd : K → Finset (Fin m))
    (hdisj : ∀ a b, a ≠ b → Disjoint (Bd a) (Bd b)) (hcov : ∀ g, ∃ κ, g ∈ Bd κ) (κ : K)
    (hnf : ¬ IsFeasible v n γ (Bd κ)) :
    ∃ κ', κ' ≠ κ ∧ val v (Bd κ) < γ * mu2 v (Bd κ ∪ Bd κ') := by
  by_contra hcon
  push Not at hcon
  apply hnf
  let L : Fin m → Option {κ' : K // κ' ≠ κ} := fun g =>
    if hg : g ∈ Bd κ then none else
      some ⟨(hcov g).choose, fun h => hg (h ▸ (hcov g).choose_spec)⟩
  have hcard : Fintype.card {κ' : K // κ' ≠ κ} ≤ n - 1 := by
    have := Fintype.card_subtype_lt (p := fun x : K => x ≠ κ) (x := κ) (by simp)
    omega
  refine feasible_of_labelling v hv n γ γ_nonneg γ_le_one (Bd κ) hcard L ?_ ?_
  · intro g
    by_cases hg : g ∈ Bd κ <;> simp [L, hg]
  · intro j
    have : (Finset.univ.filter fun g => L g = some j) = Bd j.1 := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hg : g ∈ Bd κ
        · simp [L, hg] at h
        · simp only [L, hg, dite_false, Option.some.injEq] at h
          rw [← h]; exact (hcov g).choose_spec
      · intro h
        have hg : g ∉ Bd κ := fun hg => Finset.disjoint_left.mp (hdisj _ _ j.2) h hg
        simp only [L, hg, dite_false, Option.some.injEq]
        apply Subtype.ext
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj _ _ hne) (hcov g).choose_spec h
    rw [this]
    exact hcon j.1 j.2


theorem part_disjoint {m N : ℕ} (S : Finset (Fin m)) (Y : Fin m → Fin N) (i l : Fin N) (hil : i ≠ l) :
    Disjoint (part S Y i) (part S Y l) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [part, Finset.mem_filter] at h1 h2
  exact hil (h1.2.symm.trans h2.2)

theorem single_of_leximin {m N : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (S : Finset (Fin m))
    (Y : Fin m → Fin N) (hY : IsLeximin v S N Y) (i l : Fin N) (hil : i ≠ l)
    (hb : 2 * val v (part S Y i) < val v (part S Y l)) :
    ∀ g ∈ part S Y l, ∀ g' ∈ part S Y l, g ≠ g' → v g = 0 ∨ v g' = 0 := by
  have ha0 := val_nonneg' v hv (part S Y i)
  have hdis := part_disjoint S Y i l hil
  have claim : ∀ g ∈ part S Y l, 0 < v g →
      val v (part S Y l) - v g ≤ val v (part S Y i) := by
    intro g hg hpos
    have hP : insert g (part S Y i) ⊆ part S Y i ∪ part S Y l := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_right _ hg
      · exact Finset.mem_union_left _ hx
    have := leximin_pair v S Y hY i l hil (by linarith) _ hP
    have hgn : g ∉ part S Y i := fun h => Finset.disjoint_left.mp hdis h hg
    have e1 : val v (insert g (part S Y i)) = v g + val v (part S Y i) := by
      unfold val; exact Finset.sum_insert hgn
    have e2 : (part S Y i ∪ part S Y l) \ insert g (part S Y i) = (part S Y l).erase g := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd (Or.inr h1) h2
        · exact ⟨fun h => h2 (Or.inl h), h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h2, fun h => h.elim h1 (fun h' => Finset.disjoint_left.mp hdis h' h2)⟩
    have e3 : val v ((part S Y l).erase g) + v g = val v (part S Y l) := by
      unfold val; exact Finset.sum_erase_add _ _ hg
    rw [e1, e2] at this
    rcases min_le_iff.mp this with h | h
    · linarith
    · linarith
  intro g hg g' hg' hne
  by_contra hcon
  push Not at hcon
  have p1 : 0 < v g := lt_of_le_of_ne (hv g) (Ne.symm hcon.1)
  have p2 : 0 < v g' := lt_of_le_of_ne (hv g') (Ne.symm hcon.2)
  have c1 := claim g hg p1
  have c2 := claim g' hg' p2
  have hsub : ({g, g'} : Finset (Fin m)) ⊆ part S Y l := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := val_mono v hv hsub
  have e : val v ({g, g'} : Finset (Fin m)) = v g + v g' := by
    unfold val; exact Finset.sum_pair hne
  linarith

theorem mu2_le_single {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (W Z : Finset (Fin m))
    (hdis : Disjoint W Z) (hsingle : ∀ g ∈ Z, ∀ g' ∈ Z, g ≠ g' → v g = 0 ∨ v g' = 0)
    (hpos : 0 < val v Z) : mu2 v (W ∪ Z) ≤ val v W := by
  classical
  have hex : ∃ g0 ∈ Z, 0 < v g0 := by
    by_contra hc
    push Not at hc
    have : val v Z ≤ 0 := Finset.sum_nonpos (fun g hg => hc g hg)
    linarith
  obtain ⟨g0, hg0, hp0⟩ := hex
  have hz : ∀ g ∈ Z.erase g0, v g = 0 := by
    intro g hg
    rw [Finset.mem_erase] at hg
    rcases hsingle g hg.2 g0 hg0 hg.1 with h | h
    · exact h
    · linarith
  have hZe : val v (Z.erase g0) = 0 := Finset.sum_eq_zero hz
  rw [mu2_le_iff]
  intro P hP
  have hsplit : ∀ Q : Finset (Fin m), Q ⊆ W ∪ Z → g0 ∉ Q → val v Q ≤ val v W := by
    intro Q hQ hg
    have : Q ⊆ W ∪ Z.erase g0 := by
      intro x hx
      have := hQ hx
      rw [Finset.mem_union] at this ⊢
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Finset.mem_erase.mpr ⟨fun h' => hg (h' ▸ hx), h⟩)
    refine le_trans (val_mono v hv this) ?_
    have hd : Disjoint W (Z.erase g0) := Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdis
    rw [val_union v _ _ hd, hZe]; linarith
  by_cases h : g0 ∈ P
  · refine le_trans (min_le_right _ _) (hsplit _ Finset.sdiff_subset ?_)
    simp [h]
  · exact le_trans (min_le_left _ _) (hsplit _ hP h)


theorem pair_bound {m N : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (S : Finset (Fin m))
    (Y : Fin m → Fin N) (hY : IsLeximin v S N Y) (i j : Fin N) (hij : i ≠ j) :
    γ * mu2 v (part S Y i ∪ part S Y j) ≤ val v (part S Y i) := by
  have hμ : mu2 v (part S Y i ∪ part S Y j) ≤ val v (part S Y i) := by
    by_cases hle : val v (part S Y j) ≤ val v (part S Y i)
    · have h1 := mu2_half v hv (part S Y i ∪ part S Y j)
      rw [val_union v _ _ (part_disjoint S Y i j hij)] at h1
      linarith
    · push Not at hle
      rw [mu2_le_iff]
      intro P hP
      exact leximin_pair v S Y hY i j hij hle.le P hP
  have h0 := mu2_nonneg v hv (part S Y i ∪ part S Y j)
  have := γ_le_one
  nlinarith

end FeldmanNissan2026

theorem solution {m n k : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (hn : 2 ≤ n) (hk : k < n)
    (X : Fin k → Finset (Fin m)) (hdisj : ∀ a b, a ≠ b → Disjoint (X a) (X b))
    (hX : ∀ a, ¬ FeldmanNissan2026.IsFeasible v n FeldmanNissan2026.γ (X a)) (Y : Fin m → Fin (n - k))
    (hY : FeldmanNissan2026.IsLeximin v (Finset.univ \ Finset.univ.biUnion X) (n - k) Y) :
    ∀ i, FeldmanNissan2026.IsFeasible v n FeldmanNissan2026.γ
      (FeldmanNissan2026.part (Finset.univ \ Finset.univ.biUnion X) Y i) := by
  open FeldmanNissan2026 in
  classical
  intro i
  by_contra hnf
  set R : Finset (Fin m) := Finset.univ \ Finset.univ.biUnion X with hR
  let Bd : Fin (n - k) ⊕ Fin k → Finset (Fin m) := Sum.elim (fun j => part R Y j) X
  have hK : Fintype.card (Fin (n - k) ⊕ Fin k) ≤ n := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hpartR : ∀ j g, g ∈ part R Y j → g ∈ R := by
    intro j g hg
    simp only [part, Finset.mem_filter] at hg
    exact hg.1
  have hRX : ∀ g, g ∈ R → ∀ b, g ∉ X b := by
    intro g hg b hb
    simp only [hR, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_biUnion, true_and] at hg
    exact hg ⟨b, hb⟩
  have hBdisj : ∀ a b, a ≠ b → Disjoint (Bd a) (Bd b) := by
    intro a b hab
    rcases a with j | c <;> rcases b with j' | c'
    · exact part_disjoint R Y j j' (fun h => hab (by rw [h]))
    · rw [Finset.disjoint_left]
      intro g h1 h2
      exact hRX g (hpartR j g h1) c' h2
    · rw [Finset.disjoint_left]
      intro g h1 h2
      exact hRX g (hpartR j' g h2) c h1
    · exact hdisj c c' (fun h => hab (by rw [h]))
  have hBcov : ∀ g, ∃ κ, g ∈ Bd κ := by
    intro g
    by_cases h : ∃ b, g ∈ X b
    · obtain ⟨b, hb⟩ := h
      exact ⟨Sum.inr b, hb⟩
    · push Not at h
      refine ⟨Sum.inl (Y g), ?_⟩
      show g ∈ part R Y (Y g)
      simp only [part, Finset.mem_filter, and_true, hR, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_biUnion, true_and]
      rintro ⟨b, hb⟩
      exact h b hb
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha0 := val_nonneg' v hv (part R Y i)
  obtain ⟨κ', hne, hlt⟩ := witness v hv hK Bd hBdisj hBcov (Sum.inl i) hnf
  rcases κ' with j | b
  · exact absurd (pair_bound v hv R Y hY i j (fun h => hne (by rw [h]))) (not_le.mpr hlt)
  · have hb : Real.sqrt 2 * val v (part R Y i) < val v (X b) := by
      refine key_ineq _ _ _ ha0 hlt ?_
      have h1 := mu2_half v hv (Bd (Sum.inl i) ∪ Bd (Sum.inr b))
      rw [val_union v _ _ (hBdisj _ _ hne.symm)] at h1
      exact h1
    obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun b => val v (X b)) ⟨b, Finset.mem_univ _⟩
    have hcb := hc b (Finset.mem_univ _)
    set x := val v (X c) with hx
    have hxs : Real.sqrt 2 * val v (part R Y i) < x := lt_of_lt_of_le hb hcb
    have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hxs
    obtain ⟨κ'', hne2, hlt2⟩ := witness v hv hK Bd hBdisj hBcov (Sum.inr c) (hX c)
    have hlt2' : x < γ * mu2 v (X c ∪ Bd κ'') := hlt2
    rcases κ'' with l | d
    · have hl : Real.sqrt 2 * x < val v (part R Y l) := by
        refine key_ineq _ _ _ hxpos.le hlt2' ?_
        have h1 := mu2_half v hv (X c ∪ part R Y l)
        rw [val_union v (X c) (part R Y l) (hBdisj (Sum.inr c) (Sum.inl l) (by simp))] at h1
        exact h1
      have hl2 : 2 * val v (part R Y i) < val v (part R Y l) := by nlinarith
      have hli : i ≠ l := by
        intro h; subst h; linarith
      have hsing := single_of_leximin v hv R Y hY i l hli hl2
      have hpos : 0 < val v (part R Y l) := by linarith
      have hm := mu2_le_single v hv (X c) (part R Y l) (hBdisj (Sum.inr c) (Sum.inl l) (by simp)) hsing hpos
      have hlt3 : x < γ * mu2 v (X c ∪ part R Y l) := hlt2'
      have e1 := mul_le_mul_of_nonneg_left hm γ_nonneg
      have e2 := mul_le_mul_of_nonneg_right γ_le_one hxpos.le
      linarith
    · have hd : Real.sqrt 2 * x < val v (X d) := by
        refine key_ineq _ _ _ hxpos.le hlt2' ?_
        have h1 := mu2_half v hv (X c ∪ X d)
        rw [val_union v _ _ (hdisj c d (fun h => hne2 (by rw [h])))] at h1
        exact h1
      have := hc d (Finset.mem_univ _)
      nlinarith
