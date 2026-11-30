-- Prove2me | Definitions.hex_b1.hex_4e.Def_CB_122
-- name    : CB_122
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:30:22.994686+00:00
-- url     : https://prove2.me/theorems/b14ebb28-1b40-506f-8a6b-1aeb206431fd
-- title:
--   Coordinating Boundaries library, part 122
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.R3.Rule`, `Solutions.R3.Elim`, `Solutions.R3.Elim2`, `Solutions.R3.Defs`, `Solutions.R3.Facts`, `Solutions.R3.Law`, `Solutions.R3.Data`, `Solutions.R3.Data2`, `Solutions.R3.Samp`, `Solutions.R3.Samp2`, `Solutions.R3.Samp3`, `Solutions.R3.Samp4`, `Solutions.R3.Out1`, `Solutions.R3.Out2`, `Solutions.R3.Out3`, `Solutions.R3.Out4` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_104`, `Definitions.Def_CB_108`, `Definitions.Def_CB_17`, `Definitions.Def_CB_25`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_9c.hex_72.Def_CB_104
import Definitions.hex_59.hex_ce.Def_CB_108
import Definitions.hex_ea.hex_46.Def_CB_17
import Definitions.hex_78.hex_82.Def_CB_25

section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open L22
section Gen
variable {α : Type*} [LinearOrder α]
def nbP (V : Finset α) (E : Finset (α × α)) (v : α) : Prop :=
  ∀ e ∈ E, (e.1 = v → ∀ z ∈ V, ¬ (v < z ∧ z < e.2)) ∧ (e.2 = v → ∀ z ∈ V, ¬ (e.1 < z ∧ z < v))
noncomputable def earAt (V : Finset α) (E : Finset (α × α)) (v : α) :
    Option (α × Finset α × Finset (α × α)) :=
  if hA : (V.filter (· < v)).Nonempty then
    if hS : (V.filter (v < ·)).Nonempty then
      some (v, {(V.filter (· < v)).max' hA, (V.filter (v < ·)).min' hS},
        E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪
          {((V.filter (· < v)).max' hA, (V.filter (v < ·)).min' hS)})
    else some (v, {(V.filter (· < v)).max' hA}, E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v))
  else if hS : (V.filter (v < ·)).Nonempty then
    some (v, {(V.filter (v < ·)).min' hS}, E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v))
  else none
noncomputable def nbRuleG (V : Finset α) (E : Finset (α × α)) : Option (α × Finset α × Finset (α × α)) :=
  if h : (V.filter (nbP V E)).Nonempty then earAt V E ((V.filter (nbP V E)).min' h) else none
theorem nb_exists (V : Finset α) (E : Finset (α × α)) (hV : 2 ≤ V.card)
    (hE : ValidE V E) (hNC : NC E) : ∃ v ∈ V, nbP V E v := by
  by_cases hex : ∃ e ∈ E, ∃ x ∈ V, e.1 < x ∧ x < e.2
  · obtain ⟨e1, he1, x1, hx1V, hx1a, hx1b⟩ := hex
    have hSne : (E.filter (fun e => ∃ x ∈ V, e.1 < x ∧ x < e.2)).Nonempty :=
      ⟨e1, Finset.mem_filter.2 ⟨he1, x1, hx1V, hx1a, hx1b⟩⟩
    obtain ⟨⟨a, b⟩, he0S, hmin⟩ :=
      (E.filter (fun e => ∃ x ∈ V, e.1 < x ∧ x < e.2)).exists_min_image
        (fun e => (V.filter (fun x => e.1 < x ∧ x < e.2)).card) hSne
    obtain ⟨he0E, x0, hx0V, hax0, hx0b⟩ := Finset.mem_filter.1 he0S
    dsimp only at hax0 hx0b
    obtain ⟨hab, haV, hbV⟩ := hE (a, b) he0E
    dsimp only at hab haV hbV
    obtain ⟨v, hvmem, k1'⟩ := (V.filter (fun y => a < y)).exists_min_image id
      ⟨b, Finset.mem_filter.2 ⟨hbV, hab⟩⟩
    obtain ⟨hvV, hav⟩ := Finset.mem_filter.1 hvmem
    have k1 : ∀ y ∈ V, a < y → v ≤ y := fun y hy hay => k1' y (Finset.mem_filter.2 ⟨hy, hay⟩)
    have hvb : v < b := lt_of_le_of_lt (k1 x0 hx0V hax0) hx0b
    refine ⟨v, hvV, fun e he => ⟨fun h1 z hz hz' => ?_, fun h2 z hz hz' => ?_⟩⟩
    · obtain ⟨hlt, h1V, h2V⟩ := hE e he
      by_cases he2b : e.2 ≤ b
      · have heS : e ∈ E.filter (fun e => ∃ x ∈ V, e.1 < x ∧ x < e.2) :=
          Finset.mem_filter.2 ⟨he, z, hz, by rw [h1]; exact hz'.1, hz'.2⟩
        have hle := hmin e heS
        dsimp only at hle
        refine absurd hle (not_le.2 (Finset.card_lt_card ?_))
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨v, Finset.mem_filter.2 ⟨hvV, hav, hvb⟩, ?_⟩
          intro hv'
          have := (Finset.mem_filter.1 hv').2.1
          rw [h1] at this
          exact lt_irrefl _ this
        · intro y hy
          obtain ⟨hyV, hy1, hy2⟩ := Finset.mem_filter.1 hy
          rw [h1] at hy1
          exact Finset.mem_filter.2 ⟨hyV, hav.trans hy1, lt_of_lt_of_le hy2 he2b⟩
      · push Not at he2b
        exact hNC (a, b) he0E e he ⟨by rw [h1]; exact hav, by rw [h1]; exact hvb, he2b⟩
    · obtain ⟨hlt, h1V, h2V⟩ := hE e he
      rcases lt_trichotomy e.1 a with h | h | h
      · exact hNC e he (a, b) he0E ⟨h, by rw [h2]; exact hav, by rw [h2]; exact hvb⟩
      · rw [h] at hz'
        exact absurd (k1 z hz hz'.1) (not_le.2 hz'.2)
      · have := k1 e.1 h1V h
        rw [h2] at hlt
        exact absurd hlt (not_lt.2 this)
  · push Not at hex
    have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
    refine ⟨V.max' hVne, V.max'_mem hVne, fun e he => ⟨fun h1 z hz hz' => ?_, fun h2 z hz hz' => ?_⟩⟩
    · obtain ⟨hlt, h1V, h2V⟩ := hE e he
      rw [h1] at hlt
      exact absurd (V.le_max' _ h2V) (not_le.2 hlt)
    · obtain ⟨hlt, h1V, h2V⟩ := hE e he
      exact absurd hz'.2 (not_lt.2 (by rw [← h2]; exact hex e he z hz hz'.1))
theorem earAt_spec (V : Finset α) (E : Finset (α × α)) (hV : 2 ≤ V.card)
    (hE : ValidE V E) (hNC : NC E) (v : α) (hvV : v ∈ V) (hnb : nbP V E v) :
    ∃ t, earAt V E v = some t ∧ EarSpec V E t.1 t.2.1 t.2.2 := by
  have hneigh : (V.filter (· < v)).Nonempty ∨ (V.filter (v < ·)).Nonempty := by
    by_contra h
    push Not at h
    have : V ⊆ {v} := by
      intro y hy
      rcases lt_trichotomy y v with h' | h' | h'
      · exact absurd (Finset.mem_filter.2 ⟨hy, h'⟩) (by rw [h.1]; simp)
      · simp [h']
      · exact absurd (Finset.mem_filter.2 ⟨hy, h'⟩) (by rw [h.2]; simp)
    have := Finset.card_le_card this
    simp at this; omega
  have hsucc : ∀ (hS : (V.filter (v < ·)).Nonempty), ∀ e ∈ E, e.1 = v → e.2 = (V.filter (v < ·)).min' hS := by
    intro hS e he h1
    obtain ⟨hlt, _, h2V⟩ := hE e he
    rw [h1] at hlt
    have hm : (V.filter (v < ·)).min' hS ≤ e.2 :=
      Finset.min'_le _ _ (Finset.mem_filter.2 ⟨h2V, hlt⟩)
    rcases hm.lt_or_eq with hm | hm
    · have hmem := (Finset.mem_filter.1 ((V.filter (v < ·)).min'_mem hS))
      exact absurd ⟨hmem.2, hm⟩ ((hnb e he).1 h1 _ hmem.1)
    · exact hm.symm
  have hpred : ∀ (hA : (V.filter (· < v)).Nonempty), ∀ e ∈ E, e.2 = v → e.1 = (V.filter (· < v)).max' hA := by
    intro hA e he h2
    obtain ⟨hlt, h1V, _⟩ := hE e he
    rw [h2] at hlt
    have hm : e.1 ≤ (V.filter (· < v)).max' hA :=
      Finset.le_max' _ _ (Finset.mem_filter.2 ⟨h1V, hlt⟩)
    rcases hm.lt_or_eq with hm | hm
    · have hmem := (Finset.mem_filter.1 ((V.filter (· < v)).max'_mem hA))
      exact absurd ⟨hm, hmem.2⟩ ((hnb e he).2 h2 _ hmem.1)
    · exact hm
  have hnoS : ¬ (V.filter (v < ·)).Nonempty → ∀ e ∈ E, e.1 ≠ v := by
    intro hS e he h1
    obtain ⟨hlt, _, h2V⟩ := hE e he
    exact hS ⟨e.2, Finset.mem_filter.2 ⟨h2V, by rw [← h1]; exact hlt⟩⟩
  have hnoA : ¬ (V.filter (· < v)).Nonempty → ∀ e ∈ E, e.2 ≠ v := by
    intro hA e he h2
    obtain ⟨hlt, h1V, _⟩ := hE e he
    exact hA ⟨e.1, Finset.mem_filter.2 ⟨h1V, by rw [← h2]; exact hlt⟩⟩
  have hfilt_valid : ValidE (V.erase v) (E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)) := by
    intro e he
    obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨h3, h4, h5⟩ := hE e heE
    exact ⟨h3, Finset.mem_erase.2 ⟨h1, h4⟩, Finset.mem_erase.2 ⟨h2, h5⟩⟩
  have hfilt_nc : NC (E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)) :=
    fun e he f hf => hNC e (Finset.mem_filter.1 he).1 f (Finset.mem_filter.1 hf).1
  have hkeep : ∀ e ∈ E, e.1 ≠ v → e.2 ≠ v → e ∈ E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) :=
    fun e he h1 h2 => Finset.mem_filter.2 ⟨he, h1, h2⟩
  unfold earAt
  by_cases hA : (V.filter (· < v)).Nonempty
  · have haV := (Finset.mem_filter.1 ((V.filter (· < v)).max'_mem hA))
    set a := (V.filter (· < v)).max' hA with ha_def
    by_cases hS : (V.filter (v < ·)).Nonempty
    · have hsV := (Finset.mem_filter.1 ((V.filter (v < ·)).min'_mem hS))
      set s := (V.filter (v < ·)).min' hS with hs_def
      rw [dif_pos hA, dif_pos hS]
      refine ⟨_, rfl, hvV, ?_, Finset.insert_nonempty _ _, Finset.card_le_three, ?_, ?_, ?_, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with h | h <;> subst h
        · exact Finset.mem_erase.2 ⟨ne_of_lt haV.2, haV.1⟩
        · exact Finset.mem_erase.2 ⟨ne_of_gt hsV.2, hsV.1⟩
      · exact Or.inr ⟨(a, s), Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩
      · intro e he
        rcases Finset.mem_union.1 he with he | he
        · exact hfilt_valid e he
        · rw [Finset.mem_singleton] at he; subst he
          exact ⟨haV.2.trans hsV.2, Finset.mem_erase.2 ⟨ne_of_lt haV.2, haV.1⟩,
            Finset.mem_erase.2 ⟨ne_of_gt hsV.2, hsV.1⟩⟩
      · 
        have hbetween : ∀ y ∈ V, a < y → y < s → y = v := by
          intro y hy h1 h2
          rcases lt_trichotomy y v with h | h | h
          · exact absurd (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hy, h⟩)) (not_le.2 h1)
          · exact h
          · exact absurd (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, h⟩)) (not_le.2 h2)
        intro e he f hf h
        rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 hf with hf | hf
        · exact hfilt_nc e he f hf h
        · rw [Finset.mem_singleton] at hf; subst hf
          obtain ⟨heE, _, h2⟩ := Finset.mem_filter.1 he
          exact h2 (hbetween e.2 (hE e heE).2.2 h.2.1 h.2.2)
        · rw [Finset.mem_singleton] at he; subst he
          obtain ⟨hfE, h1, _⟩ := Finset.mem_filter.1 hf
          exact h1 (hbetween f.1 (hE f hfE).2.1 h.1 h.2.1)
        · rw [Finset.mem_singleton] at he hf; subst he; subst hf
          exact lt_irrefl _ h.1
      · intro e he h1 h2
        exact Finset.mem_union_left _ (hkeep e he h1 h2)
      · intro e he hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        obtain ⟨hlt, _, _⟩ := hE e he
        rcases hv with h | h
        · exact ⟨Or.inl h, Or.inr (Or.inr (hsucc hS e he h))⟩
        · exact ⟨Or.inr (Or.inl (hpred hA e he h)), Or.inl h⟩
    · rw [dif_pos hA, dif_neg hS]
      refine ⟨_, rfl, hvV, ?_, Finset.singleton_nonempty _, ?_, Or.inl ⟨a, Finset.mem_erase.2 ⟨ne_of_lt haV.2, haV.1⟩, rfl⟩,
        hfilt_valid, hfilt_nc, hkeep, ?_⟩
      · exact Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨ne_of_lt haV.2, haV.1⟩)
      · exact (Finset.card_insert_le _ _).trans (by simp)
      · intro e he hv
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hv with h | h
        · exact absurd h (hnoS hS e he)
        · exact ⟨Or.inr (hpred hA e he h), Or.inl h⟩
  · have hS : (V.filter (v < ·)).Nonempty := hneigh.resolve_left hA
    have hsV := (Finset.mem_filter.1 ((V.filter (v < ·)).min'_mem hS))
    set s := (V.filter (v < ·)).min' hS with hs_def
    rw [dif_neg hA, dif_pos hS]
    refine ⟨_, rfl, hvV, ?_, Finset.singleton_nonempty _, ?_, Or.inl ⟨s, Finset.mem_erase.2 ⟨ne_of_gt hsV.2, hsV.1⟩, rfl⟩,
      hfilt_valid, hfilt_nc, hkeep, ?_⟩
    · exact Finset.singleton_subset_iff.2 (Finset.mem_erase.2 ⟨ne_of_gt hsV.2, hsV.1⟩)
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro e he hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with h | h
      · exact ⟨Or.inl h, Or.inr (hsucc hS e he h)⟩
      · exact absurd h (hnoA hA e he)
theorem nbRuleG_spec (V : Finset α) (E : Finset (α × α)) (hV : 2 ≤ V.card)
    (hE : ValidE V E) (hNC : NC E) :
    ∃ t, nbRuleG V E = some t ∧ EarSpec V E t.1 t.2.1 t.2.2 := by
  obtain ⟨v, hv, hnb⟩ := nb_exists V E hV hE hNC
  have h : (V.filter (nbP V E)).Nonempty := ⟨v, Finset.mem_filter.2 ⟨hv, hnb⟩⟩
  unfold nbRuleG
  rw [dif_pos h]
  have hm := Finset.mem_filter.1 ((V.filter (nbP V E)).min'_mem h)
  exact earAt_spec V E hV hE hNC _ hm.1 hm.2
end Gen
section Fin
variable {I : Instance} {P : Partition I.T}
noncomputable def nbRule : Rule P := fun V E => nbRuleG V E
theorem nbRule_ok : RuleOK (nbRule (P := P)) := fun V E h2 hE hNC => nbRuleG_spec V E h2 hE hNC
end Fin
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open L22
section Gen
variable {α : Type*} [LinearOrder α]
def nbL (Vl : List α) (El : List (α × α)) (v : α) : Bool :=
  El.all fun e => (decide (e.1 ≠ v) || Vl.all fun z => !(decide (v < z) && decide (z < e.2))) &&
    (decide (e.2 ≠ v) || Vl.all fun z => !(decide (e.1 < z) && decide (z < v)))
def earL (Vl : List α) (El : List (α × α)) (p : ℕ) (v : α) : Option (α × List α × List (α × α)) :=
  let Ef := El.filter (fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v))
  match (if p = 0 then none else Vl[p - 1]?), Vl[p + 1]? with
  | some a, some s => some (v, [a, s], Ef ++ [(a, s)])
  | some a, none => some (v, [a], Ef)
  | none, some s => some (v, [s], Ef)
  | none, none => none
def ruleL (Vl : List α) (El : List (α × α)) : Option (α × List α × List (α × α)) :=
  match Vl[Vl.findIdx (nbL Vl El)]? with
  | none => none
  | some v => earL Vl El (Vl.findIdx (nbL Vl El)) v
theorem nbL_iff (Vl : List α) (El : List (α × α)) (v : α) :
    nbL Vl El v = true ↔ nbP Vl.toFinset El.toFinset v := by
  unfold nbL nbP
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_imp, List.mem_toFinset]
  constructor
  · intro h e he
    obtain ⟨h1, h2⟩ := h e he
    refine ⟨fun hv z hz hz' => ?_, fun hv z hz hz' => ?_⟩
    · rcases h1 with h1 | h1
      · exact h1 hv
      · have := h1 z hz hz'.1; simp at this; exact absurd hz'.2 (by simpa using this)
    · rcases h2 with h2 | h2
      · exact h2 hv
      · have := h2 z hz hz'.1; simp at this; exact absurd hz'.2 (by simpa using this)
  · intro h e he
    obtain ⟨h1, h2⟩ := h e he
    refine ⟨?_, ?_⟩
    · by_cases hv : e.1 = v
      · right; intro z hz hz'; have := h1 hv z hz; simp only [decide_eq_false_iff_not]; exact fun h' => this ⟨hz', h'⟩
      · left; exact hv
    · by_cases hv : e.2 = v
      · right; intro z hz hz'; have := h2 hv z hz; simp only [decide_eq_false_iff_not]; exact fun h' => this ⟨hz', h'⟩
      · left; exact hv
theorem filter_lt_eq_take : ∀ (l : List α) (p : ℕ) (h : p < l.length), l.Pairwise (· < ·) →
    l.filter (fun y => decide (y < l[p])) = l.take p
  | [], p, h, _ => by simp at h
  | a :: l, 0, h, hs => by
    simp only [List.getElem_cons_zero, List.take_zero]
    rw [List.filter_cons_of_neg (by simp)]
    apply List.filter_eq_nil_iff.2
    intro y hy
    have := (List.pairwise_cons.1 hs).1 y hy
    simp; exact le_of_lt this
  | a :: l, p + 1, h, hs => by
    simp only [List.getElem_cons_succ, List.take_succ_cons]
    have hp : p < l.length := by simpa using h
    have ha : a < l[p] := (List.pairwise_cons.1 hs).1 _ (List.getElem_mem hp)
    rw [List.filter_cons_of_pos (by simpa using ha)]
    rw [filter_lt_eq_take l p hp (List.pairwise_cons.1 hs).2]
theorem filter_gt_eq_drop : ∀ (l : List α) (p : ℕ) (h : p < l.length), l.Pairwise (· < ·) →
    l.filter (fun y => decide (l[p] < y)) = l.drop (p + 1)
  | [], p, h, _ => by simp at h
  | a :: l, 0, h, hs => by
    simp only [List.getElem_cons_zero, zero_add, List.drop_succ_cons, List.drop_zero]
    rw [List.filter_cons_of_neg (by simp)]
    apply List.filter_eq_self.2
    intro y hy
    simpa using (List.pairwise_cons.1 hs).1 y hy
  | a :: l, p + 1, h, hs => by
    simp only [List.getElem_cons_succ, List.drop_succ_cons]
    have hp : p < l.length := by simpa using h
    have ha : a < l[p] := (List.pairwise_cons.1 hs).1 _ (List.getElem_mem hp)
    rw [List.filter_cons_of_neg (by simp; exact le_of_lt ha)]
    rw [filter_gt_eq_drop l p hp (List.pairwise_cons.1 hs).2]
theorem idx_le_of_lt {l : List α} (hs : l.Pairwise (· < ·)) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l[i] < l[j]) : i < j := by
  by_contra hc
  push Not at hc
  rcases hc.lt_or_eq with hc | hc
  · have := List.pairwise_iff_getElem.1 hs j i hj hi hc
    exact absurd h (not_lt.2 (le_of_lt this))
  · subst hc; exact lt_irrefl _ h
theorem ruleL_eq (Vl : List α) (El : List (α × α)) (hs : Vl.Pairwise (· < ·)) :
    nbRuleG Vl.toFinset El.toFinset =
      (ruleL Vl El).map (fun t => (t.1, t.2.1.toFinset, t.2.2.toFinset)) := by
  set V := Vl.toFinset
  set E := El.toFinset
  have hnb : ∀ v, nbL Vl El v = true ↔ nbP V E v := nbL_iff Vl El
  unfold nbRuleG ruleL
  by_cases hex : (V.filter (nbP V E)).Nonempty
  · rw [dif_pos hex]
    obtain ⟨w, hw⟩ := hex
    obtain ⟨hwV, hwnb⟩ := Finset.mem_filter.1 hw
    have hfi : Vl.findIdx (nbL Vl El) < Vl.length := by
      apply List.findIdx_lt_length_of_exists
      exact ⟨w, List.mem_toFinset.1 hwV, (hnb w).2 hwnb⟩
    set p := Vl.findIdx (nbL Vl El) with hp
    rw [List.getElem?_eq_getElem hfi]
    simp only
    set v := Vl[p] with hv
    have hvnb : nbL Vl El v = true := List.findIdx_getElem (w := hfi)
    have hvmin : (V.filter (nbP V E)).min' ⟨w, hw⟩ = v := by
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.getElem_mem hfi), (hnb v).1 hvnb⟩)
      · apply Finset.le_min'
        intro y hy
        obtain ⟨hyV, hynb⟩ := Finset.mem_filter.1 hy
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hyV)
        by_contra hc
        push Not at hc
        have hqp := idx_le_of_lt hs hq hfi hc
        have := List.not_of_lt_findIdx hqp
        rw [(hnb _).2 hynb] at this
        exact absurd this (by simp)
    rw [hvmin]
    have hA : V.filter (· < v) = (Vl.take p).toFinset := by
      rw [← filter_lt_eq_take Vl p hfi hs]; ext y; simp [V, v]
    have hS : V.filter (v < ·) = (Vl.drop (p + 1)).toFinset := by
      rw [← filter_gt_eq_drop Vl p hfi hs]; ext y; simp [V, v]
    have hEf : (El.filter (fun e => decide (e.1 ≠ v) && decide (e.2 ≠ v))).toFinset =
        E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) := by
      ext e; simp [E]
    unfold earAt earL
    simp only
    by_cases hp0 : p = 0
    · have hAe : ¬ (V.filter (· < v)).Nonempty := by rw [hA, hp0]; simp
      rw [dif_neg hAe, if_pos hp0]
      by_cases hp1 : p + 1 < Vl.length
      · have hSn : (V.filter (v < ·)).Nonempty := by
          rw [hS]; exact ⟨Vl[p+1], List.mem_toFinset.2 (by rw [List.mem_drop_iff_getElem]; exact ⟨0, by omega, by simp⟩)⟩
        rw [dif_pos hSn, List.getElem?_eq_getElem hp1]
        simp only [Option.map_some, hEf]
        congr 3
        · have : (V.filter (v < ·)).min' hSn = Vl[p+1] := by
            apply le_antisymm
            · exact Finset.min'_le _ _ (by rw [hS]; exact List.mem_toFinset.2 (by rw [List.mem_drop_iff_getElem]; exact ⟨0, by omega, by simp⟩))
            · apply Finset.le_min'
              intro y hy; rw [hS] at hy
              obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 (List.mem_toFinset.1 hy)
              rcases Nat.eq_zero_or_pos i with h0 | h0
              · subst h0; simp
              · exact le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hp1 (by omega) (by omega))
          simp [this]
      · have hSe : ¬ (V.filter (v < ·)).Nonempty := by
          rw [hS]; simp; omega
        rw [dif_neg hSe, List.getElem?_eq_none (by omega)]
        simp
    · have hAn : (V.filter (· < v)).Nonempty := by
        rw [hA]; exact ⟨Vl[p-1], List.mem_toFinset.2 (List.mem_take_iff_getElem.2 ⟨p-1, by omega, rfl⟩)⟩
      have hamax : (V.filter (· < v)).max' hAn = Vl[p-1] := by
        apply le_antisymm
        · apply Finset.max'_le
          intro y hy; rw [hA] at hy
          obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 (List.mem_toFinset.1 hy)
          have hi' : i < p := by omega
          rcases (Nat.lt_or_eq_of_le (show i ≤ p - 1 by omega)) with h0 | h0
          · exact le_of_lt (List.pairwise_iff_getElem.1 hs _ _ (by omega) (by omega) h0)
          · simp [h0]
        · exact Finset.le_max' _ _ (by rw [hA]; exact List.mem_toFinset.2 (List.mem_take_iff_getElem.2 ⟨p-1, by omega, rfl⟩))
      rw [dif_pos hAn, if_neg hp0, List.getElem?_eq_getElem (show p - 1 < Vl.length by omega)]
      by_cases hp1 : p + 1 < Vl.length
      · have hSn : (V.filter (v < ·)).Nonempty := by
          rw [hS]; exact ⟨Vl[p+1], List.mem_toFinset.2 (by rw [List.mem_drop_iff_getElem]; exact ⟨0, by omega, by simp⟩)⟩
        have hsmin : (V.filter (v < ·)).min' hSn = Vl[p+1] := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [hS]; exact List.mem_toFinset.2 (by rw [List.mem_drop_iff_getElem]; exact ⟨0, by omega, by simp⟩))
          · apply Finset.le_min'
            intro y hy; rw [hS] at hy
            obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 (List.mem_toFinset.1 hy)
            rcases Nat.eq_zero_or_pos i with h0 | h0
            · subst h0; simp
            · exact le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hp1 (by omega) (by omega))
        rw [dif_pos hSn, List.getElem?_eq_getElem hp1]
        simp only [Option.map_some, hamax, hsmin, List.toFinset_append, hEf]
        simp
      · have hSe : ¬ (V.filter (v < ·)).Nonempty := by
          rw [hS]; simp; omega
        rw [dif_neg hSe, List.getElem?_eq_none (by omega)]
        simp [hamax, E]
  · rw [dif_neg hex]
    have : Vl.findIdx (nbL Vl El) = Vl.length := by
      rw [List.findIdx_eq_length]
      intro x hx
      by_contra hc
      simp only [Bool.not_eq_false] at hc
      exact hex ⟨x, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hx, (hnb x).1 hc⟩⟩
    rw [this, List.getElem?_eq_none (le_refl _)]
    rfl
theorem ruleL_map {β : Type*} [LinearOrder β] (f : α → β) (hf : StrictMono f)
    (Vl : List α) (El : List (α × α)) :
    ruleL (Vl.map f) (El.map (Prod.map f f)) =
      (ruleL Vl El).map (fun t => (f t.1, t.2.1.map f, t.2.2.map (Prod.map f f))) := by
  have hnb : ∀ v, nbL (Vl.map f) (El.map (Prod.map f f)) (f v) = nbL Vl El v := by
    intro v
    unfold nbL
    simp only [List.all_map, Function.comp_def, Prod.map_fst, Prod.map_snd, hf.injective.ne_iff,
      hf.lt_iff_lt]
  have hidx : (Vl.map f).findIdx (nbL (Vl.map f) (El.map (Prod.map f f))) = Vl.findIdx (nbL Vl El) := by
    rw [List.findIdx_map]; congr 1; funext v; simp [Function.comp, hnb]
  unfold ruleL
  rw [hidx]
  simp only [List.getElem?_map]
  cases h : Vl[Vl.findIdx (nbL Vl El)]? with
  | none => simp
  | some v =>
    simp only [Option.map_some]
    unfold earL
    simp only [List.getElem?_map, List.map_filter, List.filter_map, Function.comp_def, Prod.map_fst,
      Prod.map_snd, hf.injective.ne_iff]
    split_ifs with hp
    · cases Vl[Vl.findIdx (nbL Vl El) + 1]? <;> simp
    · cases Vl[Vl.findIdx (nbL Vl El) - 1]? <;> cases Vl[Vl.findIdx (nbL Vl El) + 1]? <;> simp
end Gen
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open L22
section Gen
variable {α : Type*} [LinearOrder α]
def elimL : ℕ → List α → List (α × α) → List (α × List α)
  | 0, _, _ => []
  | k + 1, Vl, El =>
    match Vl with
    | [v] => [(v, [])]
    | _ =>
      match ruleL Vl El with
      | some t => elimL k (Vl.filter fun B => decide (B ≠ t.1)) t.2.2 ++ [(t.1, t.2.1)]
      | none => []
noncomputable def elimF : ℕ → Finset α → Finset (α × α) → List (α × Finset α)
  | 0, _, _ => []
  | k + 1, V, E =>
    if h : V.card = 1 then [(V.min' (Finset.card_pos.1 (by omega)), ∅)]
    else
      match nbRuleG V E with
      | some t => elimF k (V.erase t.1) t.2.2 ++ [(t.1, t.2.1)]
      | none => []
theorem pairwise_card_one {Vl : List α} (hs : Vl.Pairwise (· < ·)) :
    Vl.toFinset.card = 1 ↔ ∃ v, Vl = [v] := by
  have hnd : Vl.Nodup := hs.imp ne_of_lt
  rw [List.toFinset_card_of_nodup hnd]
  constructor
  · intro h
    match Vl, h with
    | [v], _ => exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; rfl
theorem elimL_succ_ne (k : ℕ) (Vl : List α) (El : List (α × α)) (h : ¬ ∃ v, Vl = [v]) :
    elimL (k + 1) Vl El = match ruleL Vl El with
      | some t => elimL k (Vl.filter fun B => decide (B ≠ t.1)) t.2.2 ++ [(t.1, t.2.1)]
      | none => [] := by
  rw [elimL]
  intro v hv; exact h ⟨v, hv⟩
theorem toFinset_erase' (l : List α) (a : α) (h : l.Nodup) :
    l.toFinset.erase a = (l.erase a).toFinset := by
  ext x
  simp only [Finset.mem_erase, List.mem_toFinset]
  rw [h.mem_erase_iff]
theorem elimF_eq : ∀ (k : ℕ) (Vl : List α) (El : List (α × α)), Vl.Pairwise (· < ·) →
    elimF k Vl.toFinset El.toFinset = (elimL k Vl El).map (fun t => (t.1, t.2.toFinset))
  | 0, _, _, _ => by simp [elimF, elimL]
  | k + 1, Vl, El, hs => by
    by_cases h1 : ∃ v, Vl = [v]
    · obtain ⟨v, rfl⟩ := h1
      simp [elimF, elimL]
    · have hc : ¬ Vl.toFinset.card = 1 := fun h => h1 ((pairwise_card_one hs).1 h)
      rw [elimL_succ_ne k Vl El h1, elimF, dif_neg hc, ruleL_eq Vl El hs]
      cases hr : ruleL Vl El with
      | none => simp
      | some t =>
        simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil]
        have he : Vl.toFinset.erase t.1 = (Vl.filter fun B => decide (B ≠ t.1)).toFinset := by
          ext x; simp [and_comm]
        rw [he, elimF_eq k _ t.2.2 (hs.filter _)]
theorem elimL_map {β : Type*} [LinearOrder β] (f : α → β) (hf : StrictMono f) :
    ∀ (k : ℕ) (Vl : List α) (El : List (α × α)),
    elimL k (Vl.map f) (El.map (Prod.map f f)) =
      (elimL k Vl El).map (fun t => (f t.1, t.2.map f))
  | 0, _, _ => by simp [elimL]
  | k + 1, Vl, El => by
    by_cases h1 : ∃ v, Vl = [v]
    · obtain ⟨v, rfl⟩ := h1
      simp [elimL]
    · have h1' : ¬ ∃ w, Vl.map f = [w] := by
        rintro ⟨w, hw⟩
        match Vl, hw with
        | [v], _ => exact h1 ⟨v, rfl⟩
      rw [elimL_succ_ne k _ _ h1', elimL_succ_ne k Vl El h1, ruleL_map f hf]
      cases ruleL Vl El with
      | none => simp
      | some t =>
        simp only [Option.map_some, List.map_append, List.map_cons, List.map_nil]
        have hfl : (Vl.map f).filter (fun B => decide (B ≠ f t.1)) =
            (Vl.filter fun B => decide (B ≠ t.1)).map f := by
          rw [List.filter_map]; congr 1
          apply List.filter_congr; intro x _; simp [Function.comp, hf.injective.ne_iff]
        rw [hfl, elimL_map f hf k]
end Gen
end R3
end CoordBoundaries.Throughput
end
section
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
abbrev Dat := PartL × CfgL × List (List (ℕ × ℕ)) × PiL
def prodL (l : List ℕ) : ℕ := l.foldl (· * ·) 1
def cdw (l : List (ℕ × ℕ)) : List ℕ :=
  l.map fun e => if e.2 = 0 then 0 else e.1 * (prodL (l.map fun e => max e.2 1) / e.2)
def fixW (w : List ℕ) : List ℕ := if w.sum = 0 then [1] else w
def entry (cfg : CfgL) (k i : ℕ) : CfgEntry := (cfg.getD k []).getD i ([], [])
def clen (cfg : CfgL) (k : ℕ) : ℕ := (cfg.getD k []).length
def rowW (D : Dat) (k : ℕ) : List ℕ :=
  cdw ((List.range (clen D.2.1 k)).map fun i => (D.2.2.1.getD k []).getD i (0, 1))
def hiP (pl : PartL) (k : ℕ) : ℕ := pl.1.getD (k + 1) 0
def blN (D : Dat) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range D.1.2.length).filter fun k => decide (hiP D.1 k ≤ (job L j).2.1)).length
def brN (D : Dat) (L : LInst) (j : ℕ) : ℕ :=
  ((List.range D.1.2.length).filter fun k => decide (hiP D.1 k < (job L j).2.2)).length
def massN (D : Dat) (k j : ℕ) : ℕ :=
  (((List.range (clen D.2.1 k)).filter fun i => decide (j ∈ (entry D.2.1 k i).1)).map
    fun i => (rowW D k).getD i 0).sum
def totN (D : Dat) (k : ℕ) : ℕ := (rowW D k).sum
def goodB (D : Dat) (L : LInst) (j : ℕ) : Bool :=
  decide (blN D L j ≠ brN D L j) &&
  decide (0 < totN D (blN D L j)) && decide (totN D (blN D L j) ≤ 4 * massN D (blN D L j) j) &&
  decide (0 < totN D (brN D L j)) && decide (totN D (brN D L j) ≤ 4 * massN D (brN D L j) j)
def sideB (D : Dat) (L : LInst) (j : ℕ) : Bool :=
  decide (massN D (brN D L j) j * totN D (blN D L j) ≤ massN D (blN D L j) j * totN D (brN D L j))
def crossB (D : Dat) (L : LInst) (j k : ℕ) : Bool :=
  (decide (blN D L j < blN D L k) && decide (blN D L k < brN D L j) && decide (brN D L j < brN D L k)) ||
  (decide (blN D L k < blN D L j) && decide (blN D L j < brN D L k) && decide (brN D L k < brN D L j))
def matchedB (X : List (ℕ × ℕ)) (j : ℕ) : Bool := X.any fun e => decide (e.1 = j) || decide (e.2 = j)
def pairsL (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun j => (List.range n).map fun k => (j, k)
def stepX (D : Dat) (L : LInst) (X : List (ℕ × ℕ)) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if decide (e.1 < e.2) && goodB D L e.1 && goodB D L e.2 && crossB D L e.1 e.2 &&
      !matchedB X e.1 && !matchedB X e.2 then X ++ [e] else X
def Xl (D : Dat) (L : LInst) : List (ℕ × ℕ) := (pairsL L.2.length).foldl (stepX D L) []
def Jl (D : Dat) (L : LInst) : List ℕ :=
  (List.range L.2.length).filter fun j => goodB D L j && !matchedB (Xl D L) j
def chordL (D : Dat) (L : LInst) : List (ℕ × ℕ) := (Jl D L).map fun j => (blN D L j, brN D L j)
def ordU (D : Dat) (L : LInst) : List (ℕ × List ℕ) :=
  (elimL D.1.2.length (List.range D.1.2.length) (chordL D L)).map fun t =>
    (t.1, (List.range D.1.2.length).filter fun B => decide (B = t.1) || decide (B ∈ t.2))
abbrev Prm := ℕ × List (List ℕ) × List (ℕ × List ℕ) × List (List ℕ) × PiL
def prm (D : Dat) (L : LInst) : Prm :=
  (D.1.2.length, (List.range D.1.2.length).map (rowW D), ordU D L,
    D.2.1.map (fun row => List.range row.length), D.2.2.2)
def piLook (πq : PiL) (U t : List ℕ) : ℕ × ℕ :=
  ((πq.find? fun e => decide (e.1 = (U, t))).map Prod.snd).getD (0, 1)
def tOf (p : Prm) (hist : List ℕ) (v : ℕ) (U : List ℕ) (i : ℕ) : List ℕ :=
  U.map fun B => if B = v then i else hist.getD (p.1 + (p.2.2.1.map Prod.fst).idxOf B) 0
def coordRaw (p : Prm) (hist : List ℕ) : List ℕ :=
  cdw ((p.2.2.2.1.getD (p.2.2.1.getD (hist.length - p.1) (0, [])).1 []).map fun i =>
    piLook p.2.2.2.2 (p.2.2.1.getD (hist.length - p.1) (0, [])).2
      (tOf p hist (p.2.2.1.getD (hist.length - p.1) (0, [])).1
        (p.2.2.1.getD (hist.length - p.1) (0, [])).2 i))
def wtR (p : Prm) (hist : List ℕ) : List ℕ :=
  fixW (if hist.length < p.1 then p.2.1.getD hist.length [] else coordRaw p hist)
def execOf (c : CfgEntry) (j : ℕ) : Option (ℕ × ℕ) :=
  (c.2.find? fun t => decide (t.1 = j)).map fun t => (t.2.1, t.2.2)
def slots (D : Dat) (hist : List ℕ) : List (ℕ × ℕ) :=
  (List.range D.1.2.length).flatMap fun k => (entry D.2.1 k (hist.getD k 0)).1.map fun j' => (k, j')
def slotEx (D : Dat) (hist : List ℕ) (σ : ℕ × ℕ) : Option (ℕ × ℕ) :=
  execOf (entry D.2.1 σ.1 (hist.getD σ.1 0)) σ.2
def compatB (D : Dat) (L : LInst) (hist : List ℕ) (j : ℕ) (σ : ℕ × ℕ) : Bool :=
  match slotEx D hist σ with
  | none => false
  | some iu => decide (iu.1 < L.1) &&
      decide (max (job L j).2.1 iu.2 + (job L j).1 ≤ min (job L j).2.2 (iu.2 + (job L σ.2).1))
def edges (D : Dat) (L : LInst) (hist : List ℕ) : List (ℕ × ℕ) :=
  (List.range L.2.length).flatMap fun j =>
    ((List.range (slots D hist).length).filter fun s =>
      compatB D L hist j ((slots D hist).getD s (0, 0))).map fun s => (j, s)
noncomputable def mmF : List (ℕ × ℕ) → List (ℕ × ℕ) := Classical.choose BM.exists_maxMatch
noncomputable def matchS (D : Dat) (L : LInst) (hist : List ℕ) : LSched :=
  (mmF (edges D L hist)).map fun e =>
    (e.1, ((slotEx D hist ((slots D hist).getD e.2 (0, 0))).getD (0, 0)).1,
      max (job L e.1).2.1 ((slotEx D hist ((slots D hist).getD e.2 (0, 0))).getD (0, 0)).2)
def i2 (D : Dat) (L : LInst) (hist : List ℕ) (B : ℕ) : ℕ :=
  hist.getD (D.1.2.length + ((ordU D L).map Prod.fst).idxOf B) 0
def keepBlk (D : Dat) (L : LInst) (hist : List ℕ) (j : ℕ) : ℕ :=
  if blN D L j = brN D L j then blN D L j
  else if j ∈ Jl D L then
    (if j ∈ (entry D.2.1 (blN D L j) (i2 D L hist (blN D L j))).1 then blN D L j else brN D L j)
  else if sideB D L j then blN D L j else brN D L j
def keepS (D : Dat) (L : LInst) (hist : List ℕ) : LSched :=
  (List.range L.2.length).flatMap fun j =>
    if j ∈ (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))).1 then
      match execOf (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))) j with
      | some iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else []
      | none => []
    else []
noncomputable def outG (D : Dat) (L : LInst) (hist : List ℕ) : LSched :=
  better L (matchS D L hist) (keepS D L hist)
noncomputable def a1F (x : Dat × LInst × ℕ × List Bool) : LSched :=
  outG x.1 x.2.1 (runSeq (wtR (prm x.1 x.2.1)) x.2.2.1 (2 * x.1.1.2.length) [] x.2.2.2)
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
theorem prodL_pos : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → 0 < prodL l := by
  intro l
  suffices h : ∀ c, 0 < c → (∀ a ∈ l, 0 < a) → 0 < l.foldl (· * ·) c from h 1 one_pos
  induction l with
  | nil => intro c hc _; simpa using hc
  | cons a l ih =>
    intro c hc h
    simp only [List.foldl_cons]
    exact ih _ (Nat.mul_pos hc (h a (by simp))) (fun b hb => h b (by simp [hb]))
theorem dvd_prodL : ∀ (l : List ℕ) (a : ℕ), a ∈ l → a ∣ prodL l := by
  intro l
  suffices h : ∀ c a, a ∈ l → a ∣ l.foldl (· * ·) c from fun a ha => h 1 a ha
  induction l with
  | nil => intro c a ha; simp at ha
  | cons b l ih =>
    intro c a ha
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · have : ∀ (l : List ℕ) (c : ℕ), c ∣ l.foldl (· * ·) c := by
        intro l; induction l with
        | nil => intro c; simp
        | cons x l ih2 => intro c; simp only [List.foldl_cons]; exact (dvd_mul_right c x).trans (ih2 _)
      exact (dvd_mul_left a c).trans (this l _)
    · exact ih _ a ha
def cden (l : List (ℕ × ℕ)) : ℕ := prodL (l.map fun e => max e.2 1)
theorem cden_pos (l : List (ℕ × ℕ)) : 0 < cden l :=
  prodL_pos _ (fun a ha => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 ha
    omega)
theorem cdw_length (l : List (ℕ × ℕ)) : (cdw l).length = l.length := by simp [cdw]
theorem cdw_getD (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length) :
    (((cdw l).getD i 0 : ℕ) : ℝ) = (cden l : ℝ) * qOf (l[i]) := by
  unfold cdw qOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  change ((if l[i].2 = 0 then 0 else l[i].1 * (cden l / l[i].2) : ℕ) : ℝ) = _
  split_ifs with h
  · simp [h]
  · have hd : l[i].2 ∣ cden l := by
      apply dvd_prodL
      exact List.mem_map.2 ⟨l[i], List.getElem_mem _, by omega⟩
    rw [Nat.cast_mul, Nat.cast_div hd (by exact_mod_cast h)]
    field_simp
theorem cdw_getD_of_ge (l : List (ℕ × ℕ)) (i : ℕ) (hi : l.length ≤ i) : (cdw l).getD i 0 = 0 := by
  rw [List.getD_eq_default]; simpa [cdw_length] using hi
theorem list_sum_range_nat (l : List ℕ) :
    ((l.sum : ℕ) : ℝ) = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, Nat.cast_add, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]
theorem cdw_sum (l : List (ℕ × ℕ)) :
    (((cdw l).sum : ℕ) : ℝ) = (cden l : ℝ) * ∑ i ∈ Finset.range l.length, qOf (l.getD i (0, 1)) := by
  rw [list_sum_range_nat, cdw_length, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [cdw_getD l i (Finset.mem_range.1 hi), List.getD_eq_getElem _ _ (Finset.mem_range.1 hi)]
theorem mem_jobsF {n : ℕ} {l : List ℕ} {j : Fin n} : j ∈ jobsF n l ↔ (j : ℕ) ∈ l := by
  unfold jobsF
  simp only [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    split_ifs at h with h'
    · cases h; exact ha
  · intro h
    exact ⟨j, h, by simp [j.2]⟩
theorem ofInst_len (I : Instance) : (ofInst I).2.length = I.n := by simp [ofInst]
theorem job_ofInst (I : Instance) (j : Fin I.n) : job (ofInst I) j = (I.p j, I.r j, I.d j) := by
  simp [job, ofInst, List.getD_eq_getElem]
theorem card_filter_fin (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun k : Fin n => p k).card = ((List.range n).filter fun k => decide (p k)).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨hk, h⟩; exact ⟨⟨k, hk⟩, h, rfl⟩
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem hiP_eq (hP : PartOf pl P) (k : Fin P.len) : hiP pl k = P.hi k := by
  unfold hiP Partition.hi
  have := hP.2.2.1 ⟨k + 1, by omega⟩
  rw [this]; rfl
theorem blN_eq (hP : PartOf pl P) (j : Fin I.n) :
    blN (pl, cfg, xq, πq) (ofInst I) j = P.BL j := by
  unfold blN Partition.BL
  rw [job_ofInst, hP.1]
  have : (Finset.univ.filter fun k : Fin P.len => P.hi k ≤ I.r j) =
      Finset.univ.filter fun k : Fin P.len => hiP pl k ≤ I.r j := by
    ext k; simp [hiP_eq hP k]
  rw [this, card_filter_fin P.len (fun k => hiP pl k ≤ I.r j)]
theorem brN_eq (hP : PartOf pl P) (j : Fin I.n) :
    brN (pl, cfg, xq, πq) (ofInst I) j = P.BR j := by
  unfold brN Partition.BR
  rw [job_ofInst, hP.1]
  have : (Finset.univ.filter fun k : Fin P.len => P.hi k < I.d j) =
      Finset.univ.filter fun k : Fin P.len => hiP pl k < I.d j := by
    ext k; simp [hiP_eq hP k]
  rw [this, card_filter_fin P.len (fun k => hiP pl k < I.d j)]
theorem sum_filter_range (n : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) :
    ((((List.range n).filter p).map f).sum : ℝ) = ∑ i ∈ Finset.range n, if p i then (f i : ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, Nat.cast_add, ih,
      Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]
theorem clen_ge (hR : Rep I P K cfg xq πq s π) (t : ℕ) (ht : P.len ≤ t) : clen cfg t = 0 := by
  unfold clen
  rw [List.getD_eq_default _ _ (by rw [hR.1.1]; exact ht)]; rfl
theorem entry_eq (k : ℕ) (i : ℕ) (hi : i < clen cfg k) : entry cfg k i = (cfg.getD k [])[i] := by
  unfold entry; exact List.getD_eq_getElem _ _ hi
theorem x_entry (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) (i : ℕ) (hi : i < clen cfg k) :
    s.x k (jobsF I.n (entry cfg k i).1) = qOf ((xq.getD k []).getD i (0, 1)) := by
  rw [entry_eq k i hi]; exact (hR.2.1 k i hi).1
theorem store_entry (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) (i : ℕ) (hi : i < clen cfg k) :
    s.store k (jobsF I.n (entry cfg k i).1) = schedOf I (entry cfg k i).2 := by
  rw [entry_eq k i hi]; exact (hR.2.1 k i hi).2
theorem configs_eq (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) :
    P.configs K k = (Finset.range (clen cfg k)).image fun i => jobsF I.n (entry cfg k i).1 := by
  ext C
  rw [(hR.1.2 k).2.1 C, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨i, Finset.mem_range.2 hi, by rw [entry_eq k i hi]⟩
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < clen cfg k := Finset.mem_range.1 hi
    exact ⟨_, List.getElem_mem hi', by rw [entry_eq k i hi']⟩
theorem entry_inj (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) {i i' : ℕ} (hi : i < clen cfg k)
    (hi' : i' < clen cfg k) (h : jobsF I.n (entry cfg k i).1 = jobsF I.n (entry cfg k i').1) :
    i = i' := by
  have hnd := (hR.1.2 k).1
  rw [entry_eq k i hi, entry_eq k i' hi'] at h
  have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by simpa [clen] using hi)
    (hj := by simpa [clen] using hi')).1 (by simpa using h)
  exact this
theorem sum_configs (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) (f : Finset (Fin I.n) → ℝ) :
    ∑ C ∈ P.configs K k, f C = ∑ i ∈ Finset.range (clen cfg k), f (jobsF I.n (entry cfg k i).1) := by
  rw [configs_eq hR k, Finset.sum_image]
  intro i hi i' hi' h
  exact entry_inj hR k (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') h
theorem qsum (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) :
    ∑ i ∈ Finset.range (clen cfg k), qOf ((xq.getD k []).getD i (0, 1)) = 1 := by
  rw [← s.x_sum k, sum_configs hR k]
  exact Finset.sum_congr rfl fun i hi => (x_entry hR k i (Finset.mem_range.1 hi)).symm
def rowL (D : Dat) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (clen D.2.1 k)).map fun i => (D.2.2.1.getD k []).getD i (0, 1)
theorem rowW_eq (D : Dat) (k : ℕ) : rowW D k = cdw (rowL D k) := rfl
theorem rowW_getD (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) (i : ℕ) (hi : i < clen cfg k) :
    (((rowW (pl, cfg, xq, πq) k).getD i 0 : ℕ) : ℝ) =
      cden (rowL (pl, cfg, xq, πq) k) * s.x k (jobsF I.n (entry cfg k i).1) := by
  rw [rowW_eq, cdw_getD _ i (by simpa [rowL] using hi), x_entry hR k i hi]
  simp [rowL]
theorem rowW_length (D : Dat) (k : ℕ) : (rowW D k).length = clen D.2.1 k := by
  simp [rowW_eq, cdw_length, rowL]
theorem totN_eq (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) :
    (totN (pl, cfg, xq, πq) k : ℝ) = cden (rowL (pl, cfg, xq, πq) k) := by
  unfold totN
  rw [rowW_eq, cdw_sum]
  have : (rowL (pl, cfg, xq, πq) k).length = clen cfg k := by simp [rowL]
  rw [this]
  have h2 : ∑ i ∈ Finset.range (clen cfg k), qOf ((rowL (pl, cfg, xq, πq) k).getD i (0, 1)) =
      ∑ i ∈ Finset.range (clen cfg k), qOf ((xq.getD k []).getD i (0, 1)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem _ _ (by simpa [rowL] using Finset.mem_range.1 hi)]
    simp [rowL]
  rw [h2, qsum hR k, mul_one]
theorem totN_pos (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) : 0 < totN (pl, cfg, xq, πq) k := by
  have h := totN_eq (pl := pl) hR k
  have h2 := cden_pos (rowL (pl, cfg, xq, πq) k)
  exact_mod_cast (show (0 : ℝ) < totN (pl, cfg, xq, πq) k by rw [h]; exact_mod_cast h2)
theorem massN_eq (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) (j : Fin I.n) :
    (massN (pl, cfg, xq, πq) k j : ℝ) = cden (rowL (pl, cfg, xq, πq) k) * s.y j k := by
  unfold massN ConfigSol.y
  rw [sum_filter_range, Finset.sum_filter, sum_configs hR k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp only [decide_eq_true_eq, mem_jobsF]
  split_ifs with h
  · exact rowW_getD hR k i hi'
  · simp
theorem yN_eq (hR : Rep I P K cfg xq πq s π) (j : Fin I.n) (t : ℕ) :
    s.yN j t = (massN (pl, cfg, xq, πq) t j : ℝ) / totN (pl, cfg, xq, πq) t := by
  unfold ConfigSol.yN
  split_ifs with ht
  · have h1 := massN_eq (pl := pl) hR ⟨t, ht⟩ j
    have h2 := totN_eq (pl := pl) hR ⟨t, ht⟩
    simp only at h1 h2
    rw [h1, h2]
    have := cden_pos (rowL (pl, cfg, xq, πq) t)
    field_simp
  · have h0 := clen_ge hR t (by omega)
    simp [massN, totN, rowW_eq, rowL, h0, cdw]
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open L22
section Props
variable {α : Type*} [LinearOrder α]
theorem elimF_props : ∀ (k : ℕ) (V : Finset α) (E : Finset (α × α)), V.card = k → ValidE V E → NC E →
    ((elimF k V E).map Prod.fst).Nodup ∧ ((elimF k V E).map Prod.fst).toFinset = V ∧
    (∀ q (hq : q < (elimF k V E).length),
      ((elimF k V E)[q]).2 ⊆ (((elimF k V E).take q).map Prod.fst).toFinset) ∧
    (∀ t ∈ elimF k V E, (t.2 = ∅ ∨ (t.2.Nonempty ∧ t.1 ∉ t.2 ∧ (insert t.1 t.2).card ≤ 3)) ∧
      insert t.1 t.2 ⊆ V)
  | 0, V, E, hk, _, _ => by
    have : V = ∅ := Finset.card_eq_zero.1 hk
    subst this; simp [elimF]
  | k + 1, V, E, hk, hE, hNC => by
    by_cases h1 : V.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h1
      simp [elimF]
    · have h2 : 2 ≤ V.card := by omega
      obtain ⟨t, ht, hsp⟩ := nbRuleG_spec V E h2 hE hNC
      obtain ⟨hv, hR, hRne, hcard, _, hE', hNC', _, _⟩ := hsp
      have hk' : (V.erase t.1).card = k := by rw [Finset.card_erase_of_mem hv]; omega
      obtain ⟨A1, A2, A3, A4⟩ := elimF_props k (V.erase t.1) t.2.2 hk' hE' hNC'
      have hel : elimF (k + 1) V E = elimF k (V.erase t.1) t.2.2 ++ [(t.1, t.2.1)] := by
        rw [elimF, dif_neg h1, ht]
      rw [hel]
      have hvR : t.1 ∉ t.2.1 := fun h => by simpa using hR h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        refine ⟨A1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb
        intro hab
        have : a ∈ ((elimF k (V.erase t.1) t.2.2).map Prod.fst).toFinset := List.mem_toFinset.2 ha
        rw [hab] at this
        rw [A2] at this; simp at this
      · rw [List.map_append, List.toFinset_append, A2]
        simp [Finset.insert_erase hv]
      · intro q hq
        simp only [List.length_append, List.length_cons, List.length_nil] at hq
        rcases Nat.lt_or_ge q (elimF k (V.erase t.1) t.2.2).length with hq' | hq'
        · rw [List.getElem_append_left hq', List.take_append_of_le_length hq'.le]
          exact A3 q hq'
        · have hq2 : q = (elimF k (V.erase t.1) t.2.2).length := by omega
          subst hq2
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero, List.take_left', A2]
          exact hR
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨B1, B2⟩ := A4 u hu
          exact ⟨B1, B2.trans (Finset.erase_subset _ _)⟩
        · simp only [List.mem_singleton] at hu
          subst hu
          refine ⟨Or.inr ⟨hRne, hvR, hcard⟩, ?_⟩
          exact Finset.insert_subset hv (hR.trans (Finset.erase_subset _ _))
end Props
section Law
variable {I : Instance} {P : Partition I.T} (St : Fin P.len → Finset (Finset (Fin I.n)))
  (π : Finset (Fin P.len) → Tuple I P → ℝ)
noncomputable def gF (v : Fin P.len) (R : Finset (Fin P.len)) (C : Tuple I P) : ℝ :=
  π (insert v R) (restrictT (insert v R) C) / (if R = ∅ then 1 else π R (restrictT R C))
theorem lawRec_prod : ∀ (k : ℕ) (V : Finset (Fin P.len)) (E : Finset (Fin P.len × Fin P.len)),
    V.card = k → ValidE V E → NC E → ∀ C ∈ Box St V,
    lawRec St π nbRule k V E C = ((elimF k V E).map fun t => gF π t.1 t.2 C).prod
  | 0, V, E, hk, _, _, C, hC => by
    have : V = ∅ := Finset.card_eq_zero.1 hk
    subst this
    rw [Box_empty, Finset.mem_singleton] at hC
    simp [lawRec, elimF, hC]
  | k + 1, V, E, hk, hE, hNC, C, hC => by
    by_cases h1 : V.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 h1
      simp only [lawRec, h1, if_true, elimF, dif_pos, Finset.min'_singleton]
      simp [gF, restrictT_self hC]
    · have h2 : 2 ≤ V.card := by omega
      obtain ⟨t, ht, hsp⟩ := nbRuleG_spec V E h2 hE hNC
      obtain ⟨hv, hR, hRne, hcard, _, hE', hNC', _, _⟩ := hsp
      have hk' : (V.erase t.1).card = k := by rw [Finset.card_erase_of_mem hv]; omega
      have hel : elimF (k + 1) V E = elimF k (V.erase t.1) t.2.2 ++ [(t.1, t.2.1)] := by
        rw [elimF, dif_neg h1, ht]
      have hlaw : lawRec St π nbRule (k + 1) V E =
          extend St π (lawRec St π nbRule k (V.erase t.1) t.2.2) V t.1 t.2.1 := by
        rw [lawRec, if_neg h1]
        change (match nbRuleG V E with
          | some t => extend St π (lawRec St π nbRule k (V.erase t.1) t.2.2) V t.1 t.2.1
          | none => fun _ => 0) = _
        rw [ht]
      rw [hlaw, hel, extend, if_pos hC]
      have hC' := restrictT_mem_Box hC (Finset.erase_subset t.1 V)
      rw [lawRec_prod k (V.erase t.1) t.2.2 hk' hE' hNC' _ hC', List.map_append, List.prod_append]
      have A4 := (elimF_props k (V.erase t.1) t.2.2 hk' hE' hNC').2.2.2
      have hRne' : t.2.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hRne
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_div_assoc]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro u hu
        have hsub := (A4 u hu).2
        unfold gF
        rw [restrictT_restrictT hsub]
        split_ifs with h
        · rfl
        · rw [restrictT_restrictT ((Finset.subset_insert _ _).trans hsub)]
      · simp [gF, hRne']
end Law
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp
section Greedy
variable (D : Dat) (L : LInst)
theorem matchedB_mono {X Y : List (ℕ × ℕ)} (h : X <+: Y) {j : ℕ} (hj : matchedB X j = true) :
    matchedB Y j = true := by
  unfold matchedB at *
  rw [List.any_eq_true] at *
  obtain ⟨e, he, h2⟩ := hj
  exact ⟨e, h.subset he, h2⟩
theorem matchedB_iff (X : List (ℕ × ℕ)) (j : ℕ) : matchedB X j = true ↔ ∃ e ∈ X, e.1 = j ∨ e.2 = j := by
  simp [matchedB]
theorem fold_prefix : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), X0 <+: l.foldl (stepX D L) X0
  | [], X0 => List.prefix_refl _
  | e :: l, X0 => by
    simp only [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (fold_prefix l _)
    unfold stepX
    split_ifs
    · exact List.prefix_append _ _
    · exact List.prefix_refl _
def XInv (X : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ X, e.1 < e.2 ∧ goodB D L e.1 = true ∧ goodB D L e.2 = true ∧ crossB D L e.1 e.2 = true) ∧
  X.Pairwise fun e e' => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2
theorem fold_inv : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), XInv D L X0 → XInv D L (l.foldl (stepX D L) X0)
  | [], X0, h => h
  | e :: l, X0, h => by
    simp only [List.foldl_cons]
    apply fold_inv l
    unfold stepX
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      refine ⟨fun e' he' => ?_, ?_⟩
      · rcases List.mem_append.1 he' with he' | he'
        · exact h.1 e' he'
        · simp only [List.mem_singleton] at he'; subst he'; exact ⟨h1, h2, h3, h4⟩
      · rw [List.pairwise_append]
        refine ⟨h.2, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb; subst hb
        have n5 : ¬ (∃ e ∈ X0, e.1 = b.1 ∨ e.2 = b.1) := by rw [← matchedB_iff]; simp [h5]
        have n6 : ¬ (∃ e ∈ X0, e.1 = b.2 ∨ e.2 = b.2) := by rw [← matchedB_iff]; simp [h6]
        refine ⟨fun hh => n5 ⟨a, ha, Or.inl hh⟩, fun hh => n6 ⟨a, ha, Or.inl hh⟩,
          fun hh => n5 ⟨a, ha, Or.inr hh⟩, fun hh => n6 ⟨a, ha, Or.inr hh⟩⟩
    · exact h
theorem fold_max : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), ∀ e ∈ l, e.1 < e.2 → goodB D L e.1 = true →
    goodB D L e.2 = true → crossB D L e.1 e.2 = true →
    matchedB (l.foldl (stepX D L) X0) e.1 = true ∨ matchedB (l.foldl (stepX D L) X0) e.2 = true
  | [], _, e, he, _, _, _, _ => by simp at he
  | e' :: l, X0, e, he, h1, h2, h3, h4 => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he
    · have hp := fold_prefix D L l (stepX D L X0 e)
      unfold stepX at hp ⊢
      by_cases hm1 : matchedB X0 e.1 = true
      · left; apply matchedB_mono hp
        split_ifs
        · exact matchedB_mono (List.prefix_append _ _) hm1
        · exact hm1
      by_cases hm2 : matchedB X0 e.2 = true
      · right; apply matchedB_mono hp
        split_ifs
        · exact matchedB_mono (List.prefix_append _ _) hm2
        · exact hm2
      have hc : (decide (e.1 < e.2) && goodB D L e.1 && goodB D L e.2 && crossB D L e.1 e.2 &&
          !matchedB X0 e.1 && !matchedB X0 e.2) = true := by
        simp only [Bool.not_eq_true] at hm1 hm2
        simp [h1, h2, h3, h4, hm1, hm2]
      rw [if_pos hc] at hp ⊢
      left; apply matchedB_mono hp
      rw [matchedB_iff]; exact ⟨e, by simp, Or.inl rfl⟩
    · exact fold_max l _ e he h1 h2 h3 h4
theorem mem_pairsL {n j k : ℕ} : (j, k) ∈ pairsL n ↔ j < n ∧ k < n := by
  simp [pairsL]
theorem Xl_inv : XInv D L (Xl D L) := fold_inv D L _ [] ⟨by simp, List.Pairwise.nil⟩
theorem Xl_max (j k : ℕ) (hj : j < L.2.length) (hk : k < L.2.length) (hjk : j < k)
    (h1 : goodB D L j = true) (h2 : goodB D L k = true) (h3 : crossB D L j k = true) :
    matchedB (Xl D L) j = true ∨ matchedB (Xl D L) k = true :=
  fold_max D L _ [] (j, k) (mem_pairsL.2 ⟨hj, hk⟩) hjk h1 h2 h3
theorem Xl_bound : ∀ e ∈ Xl D L, e.1 < L.2.length ∧ e.2 < L.2.length := by
  have : ∀ (l : List (ℕ × ℕ)) (X0 : List (ℕ × ℕ)), (∀ e ∈ X0, e.1 < L.2.length ∧ e.2 < L.2.length) →
      (∀ e ∈ l, e.1 < L.2.length ∧ e.2 < L.2.length) →
      ∀ e ∈ l.foldl (stepX D L) X0, e.1 < L.2.length ∧ e.2 < L.2.length := by
    intro l
    induction l with
    | nil => intro X0 h _; simpa using h
    | cons a l ih =>
      intro X0 h0 hl
      simp only [List.foldl_cons]
      apply ih _ _ (fun e he => hl e (by simp [he]))
      unfold stepX
      split_ifs
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact h0 e he
        · simp only [List.mem_singleton] at he; subst he; exact hl _ (by simp)
      · exact h0
  exact this _ [] (by simp) (fun e he => by
    obtain ⟨a, b⟩ := e
    exact mem_pairsL.1 he)
end Greedy
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem BR_le (j : Fin I.n) : P.BR j ≤ P.len := by
  unfold Partition.BR
  exact (Finset.card_filter_le _ _).trans (by simp)
theorem BR_lt (j : Fin I.n) (h : 0 < P.len) : P.BR j < P.len := by
  unfold Partition.BR
  have hlast : (⟨P.len - 1, by omega⟩ : Fin P.len) ∉ Finset.univ.filter fun k : Fin P.len => P.hi k < I.d j := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    unfold Partition.hi
    have : (⟨P.len - 1, by omega⟩ : Fin P.len).succ = Fin.last P.len := by ext; simp; omega
    rw [this, P.pt_last]
    exact Finset.le_sup (f := I.d) (Finset.mem_univ j)
  calc _ < (Finset.univ : Finset (Fin P.len)).card :=
        Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hlast (h (Finset.mem_univ _))⟩
    _ = P.len := by simp
theorem global_lt (hI : I.Valid) (j : Fin I.n) (h : P.IsGlobal j) : P.BL j < P.len ∧ P.BR j < P.len := by
  have h0 : 0 < P.len := by
    by_contra h0
    have : P.len = 0 := by omega
    apply h
    unfold Partition.BL Partition.BR
    have hu : (Finset.univ : Finset (Fin P.len)) = ∅ := by
      ext k; exact absurd k.2 (by omega)
    simp [hu]
  have hbr := BR_lt j h0
  refine ⟨?_, hbr⟩
  have : P.BL j ≤ P.len := by
    unfold Partition.BL; exact (Finset.card_filter_le _ _).trans (by simp)
  rcases Nat.lt_or_ge (P.BL j) P.len with h1 | h1
  · exact h1
  · exfalso; have := L22.BL_le_BR (P := P) hI j; omega
variable (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hP hR
theorem a_eq (j : Fin I.n) : s.a j = (massN (pl, cfg, xq, πq) (blN (pl, cfg, xq, πq) (ofInst I) j) j : ℝ) /
    totN (pl, cfg, xq, πq) (blN (pl, cfg, xq, πq) (ofInst I) j) := by
  rw [blN_eq hP]; exact yN_eq hR j _
theorem b_eq (j : Fin I.n) : s.b j = (massN (pl, cfg, xq, πq) (brN (pl, cfg, xq, πq) (ofInst I) j) j : ℝ) /
    totN (pl, cfg, xq, πq) (brN (pl, cfg, xq, πq) (ofInst I) j) := by
  rw [brN_eq hP]; exact yN_eq hR j _
omit hP hR in
theorem quarter_iff (M T : ℕ) : (1 : ℝ) / 4 ≤ (M : ℝ) / T ↔ 0 < T ∧ T ≤ 4 * M := by
  rcases Nat.eq_zero_or_pos T with h | h
  · subst h; simp
  · have hT : (0 : ℝ) < T := by exact_mod_cast h
    rw [div_le_div_iff₀ (by norm_num) hT]
    constructor
    · intro h2; exact ⟨h, by exact_mod_cast (by linarith : (T : ℝ) ≤ 4 * M)⟩
    · rintro ⟨_, h2⟩; have : (T : ℝ) ≤ 4 * M := by exact_mod_cast h2
      linarith
theorem goodB_iff (j : Fin I.n) : goodB (pl, cfg, xq, πq) (ofInst I) j = true ↔ s.IsGood j := by
  unfold goodB ConfigSol.IsGood Partition.IsGlobal
  rw [a_eq hP hR, b_eq hP hR, quarter_iff, quarter_iff, ← blN_eq hP (cfg := cfg) (xq := xq) (πq := πq),
    ← brN_eq hP (cfg := cfg) (xq := xq) (πq := πq)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto
omit hR in
theorem crossB_iff (j k : Fin I.n) : crossB (pl, cfg, xq, πq) (ofInst I) j k = true ↔ P.Cross j k := by
  unfold crossB Partition.Cross
  rw [blN_eq hP, blN_eq hP, brN_eq hP, brN_eq hP]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
theorem side_ok (hI : I.Valid) : s.SideRule fun j => sideB (pl, cfg, xq, πq) (ofInst I) j := by
  intro j hg
  have hlt := global_lt hI j hg
  have hTL := totN_pos (pl := pl) hR ⟨_, hlt.1⟩
  have hTR := totN_pos (pl := pl) hR ⟨_, hlt.2⟩
  simp only at hTL hTR
  rw [← blN_eq hP (cfg := cfg) (xq := xq) (πq := πq)] at hTL
  rw [← brN_eq hP (cfg := cfg) (xq := xq) (πq := πq)] at hTR
  rw [a_eq hP hR, b_eq hP hR]
  unfold sideB
  set ML := massN (pl, cfg, xq, πq) (blN (pl, cfg, xq, πq) (ofInst I) j) j
  set MR := massN (pl, cfg, xq, πq) (brN (pl, cfg, xq, πq) (ofInst I) j) j
  set TL := totN (pl, cfg, xq, πq) (blN (pl, cfg, xq, πq) (ofInst I) j)
  set TR := totN (pl, cfg, xq, πq) (brN (pl, cfg, xq, πq) (ofInst I) j)
  have hTL' : (0 : ℝ) < TL := by exact_mod_cast hTL
  have hTR' : (0 : ℝ) < TR := by exact_mod_cast hTR
  constructor
  · intro h
    have h' : (MR : ℝ) * TL ≤ ML * TR := by exact_mod_cast of_decide_eq_true h
    rw [div_le_div_iff₀ hTR' hTL']; linarith
  · intro h
    have h' : ¬ (MR * TL ≤ ML * TR) := by simpa using h
    have h'' : (ML : ℝ) * TR < MR * TL := by exact_mod_cast (Nat.lt_of_not_le h')
    rw [div_le_div_iff₀ hTL' hTR']; linarith
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem sort_map_val {len : ℕ} (S : Finset (Fin len)) :
    (S.sort (· ≤ ·)).map Fin.val = (List.range len).filter fun B => decide (∃ h : B < len, (⟨B, h⟩ : Fin len) ∈ S) := by
  apply List.SortedLT.eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    exact (S.sortedLT_sort.pairwise).map _ (fun a b h => h)
  · apply List.Pairwise.sortedLT
    exact List.pairwise_lt_range.filter _
  · intro B
    simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, b.2, hb⟩
    · rintro ⟨_, h, hb⟩; exact ⟨_, hb, rfl⟩
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
noncomputable def XF (D : Dat) (I : Instance) : Finset (Fin I.n × Fin I.n) :=
  Finset.univ.filter fun e => ((e.1 : ℕ), (e.2 : ℕ)) ∈ Xl D (ofInst I)
theorem matched_iff (D : Dat) (j : Fin I.n) :
    ConfigSol.Matched (XF D I) j ↔ matchedB (Xl D (ofInst I)) j = true := by
  rw [matchedB_iff]
  unfold ConfigSol.Matched XF
  constructor
  · rintro ⟨e, he, h⟩
    refine ⟨_, (Finset.mem_filter.1 he).2, ?_⟩
    rcases h with h | h <;> [left; right] <;> rw [h]
  · rintro ⟨e, he, h⟩
    have hb := Xl_bound D (ofInst I) e he
    rw [ofInst_len] at hb
    refine ⟨(⟨e.1, hb.1⟩, ⟨e.2, hb.2⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using he⟩, ?_⟩
    rcases h with h | h <;> [left; right] <;> ext <;> simp [h]
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hP hR
theorem XF_max : s.IsMaximalCrossMatching (XF (pl, cfg, xq, πq) I) := by
  have hinv := Xl_inv (pl, cfg, xq, πq) (ofInst I)
  refine ⟨fun e he => ?_, fun e he e' he' hne => ?_, fun j k hj hk hc => ?_⟩
  · have h := hinv.1 _ (Finset.mem_filter.1 he).2
    exact ⟨(goodB_iff hP hR e.1).1 h.2.1, (goodB_iff hP hR e.2).1 h.2.2.1, (crossB_iff hP e.1 e.2).1 h.2.2.2⟩
  · have hne' : ((e.1 : ℕ), (e.2 : ℕ)) ≠ ((e'.1 : ℕ), (e'.2 : ℕ)) := by
      intro h; apply hne
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have : Std.Symm (fun e e' : ℕ × ℕ => e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) :=
      ⟨fun a b h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩⟩
    have h := hinv.2.forall (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2 hne'
    simp only at h
    exact ⟨fun h' => h.1 (by rw [h']), fun h' => h.2.1 (by rw [h']), fun h' => h.2.2.1 (by rw [h']),
      fun h' => h.2.2.2 (by rw [h'])⟩
  · rw [matched_iff, matched_iff]
    have gj := (goodB_iff hP hR j).2 hj
    have gk := (goodB_iff hP hR k).2 hk
    have hjn : (j : ℕ) < (ofInst I).2.length := by rw [ofInst_len]; exact j.2
    have hkn : (k : ℕ) < (ofInst I).2.length := by rw [ofInst_len]; exact k.2
    rcases lt_trichotomy (j : ℕ) k with h | h | h
    · exact Xl_max _ _ j k hjn hkn h gj gk ((crossB_iff hP j k).2 hc)
    · exfalso
      have : j = k := Fin.ext h
      subst this
      unfold Partition.Cross at hc; omega
    · have hc' : P.Cross k j := by unfold Partition.Cross at hc ⊢; tauto
      exact (Xl_max _ _ k j hkn hjn h gk gj ((crossB_iff hP k j).2 hc')).symm
theorem mem_Jl (j : Fin I.n) :
    (j : ℕ) ∈ Jl (pl, cfg, xq, πq) (ofInst I) ↔ j ∈ s.coordSet (XF (pl, cfg, xq, πq) I) ∅ := by
  unfold Jl ConfigSol.coordSet
  simp only [List.mem_filter, List.mem_range, ofInst_len, Bool.and_eq_true, Bool.not_eq_true',
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, not_false_eq_true, and_true]
  rw [goodB_iff hP hR, matched_iff]
  simp [j.2]
theorem Jl_lt (j : ℕ) (hj : j ∈ Jl (pl, cfg, xq, πq) (ofInst I)) : j < I.n := by
  unfold Jl at hj
  simp only [List.mem_filter, List.mem_range, ofInst_len] at hj
  exact hj.1
include hI in
theorem chordL_lt (e : ℕ × ℕ) (he : e ∈ chordL (pl, cfg, xq, πq) (ofInst I)) :
    e.1 < P.len ∧ e.2 < P.len := by
  unfold chordL at he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
  have hjn := Jl_lt hP hR j hj
  have hJ := (mem_Jl hP hR ⟨j, hjn⟩).1 hj
  have hg : s.IsGood ⟨j, hjn⟩ := (Finset.mem_filter.1 hJ).2.1
  have := global_lt hI ⟨j, hjn⟩ hg.1
  simp only
  rw [blN_eq hP ⟨j, hjn⟩, brN_eq hP ⟨j, hjn⟩]
  exact this
omit hP hR in
noncomputable def ElF (D : Dat) (I : Instance) (P : Partition I.T) : List (Fin P.len × Fin P.len) :=
  (chordL D (ofInst I)).filterMap fun e =>
    if h : e.1 < P.len ∧ e.2 < P.len then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
include hI in
theorem ElF_map : (ElF (pl, cfg, xq, πq) I P).map (Prod.map Fin.val Fin.val) = chordL (pl, cfg, xq, πq) (ofInst I) := by
  unfold ElF
  have h := chordL_lt hI hP hR
  generalize chordL (pl, cfg, xq, πq) (ofInst I) = l at h ⊢
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := h e (by simp)
    rw [List.filterMap_cons, dif_pos he]
    simp only [List.map_cons]
    rw [ih (fun e' he' => h e' (by simp [he']))]
    rfl
include hI in
theorem ElF_toFinset : (ElF (pl, cfg, xq, πq) I P).toFinset = chords P (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) := by
  ext e
  rw [List.mem_toFinset]
  unfold chords
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro he
    have he' : (e.1.val, e.2.val) ∈ chordL (pl, cfg, xq, πq) (ofInst I) := by
      rw [← ElF_map hI hP hR]; exact List.mem_map.2 ⟨e, he, rfl⟩
    unfold chordL at he'
    obtain ⟨j, hj, hje⟩ := List.mem_map.1 he'
    have hjn := Jl_lt hP hR j hj
    simp only [Prod.mk.injEq] at hje
    refine ⟨⟨j, hjn⟩, (mem_Jl hP hR ⟨j, hjn⟩).1 hj, ?_, ?_⟩
    · rw [← hje.1, blN_eq hP ⟨j, hjn⟩]
    · rw [← hje.2, brN_eq hP ⟨j, hjn⟩]
  · rintro ⟨j, hj, h1, h2⟩
    have hj' := (mem_Jl hP hR j).2 hj
    have hm : ((e.1 : ℕ), (e.2 : ℕ)) ∈ chordL (pl, cfg, xq, πq) (ofInst I) := by
      unfold chordL
      refine List.mem_map.2 ⟨j, hj', ?_⟩
      rw [blN_eq hP, brN_eq hP, h1, h2]
    rw [← ElF_map hI hP hR] at hm
    obtain ⟨e', he', hee⟩ := List.mem_map.1 hm
    have : e' = e := by
      simp only [Prod.map, Prod.mk.injEq] at hee
      exact Prod.ext (Fin.ext hee.1) (Fin.ext hee.2)
    rwa [← this]
omit hP hR in
noncomputable def ordF (D : Dat) (I : Instance) (P : Partition I.T) (s : ConfigSol I P K) :
    List (Fin P.len × Finset (Fin P.len)) :=
  elimF P.len Finset.univ (chords P (s.coordSet (XF D I) ∅))
include hI in
theorem ordU_eq : ordU (pl, cfg, xq, πq) (ofInst I) =
    (ordF (pl, cfg, xq, πq) I P s).map fun t =>
      ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val) := by
  unfold ordU ordF
  have hlen : (pl, cfg, xq, πq).1.2.length = P.len := hP.1
  rw [hlen, ← ElF_toFinset hI hP hR, ← List.toFinset_finRange,
    elimF_eq P.len _ _ (List.pairwise_lt_finRange P.len), ← ElF_map hI hP hR]
  have hr : List.range P.len = (List.finRange P.len).map Fin.val := by simp
  rw [hr, elimL_map Fin.val Fin.val_strictMono, List.map_map, List.map_map, ← hr]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  rw [sort_map_val]
  apply List.filter_congr
  intro B hB
  have hB' := List.mem_range.1 hB
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨b, hb, rfl⟩)
    · exact ⟨hB', Or.inl (Fin.ext (by simpa using h))⟩
    · exact ⟨hB', Or.inr hb⟩
  · rintro ⟨_, h | h⟩
    · left; simp [← h]
    · right; exact ⟨_, h, rfl⟩
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem lookup_eq_find {α β : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (l : List (α × β)) (a : α) :
    l.lookup a = (l.find? fun e => decide (e.1 = a)).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨b, c⟩
    simp only [List.lookup, List.find?_cons]
    by_cases h : b = a
    · subst h
      simp only [beq_self_eq_true, decide_true, Option.map_some]
    · have h' : (a == b) = false := beq_false_of_ne (Ne.symm h)
      simp only [h', decide_eq_false h, ih]
theorem qOf_piLook (πq : PiL) (U t : List ℕ) : qOf (piLook πq U t) = piAt πq U t := by
  unfold piLook piAt
  rw [lookup_eq_find]
  cases (πq.find? fun e => decide (e.1 = (U, t))) <;> simp [qOf]
theorem probFrom_eq_prod (wt : List ℕ → List ℕ) : ∀ (l hist : List ℕ),
    probFrom wt hist l = ∏ q ∈ Finset.range l.length, wn wt (hist ++ l.take q) (l.getD q 0)
  | [], _ => by simp [probFrom]
  | i :: l, hist => by
    rw [probFrom, probFrom_eq_prod wt l, List.length_cons, Finset.prod_range_succ']
    simp [mul_comm]
theorem fixW_of_pos {w : List ℕ} (h : 0 < w.sum) : fixW w = w := by
  unfold fixW; rw [if_neg (by omega)]
theorem wn_fixW_ge (w : List ℕ) (hist : List ℕ) (wt : List ℕ → List ℕ) (hw : wt hist = fixW w)
    (i : ℕ) (g : ℝ) (hg : 0 < w.sum → g ≤ ((w.getD i 0 : ℕ) : ℝ) / (w.sum : ℝ)) (hg0 : w.sum = 0 → g ≤ 0) :
    g ≤ wn wt hist i := by
  unfold wn; rw [hw]
  rcases Nat.eq_zero_or_pos w.sum with h | h
  · refine (hg0 h).trans ?_
    unfold fixW; rw [if_pos h]; positivity
  · rw [fixW_of_pos h]; exact hg h
noncomputable def ιx {n : ℕ} (cfg : CfgL) (k : ℕ) (C : Finset (Fin n)) : ℕ :=
  if h : ∃ i, i < clen cfg k ∧ jobsF n (entry cfg k i).1 = C then Nat.find h else 0
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem ιx_spec (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) {C : Finset (Fin I.n)}
    (hC : C ∈ P.configs K k) : ιx cfg k C < clen cfg k ∧ jobsF I.n (entry cfg k (ιx cfg k C)).1 = C := by
  have hex : ∃ i, i < clen cfg k ∧ jobsF I.n (entry cfg k i).1 = C := by
    rw [configs_eq hR k, Finset.mem_image] at hC
    obtain ⟨i, hi, h⟩ := hC
    exact ⟨i, Finset.mem_range.1 hi, h⟩
  unfold ιx; rw [dif_pos hex]
  exact Nat.find_spec hex
theorem ιx_entry (hR : Rep I P K cfg xq πq s π) (k : Fin P.len) {i : ℕ} (hi : i < clen cfg k) :
    ιx cfg k (jobsF I.n (entry cfg k i).1) = i := by
  have hC : jobsF I.n (entry cfg k i).1 ∈ P.configs K k := by
    rw [configs_eq hR k]; exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  have h := ιx_spec hR k hC
  exact entry_inj hR k h.1 hi h.2
noncomputable def Φ1 (cfg : CfgL) (ω : Tuple I P) : List ℕ :=
  (List.finRange P.len).map fun (B : Fin P.len) => ιx cfg B (ω B)
noncomputable def Φ2 (cfg : CfgL) (ord : List (Fin P.len × Finset (Fin P.len))) (ω : Tuple I P) :
    List ℕ :=
  ord.map fun t => ιx cfg t.1 (ω t.1)
theorem Φ1_length (ω : Tuple I P) : (Φ1 cfg ω).length = P.len := by simp [Φ1]
theorem prm_len (hP : PartOf pl P) (L : LInst) : (prm (pl, cfg, xq, πq) L).1 = P.len := hP.1
theorem wn_phase1 (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π) (L : LInst) (hist : List ℕ)
    (k : Fin P.len) (hk : hist.length = k) (i : ℕ) (hi : i < clen cfg k) :
    wn (wtR (prm (pl, cfg, xq, πq) L)) hist i = s.x k (jobsF I.n (entry cfg k i).1) := by
  have hw : wtR (prm (pl, cfg, xq, πq) L) hist = rowW (pl, cfg, xq, πq) k := by
    unfold wtR
    rw [if_pos (by rw [prm_len hP, hk]; exact k.2), hk]
    have : (prm (pl, cfg, xq, πq) L).2.1.getD k [] = rowW (pl, cfg, xq, πq) k := by
      simp only [prm]
      rw [List.getD_eq_getElem _ _ (by simp [hP.1])]
      simp
    rw [this, fixW_of_pos (totN_pos (pl := pl) hR k)]
  unfold wn
  rw [hw, rowW_getD hR k i hi]
  have h2 := totN_eq (pl := pl) hR k
  unfold totN at h2
  rw [h2]
  have := cden_pos (rowL (pl, cfg, xq, πq) k)
  field_simp
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem tupleOf_map (U : Finset (Fin P.len)) (g : ℕ → ℕ) :
    tupleOf (I := I) (P := P) cfg ((U.sort (· ≤ ·)).map Fin.val) (((U.sort (· ≤ ·)).map Fin.val).map g) =
      fun B => if B ∈ U then jobsF I.n (entry cfg B (g B)).1 else ∅ := by
  funext B
  unfold tupleOf
  cases h : ((U.sort (· ≤ ·)).map Fin.val).idxOf? (B : ℕ) with
  | none =>
    rw [List.idxOf?_eq_none_iff] at h
    have : B ∉ U := fun hB => h (List.mem_map.2 ⟨B, (Finset.mem_sort _).2 hB, rfl⟩)
    simp [this]
  | some p =>
    rw [List.idxOf?_eq_some_iff] at h
    obtain ⟨hp, hpB, _⟩ := h
    have hB : B ∈ U := by
      have := List.getElem_mem hp
      rw [hpB] at this
      obtain ⟨b, hb, hbB⟩ := List.mem_map.1 this
      rw [← Fin.ext hbB]; exact (Finset.mem_sort _).1 hb
    simp only [hB, if_true]
    have ht : (((U.sort (· ≤ ·)).map Fin.val).map g).getD p 0 = g B := by
      rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map, hpB]
    rw [ht]; rfl
theorem update_restrict (ω : Tuple I P) (v : Fin P.len) (R : Finset (Fin P.len)) (hv : v ∉ R) :
    Function.update (restrictT R ω) v (ω v) = restrictT (insert v R) ω := by
  funext B
  by_cases hB : B = v
  · subst hB; simp [restrictT]
  · rw [Function.update_of_ne hB]; simp [restrictT, hB]
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hI hP hR
theorem J_global : ∀ j ∈ s.coordSet (XF (pl, cfg, xq, πq) I) ∅, P.IsGlobal j := fun j hj =>
  (Finset.mem_filter.1 hj).2.1.1
theorem J_nc : P.Noncrossing (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) := by
  intro j hj k hk hc
  have hmax := XF_max hP hR
  have hj' := (Finset.mem_filter.1 hj).2
  have hk' := (Finset.mem_filter.1 hk).2
  rcases hmax.2.2 j k hj'.1 hk'.1 hc with h | h
  · exact hj'.2.1 h
  · exact hk'.2.1 h
theorem ord_props :
    let ord := ordF (pl, cfg, xq, πq) I P s
    (ord.map Prod.fst).Nodup ∧ (ord.map Prod.fst).toFinset = Finset.univ ∧
    (∀ q (hq : q < ord.length), (ord[q]).2 ⊆ ((ord.take q).map Prod.fst).toFinset) ∧
    (∀ t ∈ ord, (t.2 = ∅ ∨ (t.2.Nonempty ∧ t.1 ∉ t.2 ∧ (insert t.1 t.2).card ≤ 3)) ∧
      insert t.1 t.2 ⊆ Finset.univ) :=
  elimF_props P.len Finset.univ _ (by simp) (chords_valid hI (J_global hI hP hR)) (chords_nc (J_nc hI hP hR))
theorem ord_length : (ordF (pl, cfg, xq, πq) I P s).length = P.len := by
  have h := ord_props hI hP hR
  have := congrArg Finset.card h.2.1
  rw [List.toFinset_card_of_nodup h.1] at this
  simpa using this
theorem wn_phase2 (hπ : s.FullConsistent π) (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (q : ℕ)
    (hq : q < (ordF (pl, cfg, xq, πq) I P s).length) :
    gF π (ordF (pl, cfg, xq, πq) I P s)[q].1 (ordF (pl, cfg, xq, πq) I P s)[q].2 ω2 ≤
      wn (wtR (prm (pl, cfg, xq, πq) (ofInst I)))
        (Φ1 cfg ω1 ++ (Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) ω2).take q)
        (ιx cfg (ordF (pl, cfg, xq, πq) I P s)[q].1 (ω2 (ordF (pl, cfg, xq, πq) I P s)[q].1)) := by
  set ord := ordF (pl, cfg, xq, πq) I P s with hord
  set v := ord[q].1 with hv
  set R := ord[q].2 with hRdef
  set hist := Φ1 cfg ω1 ++ (Φ2 cfg ord ω2).take q with hhist
  set Ul := ((insert v R).sort (· ≤ ·)).map Fin.val with hUl
  set p := prm (pl, cfg, xq, πq) (ofInst I) with hp
  have hprops := ord_props hI hP hR
  have hlenO := ord_length hI hP hR
  have hω2' : ∀ B, ω2 B ∈ P.configs K B := fun B => Fintype.mem_piFinset.1 hω2 B
  have hlen : hist.length = P.len + q := by
    simp [hhist, Φ1_length, Φ2, hlenO]; omega
  have hp1 : p.1 = P.len := prm_len hP _
  have hordU : p.2.2.1 = ord.map fun t => ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val) :=
    ordU_eq hI hP hR
  have hU : p.2.2.1.getD (hist.length - p.1) (0, []) = ((v : ℕ), Ul) := by
    rw [hordU, hlen, hp1, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hq),
      List.getElem_map]
  have hlens : p.2.2.2.1.getD (v : ℕ) [] = List.range (clen cfg v) := by
    simp only [hp, prm]
    rw [List.getD_eq_getElem _ _ (by simp [hR.1.1]), List.getElem_map]
    unfold clen; rw [List.getD_eq_getElem]
  have hR_props := hprops.2.2.2 ord[q] (List.getElem_mem hq)
  have hvR : v ∉ R := by
    rcases hR_props.1 with h | h
    · rw [hRdef, h]; simp
    · exact h.2.1
  set gT : ℕ → ℕ → ℕ := fun i B => if B = (v : ℕ) then i else
    if h : B < P.len then ιx cfg B (ω2 ⟨B, h⟩) else 0 with hgT
  have htOf : ∀ i, tOf p hist v Ul i = Ul.map (gT i) := by
    intro i
    unfold tOf
    apply List.map_congr_left
    intro B hB
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
    rw [Finset.mem_sort, Finset.mem_insert] at hb
    simp only [hgT]
    by_cases hbv : (b : ℕ) = v
    · simp [hbv]
    · rw [if_neg hbv, if_neg hbv, dif_pos b.2]
      have hbR : b ∈ R := hb.resolve_left (fun h => hbv (by rw [h]))
      have hmem := hprops.2.2.1 q hq hbR
      rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
      obtain ⟨r, hr, hrb⟩ := hmem
      simp only [List.length_map, List.length_take] at hr
      have hrq : r < q := by omega
      have hro : r < ord.length := by omega
      have hrb' : (ord[r]'hro).1 = b := by simpa [List.getElem_take] using hrb
      have hnd : (p.2.2.1.map Prod.fst).Nodup := by
        rw [hordU, List.map_map]
        have : (ord.map fun t => (t.1 : ℕ)) = (ord.map Prod.fst).map Fin.val := by simp
        simp only [Function.comp_def]
        rw [this]
        exact hprops.1.map Fin.val_injective
      have hidx : (p.2.2.1.map Prod.fst).idxOf (b : ℕ) = r := by
        have hget : (p.2.2.1.map Prod.fst)[r]'(by simp [hordU, hro]) = (b : ℕ) := by
          simp [hordU, hrb']
        rw [← hget]
        exact hnd.idxOf_getElem r _
      rw [hidx, hp1, hhist, List.getD_append_right _ _ _ _ (by rw [Φ1_length]; omega), Φ1_length,
        Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [Φ2]; omega)]
      simp [Φ2, hrb']
  have hvals : ∀ i, i < clen cfg v → qOf (piLook πq Ul (tOf p hist v Ul i)) =
      π (insert v R) (Function.update (restrictT R ω2) v (jobsF I.n (entry cfg v i).1)) := by
    intro i hi
    rw [qOf_piLook, htOf]
    have hrep := hR.2.2 (insert v R) (Ul.map (gT i)) (by simp [hUl])
      (by
        intro p' hp'
        simp only [List.getElem_map]
        have hmem : Ul[p']'(by simpa using hp') ∈ Ul := List.getElem_mem _
        have e1 : (List.map Fin.val ((insert v R).sort (· ≤ ·))).getD p' 0 = Ul[p']'(by simpa using hp') :=
          List.getD_eq_getElem _ _ _
        rw [e1]
        obtain ⟨b, hb, hbB⟩ := List.mem_map.1 hmem
        rw [← hbB]
        simp only [hgT]
        by_cases hbv : (b : ℕ) = v
        · rw [if_pos hbv, hbv]; exact hi
        · rw [if_neg hbv, dif_pos b.2]
          exact (ιx_spec hR b (hω2' b)).1)
    rw [← hrep, tupleOf_map]
    congr 1
    funext B
    by_cases hBv : B = v
    · subst hBv; simp [hgT]
    · rw [Function.update_of_ne hBv]
      have hBv' : (B : ℕ) ≠ v := fun h => hBv (Fin.ext h)
      by_cases hBR : B ∈ R
      · have h1 : B ∈ insert v R := Finset.mem_insert_of_mem hBR
        simp only [h1, if_true, restrictT, hBR, hgT, if_neg hBv', dif_pos B.2]
        exact (ιx_spec hR B (hω2' B)).2
      · have h1 : B ∉ insert v R := by simp [hBv, hBR]
        simp only [h1, if_false, restrictT, hBR]
  have hraw : coordRaw p hist =
      cdw ((List.range (clen cfg v)).map fun i => piLook πq Ul (tOf p hist v Ul i)) := by
    unfold coordRaw; rw [hU, hlens]; rfl
  have hwt : wtR p hist = fixW (coordRaw p hist) := by
    unfold wtR; rw [if_neg (by rw [hlen, hp1]; omega)]
  set lst := (List.range (clen cfg v)).map fun i => piLook πq Ul (tOf p hist v Ul i) with hlst
  have hlstlen : lst.length = clen cfg v := by simp [hlst]
  set D0 := restrictT R ω2 with hD0
  set den : ℝ := if R = ∅ then 1 else π R D0 with hden
  have hπc : Consistent (fun B => P.configs K B) s.x π := hπ
  have hsum : ∑ i ∈ Finset.range (clen cfg v), qOf (lst.getD i (0, 1)) = den := by
    have h1 : ∀ i ∈ Finset.range (clen cfg v), qOf (lst.getD i (0, 1)) =
        π (insert v R) (Function.update D0 v (jobsF I.n (entry cfg v i).1)) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem _ _ (by rw [hlstlen]; exact hi')]
      simp only [hlst, List.getElem_map, List.getElem_range]
      exact hvals i hi'
    rw [Finset.sum_congr rfl h1, ← sum_configs hR v (fun c => π (insert v R) (Function.update D0 v c))]
    by_cases hR0 : R = ∅
    · rw [hden, if_pos hR0, ← s.x_sum v]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hs : Function.update D0 v c = singleT v c := by
        funext B
        by_cases hB : B = v
        · subst hB; simp [singleT]
        · rw [Function.update_of_ne hB]; simp [hD0, restrictT, hR0, singleT, hB]
      rw [hs, hR0, Finset.insert_empty]
      exact hπc.single v c hc
    · rw [hden, if_neg hR0]
      have hne : R.Nonempty := Finset.nonempty_iff_ne_empty.2 hR0
      have hcard : (insert v R).card ≤ 3 := by
        rcases hR_props.1 with h | h
        · exact absurd h hR0
        · exact h.2.2
      have hD0B : D0 ∈ Box (fun B => P.configs K B) R := by
        have hbox : ω2 ∈ Box (fun B => P.configs K B) Finset.univ := by
          rw [Box_univ]; exact hω2
        exact restrictT_mem_Box hbox (Finset.subset_univ R)
      exact sum_pi_update hπc hvR hne hcard hD0B
  have hι := ιx_spec hR v (hω2' v)
  have hgetD : (((cdw lst).getD (ιx cfg v (ω2 v)) 0 : ℕ) : ℝ) =
      cden lst * π (insert v R) (restrictT (insert v R) ω2) := by
    rw [cdw_getD lst _ (by rw [hlstlen]; exact hι.1)]
    congr 1
    simp only [hlst, List.getElem_map, List.getElem_range]
    rw [hvals _ hι.1, hι.2, update_restrict ω2 v R hvR]
  have hcsum : (((cdw lst).sum : ℕ) : ℝ) = cden lst * den := by
    rw [cdw_sum, hlstlen, hsum]
  have hcpos : (0 : ℝ) < cden lst := by exact_mod_cast cden_pos lst
  apply wn_fixW_ge (coordRaw p hist) hist _ hwt
  · intro hpos
    rw [hraw] at hpos ⊢
    rw [hgetD, hcsum]
    have hden0 : den ≠ 0 := by
      intro h0
      have : (((cdw lst).sum : ℕ) : ℝ) = 0 := by rw [hcsum, h0, mul_zero]
      have : (cdw lst).sum = 0 := by exact_mod_cast this
      omega
    rw [mul_div_mul_left _ _ (ne_of_gt hcpos)]
    exact le_refl _
  · intro h0
    rw [hraw] at h0
    have h0' : cden lst * den = 0 := by rw [← hcsum, h0, Nat.cast_zero]
    have hd : den = 0 := by
      rcases mul_eq_zero.1 h0' with h | h
      · exact absurd h (ne_of_gt hcpos)
      · exact h
    unfold gF
    rw [show (if R = ∅ then (1 : ℝ) else π R (restrictT R ω2)) = den from rfl, hd, div_zero]
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem list_prod_map_range {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map g).prod = ∏ q ∈ Finset.range l.length, if h : q < l.length then g l[q] else 1 := by
  rw [← List.ofFn_getElem_eq_map, List.prod_ofFn,
    ← Fin.prod_univ_eq_prod_range (fun q => if h : q < l.length then g l[q] else 1)]
  simp
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
noncomputable def μF (D : Dat) (I : Instance) (P : Partition I.T) (s : ConfigSol I P K)
    (π : Finset (Fin P.len) → Tuple I P → ℝ) : Tuple I P → ℝ :=
  law (fun B => P.configs K B) π nbRule Finset.univ (chords P (s.coordSet (XF D I) ∅))
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π) (hπ : s.FullConsistent π)
include hI hP hR hπ
theorem μF_props : IsLaw P K (μF (pl, cfg, xq, πq) I P s π) ∧ s.HasMarginals (μF (pl, cfg, xq, πq) I P s π) ∧
    Separates P (μF (pl, cfg, xq, πq) I P s π) (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) := by
  have hπc : Consistent (fun B => P.configs K B) s.x π := hπ
  have hJ := J_global hI hP hR
  have hNC := J_nc hI hP hR
  have hgood := law_good hπc nbRule nbRule_ok (chords_valid hI hJ) (chords_nc hNC)
  have hout : outcomes P K = Box (fun B => P.configs K B) Finset.univ := by
    rw [Box_univ]; rfl
  refine ⟨⟨hgood.nonneg, fun ω hω => hgood.supp ω (by rwa [← hout]), by rw [hout]; exact hgood.total⟩,
    ?_, ?_⟩
  · intro B C
    rw [hout]
    by_cases hC : C ∈ P.configs K B
    · have hD := singleT_mem_Box (St := fun B => P.configs K B) hC
      have hm := hgood.marg {B} (Or.inl ⟨B, Finset.mem_univ _, rfl⟩) _ hD
      rw [← hπc.single B C hC, ← hm]
      unfold msum
      exact Finset.sum_congr (Finset.filter_congr
        (fun ω _ => (restrictT_single_iff ω B C).symm)) (fun _ _ => rfl)
    · rw [s.x_supp B C hC]
      refine Finset.sum_eq_zero (fun ω hω => ?_)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
      exact absurd (h2 ▸ (mem_Box.1 h1).2 B (Finset.mem_univ _)) hC
  · intro ω hω
    exact sep_of_chords (τ := ω) (fun e he => hgood.disjoint_of_ne_zero hπc
      (chords_valid hI hJ) hω he) (fun _ _ _ _ _ h => h)
theorem μF_prod (ω : Tuple I P) (hω : ω ∈ outcomes P K) :
    μF (pl, cfg, xq, πq) I P s π ω = ((ordF (pl, cfg, xq, πq) I P s).map fun t => gF π t.1 t.2 ω).prod := by
  have hJ := J_global hI hP hR
  have hNC := J_nc hI hP hR
  unfold μF law ordF
  have hc : (Finset.univ : Finset (Fin P.len)).card = P.len := by simp
  rw [hc]
  exact lawRec_prod _ π P.len _ _ hc (chords_valid hI hJ) (chords_nc hNC) ω (by rw [Box_univ]; exact hω)
theorem gF_nonneg (v : Fin P.len) (R : Finset (Fin P.len)) (ω : Tuple I P) : 0 ≤ gF π v R ω := by
  have hπc : Consistent (fun B => P.configs K B) s.x π := hπ
  unfold gF
  apply div_nonneg (hπc.nonneg _ _)
  split_ifs
  · exact zero_le_one
  · exact hπc.nonneg _ _
theorem probFrom_ge (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (hω2 : ω2 ∈ outcomes P K) :
    s.prodProb ω1 * μF (pl, cfg, xq, πq) I P s π ω2 ≤
      probFrom (wtR (prm (pl, cfg, xq, πq) (ofInst I))) []
        (Φ1 cfg ω1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) ω2) := by
  set ord := ordF (pl, cfg, xq, πq) I P s with hord
  set wt := wtR (prm (pl, cfg, xq, πq) (ofInst I)) with hwt
  have hω1' : ∀ B, ω1 B ∈ P.configs K B := fun B => Fintype.mem_piFinset.1 hω1 B
  rw [probFrom_append, List.nil_append]
  have h1 : probFrom wt [] (Φ1 cfg ω1) = s.prodProb ω1 := by
    rw [probFrom_eq_prod, Φ1_length, ConfigSol.prodProb,
      ← Fin.prod_univ_eq_prod_range (fun q => wn wt ([] ++ (Φ1 cfg ω1).take q) ((Φ1 cfg ω1).getD q 0))]
    refine Finset.prod_congr rfl fun B _ => ?_
    have hget : (Φ1 cfg ω1).getD B 0 = ιx cfg B (ω1 B) := by
      rw [List.getD_eq_getElem _ _ (by simp [Φ1_length])]; simp [Φ1]
    have hsp := ιx_spec hR B (hω1' B)
    rw [hget, wn_phase1 hP hR (ofInst I) _ B (by simp [Φ1_length]) _ hsp.1, hsp.2]
  have h2 : (ord.map fun t => gF π t.1 t.2 ω2).prod ≤ probFrom wt (Φ1 cfg ω1) (Φ2 cfg ord ω2) := by
    rw [probFrom_eq_prod, list_prod_map_range]
    have hl : (Φ2 cfg ord ω2).length = ord.length := by simp [Φ2]
    rw [hl]
    apply Finset.prod_le_prod
    · intro q _
      split_ifs
      · exact gF_nonneg hI hP hR hπ _ _ _
      · exact zero_le_one
    · intro q hq
      have hq' := Finset.mem_range.1 hq
      rw [dif_pos hq']
      have hget : (Φ2 cfg ord ω2).getD q 0 = ιx cfg ord[q].1 (ω2 ord[q].1) := by
        rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hq')]; simp [Φ2]
      rw [hget]
      exact wn_phase2 hI hP hR hπ ω1 ω2 hω2 q hq'
  rw [h1, μF_prod hI hP hR hπ ω2 hω2]
  exact mul_le_mul_of_nonneg_left h2 (Finset.prod_nonneg fun B _ => s.x_nonneg _ _)
theorem wtR_length (hist : List ℕ) :
    (wtR (prm (pl, cfg, xq, πq) (ofInst I)) hist).length ≤ (cfg.map List.length).sum + 1 := by
  have hfix : ∀ w : List ℕ, (fixW w).length ≤ w.length + 1 := by
    intro w; unfold fixW; split_ifs <;> simp
  have hle : ∀ k, (cfg.map List.length).getD k 0 ≤ (cfg.map List.length).sum := by
    intro k
    by_cases hk : k < (cfg.map List.length).length
    · rw [List.getD_eq_getElem _ _ hk]; exact List.le_sum_of_mem (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hcl : ∀ k, clen cfg k ≤ (cfg.map List.length).sum := by
    intro k
    have := hle k
    unfold clen
    by_cases hk : k < cfg.length
    · rw [List.getD_eq_getElem _ _ hk]; rw [List.getD_eq_getElem _ _ (by simpa using hk)] at this
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  unfold wtR
  refine (hfix _).trans (Nat.add_le_add_right ?_ 1)
  split_ifs
  · simp only [prm]
    by_cases hk : hist.length < ((List.range (pl, cfg, xq, πq).1.2.length).map (rowW (pl, cfg, xq, πq))).length
    · rw [List.getD_eq_getElem _ _ hk, List.getElem_map, rowW_length]
      exact hcl _
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le _
  · have hidx : ∀ k, ((prm (pl, cfg, xq, πq) (ofInst I)).2.2.2.1.getD k []).length ≤
        (cfg.map List.length).getD k 0 := by
      intro k
      simp only [prm]
      by_cases hk : k < cfg.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk)]
        simp
      · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by simpa using hk)]
        simp
    unfold coordRaw
    rw [cdw_length, List.length_map]
    exact (hidx _).trans (hle _)
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π) (hπ : s.FullConsistent π)
include hI hP hR
theorem clen_le_sum (k : ℕ) : clen cfg k ≤ (cfg.map List.length).sum := by
  unfold clen
  by_cases hk : k < cfg.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem hk, rfl⟩)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
theorem Φ_mem_seqs (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (hω2 : ω2 ∈ outcomes P K) :
    Φ1 cfg ω1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) ω2 ∈
      seqs ((cfg.map List.length).sum + 1) (2 * P.len) := by
  rw [mem_seqs]
  refine ⟨by simp [Φ1_length, Φ2, ord_length hI hP hR]; omega, fun i hi => ?_⟩
  rcases List.mem_append.1 hi with hi | hi
  · obtain ⟨B, _, rfl⟩ := List.mem_map.1 hi
    have := (ιx_spec hR B (Fintype.mem_piFinset.1 hω1 B)).1
    have := clen_le_sum hI hP hR (cfg := cfg) B
    omega
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hi
    have := (ιx_spec hR t.1 (Fintype.mem_piFinset.1 hω2 t.1)).1
    have := clen_le_sum hI hP hR (cfg := cfg) t.1
    omega
theorem Φ_inj : Set.InjOn (fun w : Tuple I P × Tuple I P =>
      Φ1 cfg w.1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) w.2)
    ↑(outcomes P K ×ˢ outcomes P K) := by
  intro w hw w' hw' h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hw hw'
  have h2 := List.append_inj h (by simp [Φ1_length])
  have hrec : ∀ (B : Fin P.len) (C C' : Finset (Fin I.n)), C ∈ P.configs K B → C' ∈ P.configs K B →
      ιx cfg B C = ιx cfg B C' → C = C' := by
    intro B C C' hC hC' he
    rw [← (ιx_spec hR B hC).2, ← (ιx_spec hR B hC').2, he]
  refine Prod.ext (funext fun B => ?_) (funext fun B => ?_)
  · have := congrArg (fun l => l.getD B 0) h2.1
    simp only [Φ1] at this
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at this
    simp only [List.getElem_map, List.getElem_finRange] at this
    exact hrec B _ _ (Fintype.mem_piFinset.1 hw.1 B) (Fintype.mem_piFinset.1 hw'.1 B) (by simpa using this)
  · have hmem : B ∈ ((ordF (pl, cfg, xq, πq) I P s).map Prod.fst).toFinset := by
      rw [(ord_props hI hP hR).2.1]; exact Finset.mem_univ _
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨t, ht, rfl⟩ := hmem
    have := congrArg (fun l => (fun x => x) l) h2.2
    simp only [Φ2] at this
    have he := List.map_eq_map_iff.1 this t ht
    exact hrec t.1 _ _ (Fintype.mem_piFinset.1 hw.2 t.1) (Fintype.mem_piFinset.1 hw'.2 t.1) he
include hπ in
theorem main_ineq (h : List ℕ → ℝ) (h0 : ∀ l, 0 ≤ h l) (H : Tuple I P × Tuple I P → ℝ)
    (hH : ∀ w ∈ outcomes P K ×ˢ outcomes P K,
      H w ≤ h (Φ1 cfg w.1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) w.2)) :
    ∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * μF (pl, cfg, xq, πq) I P s π w.2 * H w ≤
      idealSeq (wtR (prm (pl, cfg, xq, πq) (ofInst I))) h (2 * P.len) [] := by
  set Φ := fun w : Tuple I P × Tuple I P => Φ1 cfg w.1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) w.2
  set wt := wtR (prm (pl, cfg, xq, πq) (ofInst I))
  set F := fun l : List ℕ => probFrom wt [] l * h l
  set Lm := (cfg.map List.length).sum + 1
  rw [idealSeq_eq_sum wt h Lm (fun hist => wtR_length hI hP hR hπ hist)]
  have hF0 : ∀ l, 0 ≤ F l := fun l => mul_nonneg (probFrom_nonneg _ _ _) (h0 l)
  have hμ := (μF_props hI hP hR hπ).1
  calc ∑ w ∈ outcomes P K ×ˢ outcomes P K, s.prodProb w.1 * μF (pl, cfg, xq, πq) I P s π w.2 * H w
      ≤ ∑ w ∈ outcomes P K ×ˢ outcomes P K, F (Φ w) := by
        apply Finset.sum_le_sum
        intro w hw
        have hw' := Finset.mem_product.1 hw
        have hp0 : 0 ≤ s.prodProb w.1 * μF (pl, cfg, xq, πq) I P s π w.2 :=
          mul_nonneg (Finset.prod_nonneg fun B _ => s.x_nonneg _ _) (hμ.1 _)
        calc s.prodProb w.1 * μF (pl, cfg, xq, πq) I P s π w.2 * H w
            ≤ s.prodProb w.1 * μF (pl, cfg, xq, πq) I P s π w.2 * h (Φ w) :=
              mul_le_mul_of_nonneg_left (hH w hw) hp0
          _ ≤ F (Φ w) := mul_le_mul_of_nonneg_right
              (probFrom_ge hI hP hR hπ w.1 w.2 hw'.1 hw'.2) (h0 _)
    _ = ∑ l ∈ (outcomes P K ×ˢ outcomes P K).image Φ, F l :=
        (Finset.sum_image (Φ_inj hI hP hR)).symm
    _ ≤ ∑ l ∈ (seqs Lm (2 * P.len)).toFinset, F l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro l hl
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hl
          have hw' := Finset.mem_product.1 hw
          exact List.mem_toFinset.2 (Φ_mem_seqs hI hP hR w.1 w.2 hw'.1 hw'.2)
        · intro l _ _; exact hF0 l
    _ = ((seqs Lm (2 * P.len)).map F).sum := List.sum_toFinset F (seqs_nodup _ _)
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
section Exec
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)
theorem store_exec {ω : Tuple I P} (hω : ω ∈ outcomes P K) (B : Fin P.len) (j : Fin I.n) (i : Fin I.m)
    (S : ℝ) (h : s.store B (ω B) j = some (i, S)) :
    (I.r j : ℝ) ≤ S ∧ S + I.p j ≤ I.d j ∧ P.ExecIn B j S := by
  have hw := s.store_ok B (ω B) (Fintype.mem_piFinset.1 hω B)
  exact ⟨(hw.1.1 j i S h).1, (hw.1.1 j i S h).2, hw.2.2 j i S h⟩
theorem execIn_disj {B B' : Fin P.len} (hBB : B < B') {j j' : Fin I.n} {S S' : ℝ}
    (h : P.ExecIn B j S) (h' : P.ExecIn B' j' S') : S + I.p j ≤ S' := by
  have hm : P.hi B ≤ P.lo B' := by
    unfold Partition.hi Partition.lo
    apply P.pt_mono.monotone
    rw [Fin.le_def]; simp; omega
  have : (P.hi B : ℝ) ≤ P.lo B' := by exact_mod_cast hm
  linarith [h.2, h'.1]
theorem store_disj {ω : Tuple I P} (hω : ω ∈ outcomes P K) (B B' : Fin P.len) (j j' : Fin I.n)
    (i : Fin I.m) (S S' : ℝ) (h : s.store B (ω B) j = some (i, S))
    (h' : s.store B' (ω B') j' = some (i, S')) (hne : (B, j) ≠ (B', j')) :
    S + I.p j ≤ S' ∨ S' + I.p j' ≤ S := by
  rcases lt_trichotomy B B' with hBB | hBB | hBB
  · exact Or.inl (execIn_disj hBB (store_exec s hω B j i S h).2.2 (store_exec s hω B' j' i S' h').2.2)
  · subst hBB
    have hjj : j ≠ j' := fun hh => hne (by rw [hh])
    have hw := s.store_ok B (ω B) (Fintype.mem_piFinset.1 hω B)
    exact hw.1.2 j j' i S S' hjj h h'
  · exact Or.inr (execIn_disj hBB (store_exec s hω B' j' i S' h').2.2 (store_exec s hω B j i S h).2.2)
end Exec
theorem feasB_of (I : Instance) (l : LSched) (hnd : (l.map Prod.fst).Nodup)
    (hall : ∀ t ∈ l, ∃ (j : Fin I.n) (i : Fin I.m), t.1 = j ∧ t.2.1 = i ∧ I.r j ≤ t.2.2 ∧
      t.2.2 + I.p j ≤ I.d j)
    (hdisj : ∀ t ∈ l, ∀ u ∈ l, t.1 ≠ u.1 → t.2.1 = u.2.1 →
      t.2.2 + (job (ofInst I) t.1).1 ≤ u.2.2 ∨ u.2.2 + (job (ofInst I) u.1).1 ≤ t.2.2) :
    feasB (ofInst I) l = true := by
  unfold feasB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, ne_eq,
    decide_not, Bool.not_eq_true']
  refine ⟨⟨hnd, fun t ht => ?_⟩, fun t ht u hu => ?_⟩
  · obtain ⟨j, i, h1, h2, h3, h4⟩ := hall t ht
    rw [h1, job_ofInst]
    simp only [ofInst_len, h2]
    refine ⟨⟨⟨j.2, ?_⟩, h3⟩, h4⟩
    simp [ofInst]
  · by_cases h1 : t.1 = u.1
    · left; left; left; exact h1
    by_cases h2 : t.2.1 = u.2.1
    · rcases hdisj t ht u hu h1 h2 with h | h
      · left; right; exact h
      · right; exact h
    · left; left; right; simpa using h2
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem entry_ge (hR : Rep I P K cfg xq πq s π) (k i : ℕ) (hk : P.len ≤ k) : entry cfg k i = ([], []) := by
  unfold entry
  rw [List.getD_eq_default cfg [] (n := k) (by rw [hR.1.1]; exact hk)]
  rfl
theorem schedOf_eq (e : CfgEntry) (j : Fin I.n) :
    schedOf I e.2 j = match execOf e j with
      | some iu => if h : iu.1 < I.m then some (⟨iu.1, h⟩, (iu.2 : ℝ)) else none
      | none => none := by
  unfold schedOf execOf
  cases e.2.find? (fun t => decide (t.1 = (j : ℕ))) <;> rfl
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hI hP hR
noncomputable abbrev histOf (pl : PartL) (cfg : CfgL) (xq : List (List (ℕ × ℕ))) (πq : PiL)
    (s : ConfigSol I P K) (ω1 ω2 : Tuple I P) : List ℕ :=
  Φ1 cfg ω1 ++ Φ2 cfg (ordF (pl, cfg, xq, πq) I P s) ω2
omit hI hP hR in
theorem hist1 (ω1 ω2 : Tuple I P) (k : Fin P.len) :
    (histOf pl cfg xq πq s ω1 ω2).getD k 0 = ιx cfg k (ω1 k) := by
  unfold histOf
  rw [List.getD_append _ _ _ _ (by simp [Φ1_length]), List.getD_eq_getElem _ _ (by simp [Φ1_length])]
  simp [Φ1]
theorem i2_eq (ω1 ω2 : Tuple I P) (B : Fin P.len) :
    i2 (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) B = ιx cfg B (ω2 B) := by
  set ord := ordF (pl, cfg, xq, πq) I P s
  have hprops := ord_props hI hP hR
  have hordU : ordU (pl, cfg, xq, πq) (ofInst I) =
      ord.map fun t => ((t.1 : ℕ), ((insert t.1 t.2).sort (· ≤ ·)).map Fin.val) := ordU_eq hI hP hR
  have hmem : B ∈ (ord.map Prod.fst).toFinset := by rw [hprops.2.1]; exact Finset.mem_univ _
  rw [List.mem_toFinset, List.mem_iff_getElem] at hmem
  obtain ⟨r, hr, hrB⟩ := hmem
  simp only [List.length_map] at hr
  simp only [List.getElem_map] at hrB
  have hnd : ((ordU (pl, cfg, xq, πq) (ofInst I)).map Prod.fst).Nodup := by
    rw [hordU, List.map_map]
    have : (ord.map fun t => (t.1 : ℕ)) = (ord.map Prod.fst).map Fin.val := by simp
    simp only [Function.comp_def]
    rw [this]
    exact hprops.1.map Fin.val_injective
  have hidx : ((ordU (pl, cfg, xq, πq) (ofInst I)).map Prod.fst).idxOf (B : ℕ) = r := by
    have hget : ((ordU (pl, cfg, xq, πq) (ofInst I)).map Prod.fst)[r]'(by simp [hordU, hr]) = (B : ℕ) := by
      simp [hordU, hrB]
    rw [← hget]
    exact hnd.idxOf_getElem r _
  unfold i2 histOf
  rw [hidx, hP.1, List.getD_append_right _ _ _ _ (by rw [Φ1_length]; omega), Φ1_length,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [Φ2]; omega)]
  simp only [Φ2, List.getElem_map]
  exact congrArg (fun b : Fin P.len => ιx cfg (b : ℕ) (ω2 b)) hrB
theorem mem_atN (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (t : ℕ) (j : Fin I.n) :
    j ∈ atN ω2 t ↔ (j : ℕ) ∈ (entry cfg t (i2 (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) t)).1 := by
  unfold atN
  split_ifs with ht
  · have h := i2_eq hI hP hR ω1 ω2 ⟨t, ht⟩
    simp only at h
    rw [h, ← mem_jobsF, (ιx_spec hR ⟨t, ht⟩ (Fintype.mem_piFinset.1 hω2 _)).2]
  · rw [entry_ge hR _ _ (by omega)]; simp
theorem storeAt_eq (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (t : ℕ) (j : Fin I.n) :
    s.storeAt ω2 t j =
      schedOf I (entry cfg t (i2 (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) t)).2 j := by
  unfold ConfigSol.storeAt
  split_ifs with ht
  · have h := i2_eq hI hP hR ω1 ω2 ⟨t, ht⟩
    simp only at h
    have hsp := ιx_spec hR ⟨t, ht⟩ (Fintype.mem_piFinset.1 hω2 _)
    rw [h]
    conv_lhs => rw [← hsp.2]
    rw [store_entry hR ⟨t, ht⟩ _ hsp.1]
  · rw [entry_ge hR _ _ (by omega)]
    unfold schedOf; rfl
theorem keep_eq (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (j : Fin I.n) :
    s.keepSched (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j) (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2 j =
      if j ∈ atN ω2 (keepBlk (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) j) then
        s.storeAt ω2 (keepBlk (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) j) j else none := by
  unfold ConfigSol.keepSched keepBlk Partition.IsLocal
  rw [blN_eq hP, brN_eq hP]
  have hJ := mem_Jl hP hR j
  have hA := mem_atN hI hP hR ω1 ω2 hω2 (P.BL j) j
  by_cases h1 : P.BL j = P.BR j
  · simp only [h1, if_true]
  · simp only [h1, if_false]
    by_cases h2 : j ∈ s.coordSet (XF (pl, cfg, xq, πq) I) ∅
    · have h2' : (j : ℕ) ∈ Jl (pl, cfg, xq, πq) (ofInst I) := hJ.2 h2
      simp only [h2, h2', if_true]
      by_cases h3 : j ∈ atN ω2 (P.BL j)
      · simp [h3, ← hA]
      · simp [h3, ← hA]
    · have h2' : (j : ℕ) ∉ Jl (pl, cfg, xq, πq) (ofInst I) := fun h => h2 (hJ.1 h)
      simp only [h2, h2', if_false]
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
def keepBody (D : Dat) (L : LInst) (hist : List ℕ) (j : ℕ) : LSched :=
  if j ∈ (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))).1 then
    match execOf (entry D.2.1 (keepBlk D L hist j) (i2 D L hist (keepBlk D L hist j))) j with
    | some iu => if iu.1 < L.1 then [(j, iu.1, iu.2)] else []
    | none => []
  else []
theorem keepS_eq (D : Dat) (L : LInst) (hist : List ℕ) :
    keepS D L hist = (List.range L.2.length).flatMap (keepBody D L hist) := rfl
theorem list_sum_range_nat' (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, list_sum_range_nat' f n,
      Finset.sum_range_succ]; simp
theorem nodup_of_len_le_one {α : Type*} : ∀ (l : List α), l.length ≤ 1 → l.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | _ :: _ :: _, h => by simp at h
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hI hP hR
theorem keepBody_spec (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (j : Fin I.n) :
    let ks := s.keepSched (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j)
      (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2
    let b := keepBody (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) j
    (b.length = if (ks j).isSome then 1 else 0) ∧
    ∀ e ∈ b, e.1 = j ∧ ∃ i : Fin I.m, e.2.1 = i ∧ ks j = some (i, (e.2.2 : ℝ)) := by
  intro ks b
  have hk : ks j = _ := keep_eq hI hP hR ω1 ω2 hω2 j
  set t := keepBlk (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) j with ht
  have hA := mem_atN hI hP hR ω1 ω2 hω2 t j
  have hS := storeAt_eq hI hP hR ω1 ω2 hω2 t j
  set c := entry cfg t (i2 (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) t) with hc
  have hb : b = if (j : ℕ) ∈ c.1 then
      (match execOf c j with
        | some iu => if iu.1 < I.m then [((j : ℕ), iu.1, iu.2)] else []
        | none => []) else [] := by
    simp only [b, keepBody, ← ht, ← hc]; rfl
  by_cases hj : (j : ℕ) ∈ c.1
  · have hj' : j ∈ atN ω2 t := hA.2 hj
    rw [hk, if_pos hj', hS, schedOf_eq, hb, if_pos hj]
    cases execOf c j with
    | none => simp
    | some iu =>
      by_cases him : iu.1 < I.m
      · simp [him]
      · simp [him]
  · have hj' : j ∉ atN ω2 t := fun h => hj (hA.1 h)
    rw [hk, if_neg hj', hb, if_neg hj]
    simp
theorem keep_store (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) (j : Fin I.n) (i : Fin I.m) (S : ℝ)
    (h : s.keepSched (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j)
      (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2 j = some (i, S)) :
    ∃ B : Fin P.len, s.store B (ω2 B) j = some (i, S) := by
  rw [keep_eq hI hP hR ω1 ω2 hω2 j] at h
  split_ifs at h with h1
  unfold ConfigSol.storeAt at h
  split_ifs at h with h2
  exact ⟨_, h⟩
theorem keepS_ok (ω1 ω2 : Tuple I P) (hω2 : ω2 ∈ outcomes P K) :
    feasB (ofInst I) (keepS (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2)) = true ∧
    s.Akeep (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j) (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2 =
      (keepS (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2)).length := by
  set ks := s.keepSched (fun j => sideB (pl, cfg, xq, πq) (ofInst I) j)
      (s.coordSet (XF (pl, cfg, xq, πq) I) ∅) ω2 with hks
  set hist := histOf pl cfg xq πq s ω1 ω2
  have hspec := keepBody_spec hI hP hR ω1 ω2 hω2
  rw [keepS_eq, ofInst_len]
  have hmem : ∀ e ∈ (List.range I.n).flatMap (keepBody (pl, cfg, xq, πq) (ofInst I) hist),
      ∃ j : Fin I.n, e.1 = j ∧ ∃ i : Fin I.m, e.2.1 = i ∧ ks j = some (i, (e.2.2 : ℝ)) := by
    intro e he
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
    have hj' := List.mem_range.1 hj
    obtain ⟨h1, h2⟩ := (hspec ⟨j, hj'⟩).2 e he
    exact ⟨⟨j, hj'⟩, h1, h2⟩
  have hreal : ∀ (j : Fin I.n) (i : Fin I.m) (S : ℕ), ks j = some (i, (S : ℝ)) →
      I.r j ≤ S ∧ S + I.p j ≤ I.d j := by
    intro j i S h
    obtain ⟨B, hB⟩ := keep_store hI hP hR ω1 ω2 hω2 j i S h
    have := store_exec s hω2 B j i S hB
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩
  refine ⟨feasB_of I _ ?_ ?_ ?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j hj => ?_, ?_⟩
    · have hl : (keepBody (pl, cfg, xq, πq) (ofInst I) hist j).length ≤ 1 := by
        have := (hspec ⟨j, List.mem_range.1 hj⟩).1
        simp only at this
        rw [this]; split_ifs <;> omega
      apply nodup_of_len_le_one
      rw [List.length_map]; exact hl
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro a b ha hb hab
      simp only [Function.onFun, List.disjoint_left, List.mem_map]
      rintro x ⟨e, he, rfl⟩ ⟨e', he', hee⟩
      have h1 := ((hspec ⟨a, List.mem_range.1 ha⟩).2 e he).1
      have h2 := ((hspec ⟨b, List.mem_range.1 hb⟩).2 e' he').1
      exact hab (by simp only at h1 h2; rw [← h1, ← h2, hee])
  · intro e he
    obtain ⟨j, h1, i, h2, h3⟩ := hmem e he
    exact ⟨j, i, h1, h2, hreal j i _ h3⟩
  · intro e he e' he' hne hmi
    obtain ⟨j, h1, i, h2, h3⟩ := hmem e he
    obtain ⟨j', h1', i', h2', h3'⟩ := hmem e' he'
    have hii : i = i' := Fin.ext (by rw [← h2, ← h2', hmi])
    subst hii
    obtain ⟨B, hB⟩ := keep_store hI hP hR ω1 ω2 hω2 j i _ h3
    obtain ⟨B', hB'⟩ := keep_store hI hP hR ω1 ω2 hω2 j' i _ h3'
    have hjj : j ≠ j' := fun h => hne (by rw [h1, h1', h])
    have hd := store_disj s hω2 B B' j j' i _ _ hB hB' (fun h => hjj (Prod.ext_iff.1 h).2)
    rw [h1, h1', job_ofInst, job_ofInst]
    simp only
    rcases hd with hd | hd
    · left; exact_mod_cast hd
    · right; exact_mod_cast hd
  · unfold ConfigSol.Akeep scheduled
    rw [List.length_flatMap, list_sum_range_nat', Finset.sum_range, Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hspec j).1]
end Setting
end R3
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace R3
open Alg M1 Smp L22
theorem mmF_spec (E : List (ℕ × ℕ)) :
    BM.IsMatchingL E (mmF E) ∧ ∀ M, BM.IsMatchingL E M → M.length ≤ (mmF E).length :=
  (Classical.choose_spec BM.exists_maxMatch).2 E
section Setting
variable {I : Instance} {P : Partition I.T} {K : ℕ} {pl : PartL} {cfg : CfgL}
  {xq : List (List (ℕ × ℕ))} {πq : PiL} {s : ConfigSol I P K} {π : Finset (Fin P.len) → Tuple I P → ℝ}
variable (hI : I.Valid) (hP : PartOf pl P) (hR : Rep I P K cfg xq πq s π)
include hI hP hR
theorem mem_slots (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (σ : ℕ × ℕ) :
    σ ∈ slots (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2) ↔
      ∃ (k : Fin P.len) (j : Fin I.n), σ = ((k : ℕ), (j : ℕ)) ∧ j ∈ ω1 k := by
  unfold slots
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hσ⟩
    rw [List.mem_range, hP.1] at hk
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hσ
    rw [hist1 ω1 ω2 ⟨k, hk⟩] at hj'
    have hsp := ιx_spec hR ⟨k, hk⟩ (Fintype.mem_piFinset.1 hω1 _)
    have hok := ((hR.1.2 ⟨k, hk⟩).2.2 _ (List.getElem_mem hsp.1)).2.1
    rw [← entry_eq _ _ hsp.1] at hok
    have hjn := hok j' hj'
    refine ⟨⟨k, hk⟩, ⟨j', hjn⟩, rfl, ?_⟩
    rw [← hsp.2, mem_jobsF]; exact hj'
  · rintro ⟨k, j, rfl, hj⟩
    refine ⟨k, by rw [List.mem_range, hP.1]; exact k.2, List.mem_map.2 ⟨j, ?_, rfl⟩⟩
    rw [hist1 ω1 ω2 k]
    have hsp := ιx_spec hR k (Fintype.mem_piFinset.1 hω1 _)
    rw [← mem_jobsF, hsp.2]; exact hj
theorem slots_nodup (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) :
    (slots (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2)).Nodup := by
  unfold slots
  rw [List.nodup_flatMap]
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [List.mem_range, hP.1] at hk
    rw [hist1 ω1 ω2 ⟨k, hk⟩]
    have hsp := ιx_spec hR ⟨k, hk⟩ (Fintype.mem_piFinset.1 hω1 _)
    have hok := ((hR.1.2 ⟨k, hk⟩).2.2 _ (List.getElem_mem hsp.1)).1
    rw [← entry_eq _ _ hsp.1] at hok
    exact hok.map (fun a b h => by simpa using h)
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b _ _ hab
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro x ⟨_, _, rfl⟩ ⟨_, _, h⟩
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm
theorem slotEx_eq (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (k : Fin P.len) (j : Fin I.n)
    (hj : j ∈ ω1 k) :
    s.slotExec ω1 (k, j) = match slotEx (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2) ((k : ℕ), (j : ℕ)) with
      | some iu => if h : iu.1 < I.m then some (⟨iu.1, h⟩, (iu.2 : ℝ)) else none
      | none => none := by
  unfold ConfigSol.slotExec slotEx
  simp only [hj, if_true]
  have hsp := ιx_spec hR k (Fintype.mem_piFinset.1 hω1 _)
  rw [hist1 ω1 ω2 k]
  conv_lhs => rw [← hsp.2]
  rw [store_entry hR k _ hsp.1, schedOf_eq]
  try rfl
theorem compat_iff (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) (j : Fin I.n) (k : Fin P.len)
    (j' : Fin I.n) (hj' : j' ∈ ω1 k) :
    s.Compat ω1 j (k, j') ↔
      compatB (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2) j ((k : ℕ), (j' : ℕ)) = true := by
  unfold ConfigSol.Compat compatB
  rw [slotEx_eq hI hP hR ω1 ω2 hω1 k j' hj']
  cases slotEx (pl, cfg, xq, πq) (histOf pl cfg xq πq s ω1 ω2) ((k : ℕ), (j' : ℕ)) with
  | none => simp
  | some iu =>
    simp only
    rw [job_ofInst, job_ofInst]
    simp only [ofInst]
    by_cases him : iu.1 < I.m
    · simp only [him, dif_pos, Option.some.injEq, Prod.mk.injEq, decide_true, Bool.true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨i, u, ⟨rfl, rfl⟩, h⟩
        exact_mod_cast h
      · intro h
        exact ⟨_, _, ⟨rfl, rfl⟩, by exact_mod_cast h⟩
    · simp [him, ofInst]
theorem Ax_le (ω1 ω2 : Tuple I P) (hω1 : ω1 ∈ outcomes P K) :
    s.Ax ω1 ≤ (matchS (pl, cfg, xq, πq) (ofInst I) (histOf pl cfg xq πq s ω1 ω2)).length := by
  set hist := histOf pl cfg xq πq s ω1 ω2
  set sl := slots (pl, cfg, xq, πq) hist
  unfold matchS ConfigSol.Ax
  rw [List.length_map]
  apply Finset.sup_le
  intro M hM
  have hMm := (Finset.mem_filter.1 hM).2
  set f : Fin I.n × Slot I P → ℕ × ℕ := fun e => ((e.1 : ℕ), sl.idxOf ((e.2.1 : ℕ), (e.2.2 : ℕ)))
  have hin : ∀ e ∈ M, ((e.2.1 : ℕ), (e.2.2 : ℕ)) ∈ sl := by
    intro e he
    obtain ⟨i, u, hex, _⟩ := hMm.1 e he
    have : e.2.2 ∈ ω1 e.2.1 := by
      by_contra hc; unfold ConfigSol.slotExec at hex; simp [hc] at hex
    exact (mem_slots hI hP hR ω1 ω2 hω1 _).2 ⟨e.2.1, e.2.2, rfl, this⟩
  have hmatch : BM.IsMatchingL (edges (pl, cfg, xq, πq) (ofInst I) hist) (M.toList.map f) := by
    refine ⟨fun e he => ?_, ?_, ?_⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      have he0' := Finset.mem_toList.1 he0
      have hsl := hin e0 he0'
      have hidx : sl.idxOf ((e0.2.1 : ℕ), (e0.2.2 : ℕ)) < sl.length := List.idxOf_lt_length_iff.2 hsl
      have hj' : e0.2.2 ∈ ω1 e0.2.1 := by
        obtain ⟨k, j, hkj, hj⟩ := (mem_slots hI hP hR ω1 ω2 hω1 _).1 hsl
        simp only [Prod.mk.injEq] at hkj
        rw [Fin.ext hkj.1, Fin.ext hkj.2]; exact hj
      unfold edges
      rw [List.mem_flatMap]
      refine ⟨e0.1, by rw [List.mem_range, ofInst_len]; exact e0.1.2, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
      rw [List.mem_filter, List.mem_range]
      refine ⟨hidx, ?_⟩
      rw [List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]
      exact (compat_iff hI hP hR ω1 ω2 hω1 e0.1 e0.2.1 e0.2.2 hj').1 (hMm.1 e0 he0')
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ (Finset.nodup_toList M)
      intro x hx y hy hxy
      exact hMm.2.1 x (Finset.mem_toList.1 hx) y (Finset.mem_toList.1 hy) (Fin.ext hxy)
    · rw [List.map_map]
      refine List.Nodup.map_on ?_ (Finset.nodup_toList M)
      intro x hx y hy hxy
      have hx' := hin x (Finset.mem_toList.1 hx)
      have hy' := hin y (Finset.mem_toList.1 hy)
      have hxy' : sl.idxOf ((x.2.1 : ℕ), (x.2.2 : ℕ)) = sl.idxOf ((y.2.1 : ℕ), (y.2.2 : ℕ)) := hxy
      have h2 : ((x.2.1 : ℕ), (x.2.2 : ℕ)) = ((y.2.1 : ℕ), (y.2.2 : ℕ)) := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hx'),
          ← List.getElem_idxOf (List.idxOf_lt_length_iff.2 hy')]
        simp only [hxy']
      simp only [Prod.mk.injEq] at h2
      apply hMm.2.2 x (Finset.mem_toList.1 hx) y (Finset.mem_toList.1 hy)
      exact Prod.ext (Fin.ext h2.1) (Fin.ext h2.2)
  have := (mmF_spec _).2 _ hmatch
  rw [List.length_map, Finset.length_toList] at this
  exact this
end Setting
end R3
end CoordBoundaries.Throughput
end


