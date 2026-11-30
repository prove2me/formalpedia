-- Prove2me | Definitions.hex_9c.hex_72.Def_CB_104
-- name    : CB_104
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:06:51.849286+00:00
-- url     : https://prove2.me/theorems/9c7254e9-a4e4-4b44-aecf-66979f4d679a
-- title:
--   Coordinating Boundaries library, part 104
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.L22.Core`, `Solutions.L22.Main` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_3a.hex_3a.Def_CoordBoundaries_Throughput_Relaxation

section
open Classical
namespace CoordBoundaries.Throughput
namespace L22
section Chords
variable {α : Type*} [LinearOrder α]
def ValidE (V : Finset α) (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, e.1 < e.2 ∧ e.1 ∈ V ∧ e.2 ∈ V
def NC (E : Finset (α × α)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)
def Cov (V : Finset α) (E : Finset (α × α)) (W : Finset α) : Prop :=
  (∃ B ∈ V, W = {B}) ∨ (∃ e ∈ E, W = {e.1, e.2})
def EarSpec (V : Finset α) (E : Finset (α × α)) (v : α) (R : Finset α) (E' : Finset (α × α)) :
    Prop :=
  v ∈ V ∧ R ⊆ V.erase v ∧ R.Nonempty ∧ (insert v R).card ≤ 3 ∧
    Cov (V.erase v) E' R ∧ ValidE (V.erase v) E' ∧ NC E' ∧
    (∀ e ∈ E, e.1 ≠ v → e.2 ≠ v → e ∈ E') ∧
    (∀ e ∈ E, (e.1 = v ∨ e.2 = v) → e.1 ∈ insert v R ∧ e.2 ∈ insert v R)
theorem ear_exists (V : Finset α) (E : Finset (α × α)) (hV : 2 ≤ V.card)
    (hE : ValidE V E) (hNC : NC E) :
    ∃ t : α × Finset α × Finset (α × α), EarSpec V E t.1 t.2.1 t.2.2 := by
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
    obtain ⟨s, hsmem, k2'⟩ := (V.filter (fun y => v < y)).exists_min_image id
      ⟨b, Finset.mem_filter.2 ⟨hbV, hvb⟩⟩
    obtain ⟨hsV, hvs⟩ := Finset.mem_filter.1 hsmem
    have k2 : ∀ y ∈ V, v < y → s ≤ y := fun y hy hvy => k2' y (Finset.mem_filter.2 ⟨hy, hvy⟩)
    have k3 : ∀ y ∈ V, a < y → y < s → y = v := by
      intro y hy hay hys
      rcases (k1 y hy hay).lt_or_eq with h | h
      · exact absurd (k2 y hy h) (not_le.2 hys)
      · exact h.symm
    refine ⟨(v, {a, s}, E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v) ∪ {(a, s)}),
      hvV, ?_, Finset.insert_nonempty _ _, Finset.card_le_three, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with h | h <;> subst h
      · exact Finset.mem_erase.2 ⟨ne_of_lt hav, haV⟩
      · exact Finset.mem_erase.2 ⟨ne_of_gt hvs, hsV⟩
    · exact Or.inr ⟨(a, s), Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl⟩
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.1 he
        obtain ⟨h3, h4, h5⟩ := hE e heE
        exact ⟨h3, Finset.mem_erase.2 ⟨h1, h4⟩, Finset.mem_erase.2 ⟨h2, h5⟩⟩
      · rw [Finset.mem_singleton] at he; subst he
        exact ⟨hav.trans hvs, Finset.mem_erase.2 ⟨ne_of_lt hav, haV⟩,
          Finset.mem_erase.2 ⟨ne_of_gt hvs, hsV⟩⟩
    · intro e he f hf h
      rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 hf with hf | hf
      · exact hNC e (Finset.mem_filter.1 he).1 f (Finset.mem_filter.1 hf).1 h
      · rw [Finset.mem_singleton] at hf; subst hf
        obtain ⟨heE, _, h2⟩ := Finset.mem_filter.1 he
        exact h2 (k3 e.2 (hE e heE).2.2 h.2.1 h.2.2)
      · rw [Finset.mem_singleton] at he; subst he
        obtain ⟨hfE, h1, _⟩ := Finset.mem_filter.1 hf
        exact h1 (k3 f.1 (hE f hfE).2.1 h.1 h.2.1)
      · rw [Finset.mem_singleton] at he hf; subst he; subst hf
        exact lt_irrefl _ h.1
    · intro e he h1 h2
      exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, h1, h2⟩)
    · intro e he hv
      dsimp only at hv ⊢
      obtain ⟨hlt, h1V, h2V⟩ := hE e he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with h | h
      · refine ⟨Or.inl h, ?_⟩
        have hve2 : v < e.2 := by rw [← h]; exact hlt
        rcases (k2 e.2 h2V hve2).lt_or_eq with hs2 | hs2
        · exfalso
          have he2b : e.2 ≤ b := by
            by_contra hc
            push Not at hc
            exact hNC (a, b) he0E e he ⟨by rw [h]; exact hav, by rw [h]; exact hvb, hc⟩
          have heS : e ∈ E.filter (fun e => ∃ x ∈ V, e.1 < x ∧ x < e.2) :=
            Finset.mem_filter.2 ⟨he, s, hsV, by rw [h]; exact hvs, hs2⟩
          have hle := hmin e heS
          dsimp only at hle
          refine absurd hle (not_le.2 (Finset.card_lt_card ?_))
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨v, Finset.mem_filter.2 ⟨hvV, hav, hvb⟩, ?_⟩
            intro hv'
            have := (Finset.mem_filter.1 hv').2.1
            rw [h] at this
            exact lt_irrefl _ this
          · intro y hy
            obtain ⟨hyV, hy1, hy2⟩ := Finset.mem_filter.1 hy
            rw [h] at hy1
            exact Finset.mem_filter.2 ⟨hyV, hav.trans hy1, lt_of_lt_of_le hy2 he2b⟩
        · exact Or.inr (Or.inr hs2.symm)
      · refine ⟨?_, Or.inl h⟩
        right; left
        rcases lt_trichotomy e.1 a with h1 | h1 | h1
        · exfalso
          exact hNC e he (a, b) he0E ⟨h1, by rw [h]; exact hav, by rw [h]; exact hvb⟩
        · exact h1
        · exfalso
          have := k1 e.1 h1V h1
          rw [h] at hlt
          exact absurd hlt (not_lt.2 this)
  · push Not at hex
    have hVne : V.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hvV, hvmax⟩ : ∃ v ∈ V, ∀ y ∈ V, y ≤ v :=
      ⟨V.max' hVne, V.max'_mem hVne, fun y hy => V.le_max' y hy⟩
    have hV'ne : (V.erase v).Nonempty :=
      Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvV]; omega)
    obtain ⟨p, hpV', hpmax⟩ : ∃ p ∈ V.erase v, ∀ y ∈ V.erase v, y ≤ p :=
      ⟨_, Finset.max'_mem _ hV'ne, fun y hy => Finset.le_max' _ y hy⟩
    have hpv : p ≠ v := (Finset.mem_erase.1 hpV').1
    have hpV : p ∈ V := (Finset.mem_erase.1 hpV').2
    have hplt : p < v := lt_of_le_of_ne (hvmax p hpV) hpv
    refine ⟨(v, {p}, E.filter (fun e => e.1 ≠ v ∧ e.2 ≠ v)), hvV,
      Finset.singleton_subset_iff.2 hpV', Finset.singleton_nonempty _, ?_,
      Or.inl ⟨p, hpV', rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · intro e he
      obtain ⟨heE, h1, h2⟩ := Finset.mem_filter.1 he
      obtain ⟨h3, h4, h5⟩ := hE e heE
      exact ⟨h3, Finset.mem_erase.2 ⟨h1, h4⟩, Finset.mem_erase.2 ⟨h2, h5⟩⟩
    · exact fun e he f hf => hNC e (Finset.mem_filter.1 he).1 f (Finset.mem_filter.1 hf).1
    · intro e he h1 h2
      exact Finset.mem_filter.2 ⟨he, h1, h2⟩
    · intro e he hv
      dsimp only at hv ⊢
      obtain ⟨hlt, h1V, h2V⟩ := hE e he
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hv with h | h
      · exfalso
        rw [h] at hlt
        exact absurd (hvmax _ h2V) (not_le.2 hlt)
      · refine ⟨Or.inr ?_, Or.inl h⟩
        have h1v : e.1 < v := by rw [← h]; exact hlt
        have h1V' : e.1 ∈ V.erase v := Finset.mem_erase.2 ⟨ne_of_lt h1v, h1V⟩
        rcases (hpmax _ h1V').lt_or_eq with h1 | h1
        · exfalso
          have := hex e he p hpV h1
          rw [h] at this
          exact absurd hplt (not_lt.2 this)
        · exact h1
end Chords
section Laws
variable {I : Instance} {P : Partition I.T}
noncomputable def Box (St : Fin P.len → Finset (Finset (Fin I.n))) (V : Finset (Fin P.len)) :
    Finset (Tuple I P) :=
  Finset.univ.filter fun C => (∀ B, B ∉ V → C B = ∅) ∧ (∀ B ∈ V, C B ∈ St B)
noncomputable def msum (St : Fin P.len → Finset (Finset (Fin I.n))) (ν : Tuple I P → ℝ)
    (V W : Finset (Fin P.len)) (D : Tuple I P) : ℝ :=
  ∑ C ∈ (Box St V).filter (fun C => restrictT W C = D), ν C
structure GoodLaw (St : Fin P.len → Finset (Finset (Fin I.n)))
    (π : Finset (Fin P.len) → Tuple I P → ℝ) (V : Finset (Fin P.len))
    (E : Finset (Fin P.len × Fin P.len)) (ν : Tuple I P → ℝ) : Prop where
  nonneg : ∀ C, 0 ≤ ν C
  supp : ∀ C, C ∉ Box St V → ν C = 0
  total : ∑ C ∈ Box St V, ν C = 1
  marg : ∀ W, Cov V E W → ∀ D ∈ Box St W, msum St ν V W D = π W D
noncomputable def extend (St : Fin P.len → Finset (Finset (Fin I.n)))
    (π : Finset (Fin P.len) → Tuple I P → ℝ) (ν' : Tuple I P → ℝ) (V : Finset (Fin P.len))
    (v : Fin P.len) (R : Finset (Fin P.len)) : Tuple I P → ℝ := fun C =>
  if C ∈ Box St V then
    ν' (restrictT (V.erase v) C) * π (insert v R) (restrictT (insert v R) C) /
      π R (restrictT R C)
  else 0
abbrev Rule (P : Partition I.T) :=
  Finset (Fin P.len) → Finset (Fin P.len × Fin P.len) →
    Option (Fin P.len × Finset (Fin P.len) × Finset (Fin P.len × Fin P.len))
noncomputable def lawRec (St : Fin P.len → Finset (Finset (Fin I.n)))
    (π : Finset (Fin P.len) → Tuple I P → ℝ) (ch : Rule P) :
    ℕ → Finset (Fin P.len) → Finset (Fin P.len × Fin P.len) → Tuple I P → ℝ
  | 0, _, _ => fun C => if C = (fun _ => ∅) then 1 else 0
  | k + 1, V, E =>
    if V.card = 1 then π V
    else match ch V E with
      | some t => extend St π (lawRec St π ch k (V.erase t.1) t.2.2) V t.1 t.2.1
      | none => fun _ => 0
noncomputable def law (St : Fin P.len → Finset (Finset (Fin I.n)))
    (π : Finset (Fin P.len) → Tuple I P → ℝ) (ch : Rule P) (V : Finset (Fin P.len))
    (E : Finset (Fin P.len × Fin P.len)) : Tuple I P → ℝ :=
  lawRec St π ch V.card V E
def RuleOK (ch : Rule P) : Prop :=
  ∀ V E, 2 ≤ V.card → ValidE V E → NC E → ∃ t, ch V E = some t ∧ EarSpec V E t.1 t.2.1 t.2.2
noncomputable def earRule : Rule P := fun V E =>
  if h : 2 ≤ V.card ∧ ValidE V E ∧ NC E then some (Classical.choose (ear_exists V E h.1 h.2.1 h.2.2))
  else none
theorem earRule_ok : RuleOK (earRule (P := P)) := by
  intro V E h2 hE hNC
  have h : 2 ≤ V.card ∧ ValidE V E ∧ NC E := ⟨h2, hE, hNC⟩
  refine ⟨_, by simp only [earRule, dif_pos h], Classical.choose_spec (ear_exists V E h.1 h.2.1 h.2.2)⟩
variable {St : Fin P.len → Finset (Finset (Fin I.n))}
theorem mem_Box {V : Finset (Fin P.len)} {C : Tuple I P} :
    C ∈ Box St V ↔ (∀ B, B ∉ V → C B = ∅) ∧ (∀ B ∈ V, C B ∈ St B) := by
  simp [Box]
theorem Box_univ : Box St Finset.univ = Fintype.piFinset St := by
  ext C; simp [mem_Box, Fintype.mem_piFinset]
theorem Box_empty : Box St (∅ : Finset (Fin P.len)) = {fun _ => ∅} := by
  ext C
  simp only [mem_Box, Finset.notMem_empty, not_false_eq_true, forall_const, false_imp_iff,
    implies_true, and_true, Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h B => by rw [h]⟩
theorem Omega_subset_Box (V : Finset (Fin P.len)) : Omega St V ⊆ Box St V := by
  intro C hC
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC
  exact mem_Box.2 ⟨hC.1, hC.2.1⟩
theorem restrictT_mem_Box {V W : Finset (Fin P.len)} {C : Tuple I P} (hC : C ∈ Box St V)
    (hW : W ⊆ V) : restrictT W C ∈ Box St W := by
  rw [mem_Box] at hC ⊢
  refine ⟨fun B hB => by simp [restrictT, hB], fun B hB => ?_⟩
  simp only [restrictT, hB, if_true]
  exact hC.2 B (hW hB)
theorem restrictT_restrictT {V W : Finset (Fin P.len)} (hW : W ⊆ V) (C : Tuple I P) :
    restrictT W (restrictT V C) = restrictT W C := by
  funext B
  simp only [restrictT]
  by_cases h1 : B ∈ W
  · simp [h1, hW h1]
  · simp [h1]
theorem restrictT_self {V : Finset (Fin P.len)} {C : Tuple I P} (hC : C ∈ Box St V) :
    restrictT V C = C := by
  funext B
  simp only [restrictT]
  by_cases h : B ∈ V
  · simp [h]
  · simp [h, (mem_Box.1 hC).1 B h]
theorem restrictT_mem_Omega {T R : Finset (Fin P.len)} {C : Tuple I P} (hC : C ∈ Omega St T)
    (hR : R ⊆ T) : restrictT R C ∈ Omega St R := by
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
  refine ⟨fun B hB => by simp [restrictT, hB], fun B hB => ?_, fun B hB B' hB' hne => ?_⟩
  · simp only [restrictT, hB, if_true]; exact hC.2.1 B (hR hB)
  · simp only [restrictT, hB, hB', if_true]; exact hC.2.2 B (hR hB) B' (hR hB') hne
theorem update_mem_Box {V : Finset (Fin P.len)} {v : Fin P.len} {D : Tuple I P}
    (hD : D ∈ Box St V) {c : Finset (Fin I.n)} (hc : c ∈ St v) :
    Function.update D v c ∈ Box St (insert v V) := by
  rw [mem_Box] at hD ⊢
  refine ⟨fun B hB => ?_, fun B hB => ?_⟩
  · have h1 : B ≠ v := fun h => hB (h ▸ Finset.mem_insert_self _ _)
    have h2 : B ∉ V := fun h => hB (Finset.mem_insert_of_mem h)
    rw [Function.update_of_ne h1]; exact hD.1 B h2
  · by_cases h : B = v
    · subst h; simpa using hc
    · rw [Function.update_of_ne h]
      exact hD.2 B ((Finset.mem_insert.1 hB).resolve_left h)
theorem restrictT_update_of_notMem {W : Finset (Fin P.len)} {v : Fin P.len} (hv : v ∉ W)
    (D : Tuple I P) (c : Finset (Fin I.n)) :
    restrictT W (Function.update D v c) = restrictT W D := by
  funext B
  simp only [restrictT]
  by_cases h : B ∈ W
  · have : B ≠ v := fun e => hv (e ▸ h)
    simp [h, Function.update_of_ne this]
  · simp [h]
theorem restrictT_insert_update {R : Finset (Fin P.len)} {v : Fin P.len} (hv : v ∉ R)
    (D : Tuple I P) (c : Finset (Fin I.n)) :
    restrictT (insert v R) (Function.update D v c) = Function.update (restrictT R D) v c := by
  funext B
  by_cases h : B = v
  · subst h; simp [restrictT]
  · simp only [restrictT, Finset.mem_insert, h, false_or, Function.update_of_ne h]
theorem sum_Box_insert {V : Finset (Fin P.len)} {v : Fin P.len} (hv : v ∉ V)
    (f : Tuple I P → ℝ) :
    ∑ C ∈ Box St (insert v V), f C =
      ∑ D ∈ Box St V, ∑ c ∈ St v, f (Function.update D v c) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => Function.update x.1 v x.2) (fun C => (restrictT V C, C v))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨D, c⟩ h
    rw [Finset.mem_product] at h
    exact update_mem_Box h.1 h.2
  · intro C hC
    refine Finset.mem_product.2 ⟨restrictT_mem_Box hC (Finset.subset_insert _ _), ?_⟩
    exact (mem_Box.1 hC).2 v (Finset.mem_insert_self _ _)
  · rintro ⟨D, c⟩ h
    rw [Finset.mem_product] at h
    simp only [Prod.mk.injEq, Function.update_self, and_true]
    rw [restrictT_update_of_notMem hv, restrictT_self h.1]
  · intro C hC
    funext B
    by_cases h : B = v
    · subst h; simp
    · rw [Function.update_of_ne h]
      simp only [restrictT]
      by_cases hB : B ∈ V
      · simp [hB]
      · simp only [hB, if_false]
        exact ((mem_Box.1 hC).1 B (by simp [h, hB])).symm
  · intro _ _; rfl
section Cons
variable {μ : Fin P.len → Finset (Fin I.n) → ℝ} {π : Finset (Fin P.len) → Tuple I P → ℝ}
  (hπ : Consistent St μ π)
include hπ
theorem sum_box_marg {R T : Finset (Fin P.len)} (hR : R.Nonempty) (hRT : R ⊆ T)
    (hT : T.card ≤ 3) {D : Tuple I P} (hD : D ∈ Box St R) :
    ∑ C ∈ (Box St T).filter (fun C => restrictT R C = D), π T C = π R D := by
  rcases hRT.eq_or_ssubset with h | h
  · subst h
    have : (Box St R).filter (fun C => restrictT R C = D) = {D} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hC, h⟩; rw [← h, restrictT_self hC]
      · rintro rfl; exact ⟨hD, restrictT_self hD⟩
    rw [this, Finset.sum_singleton]
  · have hsub : (Omega St T).filter (fun C => restrictT R C = D) ⊆
        (Box St T).filter (fun C => restrictT R C = D) :=
      Finset.filter_subset_filter _ (Omega_subset_Box T)
    rw [← Finset.sum_subset hsub (fun C hC hC' => ?_)]
    · by_cases hDO : D ∈ Omega St R
      · exact hπ.marg T R hR h hT D hDO
      · rw [hπ.supp R D hDO]
        refine Finset.sum_eq_zero (fun C hC => ?_)
        obtain ⟨hC1, hC2⟩ := Finset.mem_filter.1 hC
        exact absurd (hC2 ▸ restrictT_mem_Omega hC1 hRT) hDO
    · apply hπ.supp
      intro hO
      exact hC' (Finset.mem_filter.2 ⟨hO, (Finset.mem_filter.1 hC).2⟩)
theorem pi_le_restrict {R T : Finset (Fin P.len)} (hR : R.Nonempty) (hRT : R ⊆ T)
    (hT : T.card ≤ 3) {C : Tuple I P} (hC : C ∈ Box St T) :
    π T C ≤ π R (restrictT R C) := by
  rw [← sum_box_marg hπ hR hRT hT (restrictT_mem_Box hC hRT)]
  exact Finset.single_le_sum (fun C _ => hπ.nonneg T C) (Finset.mem_filter.2 ⟨hC, rfl⟩)
theorem sum_pi_update {R : Finset (Fin P.len)} {v : Fin P.len} (hvR : v ∉ R) (hR : R.Nonempty)
    (hT : (insert v R).card ≤ 3) {D0 : Tuple I P} (hD0 : D0 ∈ Box St R) :
    ∑ c ∈ St v, π (insert v R) (Function.update D0 v c) = π R D0 := by
  have h := sum_box_marg hπ hR (Finset.subset_insert v R) hT hD0
  rw [Finset.sum_filter, sum_Box_insert hvR] at h
  rw [← h]
  have : ∀ D ∈ Box St R, (∑ c ∈ St v, if restrictT R (Function.update D v c) = D0 then
      π (insert v R) (Function.update D v c) else 0) =
      if D = D0 then ∑ c ∈ St v, π (insert v R) (Function.update D v c) else 0 := by
    intro D hD
    simp only [restrictT_update_of_notMem hvR, restrictT_self hD]
    by_cases hDD : D = D0 <;> simp [hDD]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Box St R) D0, if_pos hD0]
end Cons
theorem msum_trans {ν : Tuple I P → ℝ} {V T W : Finset (Fin P.len)} (hWT : W ⊆ T) (hTV : T ⊆ V)
    (D : Tuple I P) :
    msum St ν V W D = ∑ D2 ∈ (Box St T).filter (fun D2 => restrictT W D2 = D), msum St ν V T D2 := by
  unfold msum
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Box St V).filter (fun C => restrictT W C = D))
    (t := (Box St T).filter (fun D2 => restrictT W D2 = D)) (g := restrictT T)]
  · refine Finset.sum_congr rfl (fun D2 hD2 => Finset.sum_congr ?_ (fun _ _ => rfl))
    ext C
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← restrictT_restrictT hWT C, h3]
      exact (Finset.mem_filter.1 hD2).2
  · intro C hC
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
    exact Finset.mem_filter.2 ⟨restrictT_mem_Box h1 hTV, by rw [restrictT_restrictT hWT, h2]⟩
end Laws
section Step
variable {I : Instance} {P : Partition I.T} {St : Fin P.len → Finset (Finset (Fin I.n))}
  {μ : Fin P.len → Finset (Fin I.n) → ℝ} {π : Finset (Fin P.len) → Tuple I P → ℝ}
theorem extend_update {ν' : Tuple I P → ℝ} {V' R : Finset (Fin P.len)} {v : Fin P.len}
    (hv : v ∉ V') (hRV : R ⊆ V') {D : Tuple I P} (hD : D ∈ Box St V')
    {c : Finset (Fin I.n)} (hc : c ∈ St v) :
    extend St π ν' (insert v V') v R (Function.update D v c) =
      ν' D * π (insert v R) (Function.update (restrictT R D) v c) / π R (restrictT R D) := by
  have hvR : v ∉ R := fun h => hv (hRV h)
  unfold extend
  rw [if_pos (update_mem_Box hD hc), Finset.erase_insert hv, restrictT_update_of_notMem hv,
    restrictT_self hD, restrictT_insert_update hvR, restrictT_update_of_notMem hvR]
variable (hπ : Consistent St μ π)
include hπ
theorem step_good {V' : Finset (Fin P.len)} {v : Fin P.len} (hv : v ∉ V')
    {R : Finset (Fin P.len)} (hRV : R ⊆ V') (hRne : R.Nonempty) (hT : (insert v R).card ≤ 3)
    {E' : Finset (Fin P.len × Fin P.len)} {ν' : Tuple I P → ℝ} (hν' : GoodLaw St π V' E' ν')
    (hcov : Cov V' E' R) :
    (∀ C, 0 ≤ extend St π ν' (insert v V') v R C) ∧
    (∀ C, C ∉ Box St (insert v V') → extend St π ν' (insert v V') v R C = 0) ∧
    (∑ C ∈ Box St (insert v V'), extend St π ν' (insert v V') v R C = 1) ∧
    (∀ W, W ⊆ V' → (∀ D ∈ Box St W, msum St ν' V' W D = π W D) →
      ∀ D ∈ Box St W, msum St (extend St π ν' (insert v V') v R) (insert v V') W D = π W D) ∧
    (∀ W, W.Nonempty → W ⊆ insert v R →
      ∀ D ∈ Box St W, msum St (extend St π ν' (insert v V') v R) (insert v V') W D = π W D) := by
  set ν := extend St π ν' (insert v V') v R with hν
  have hvR : v ∉ R := fun h => hv (hRV h)
  have hTsub : insert v R ⊆ insert v V' := Finset.insert_subset_insert v hRV
  have hmR : ∀ D ∈ Box St R, msum St ν' V' R D = π R D := hν'.marg R hcov
  have hfib : ∀ D' ∈ Box St V', ∑ c ∈ St v, ν (Function.update D' v c) = ν' D' := by
    intro D' hD'
    rw [Finset.sum_congr rfl (fun c hc => extend_update hv hRV hD' hc), ← Finset.sum_div,
      ← Finset.mul_sum, sum_pi_update hπ hvR hRne hT (restrictT_mem_Box hD' hRV)]
    by_cases h0 : π R (restrictT R D') = 0
    · have hle : ν' D' ≤ msum St ν' V' R (restrictT R D') :=
        Finset.single_le_sum (fun C _ => hν'.nonneg C) (Finset.mem_filter.2 ⟨hD', rfl⟩)
      rw [hmR _ (restrictT_mem_Box hD' hRV), h0] at hle
      have : ν' D' = 0 := le_antisymm hle (hν'.nonneg D')
      simp [this]
    · rw [mul_div_assoc, div_self h0, mul_one]
  refine ⟨fun C => ?_, fun C hC => ?_, ?_, ?_, ?_⟩
  · simp only [hν, extend]
    split_ifs
    · exact div_nonneg (mul_nonneg (hν'.nonneg _) (hπ.nonneg _ _)) (hπ.nonneg _ _)
    · exact le_refl 0
  · simp only [hν, extend, if_neg hC]
  · rw [sum_Box_insert hv, Finset.sum_congr rfl hfib]
    exact hν'.total
  · intro W hW hm D hD
    have hvW : v ∉ W := fun h => hv (hW h)
    rw [← hm D hD]
    unfold msum
    rw [Finset.sum_filter, Finset.sum_filter, sum_Box_insert hv]
    refine Finset.sum_congr rfl (fun D' hD' => ?_)
    simp only [restrictT_update_of_notMem hvW]
    by_cases h : restrictT W D' = D
    · simp only [h, if_true]; exact hfib D' hD'
    · simp [h]
  · have hTm : ∀ D ∈ Box St (insert v R), msum St ν (insert v V') (insert v R) D =
        π (insert v R) D := by
      intro D hD
      have hDv : D v ∈ St v := (mem_Box.1 hD).2 v (Finset.mem_insert_self _ _)
      have hrec : Function.update (restrictT R D) v (D v) = D := by
        funext B
        by_cases h : B = v
        · subst h; simp
        · rw [Function.update_of_ne h]
          simp only [restrictT]
          by_cases hB : B ∈ R
          · simp [hB]
          · simp only [hB, if_false]
            exact ((mem_Box.1 hD).1 B (by simp [h, hB])).symm
      have key : ∀ D' ∈ Box St V', (∑ c ∈ St v,
          if restrictT (insert v R) (Function.update D' v c) = D then ν (Function.update D' v c)
          else 0) = if restrictT R D' = restrictT R D then
            ν' D' * (π (insert v R) D / π R (restrictT R D)) else 0 := by
        intro D' hD'
        simp only [restrictT_insert_update hvR]
        by_cases hX : restrictT R D' = restrictT R D
        · rw [if_pos hX, Finset.sum_eq_single_of_mem (D v) hDv ?_]
          · rw [if_pos (by rw [hX, hrec]), hν, extend_update hv hRV hD' hDv, hX, hrec]; ring
          · intro c _ hne
            rw [if_neg]
            intro h
            apply hne
            have := congrFun h v
            simpa using this
        · rw [if_neg hX]
          apply Finset.sum_eq_zero
          intro c _
          rw [if_neg]
          intro h
          apply hX
          have := congrArg (restrictT R) h
          rw [restrictT_update_of_notMem hvR, restrictT_restrictT (subset_refl R)] at this
          exact this
      unfold msum
      rw [Finset.sum_filter, sum_Box_insert hv, Finset.sum_congr rfl key, ← Finset.sum_filter,
        ← Finset.sum_mul]
      rw [show (∑ D' ∈ (Box St V').filter (fun D' => restrictT R D' = restrictT R D), ν' D') =
        msum St ν' V' R (restrictT R D) from rfl,
        hmR _ (restrictT_mem_Box hD (Finset.subset_insert v R))]
      by_cases h0 : π R (restrictT R D) = 0
      · have hle := pi_le_restrict hπ hRne (Finset.subset_insert v R) hT hD
        rw [h0] at hle
        have : π (insert v R) D = 0 := le_antisymm hle (hπ.nonneg _ _)
        simp [h0, this]
      · rw [mul_div_cancel₀ _ h0]
    intro W hWne hWT D hD
    rw [msum_trans hWT hTsub D]
    rw [Finset.sum_congr rfl (fun D2 hD2 => hTm D2 (Finset.mem_filter.1 hD2).1)]
    exact sum_box_marg hπ hWne hWT hT hD
end Step
section Core
variable {I : Instance} {P : Partition I.T} {St : Fin P.len → Finset (Finset (Fin I.n))}
  {μ : Fin P.len → Finset (Fin I.n) → ℝ} {π : Finset (Fin P.len) → Tuple I P → ℝ}
  (hπ : Consistent St μ π)
include hπ
theorem lawRec_good (ch : Rule P) (hch : RuleOK ch) :
    ∀ k V E, V.card = k → ValidE V E → NC E → GoodLaw St π V E (lawRec St π ch k V E) := by
  intro k
  induction k with
  | zero =>
    intro V E hk hE _
    have hV : V = ∅ := Finset.card_eq_zero.1 hk
    subst hV
    refine ⟨fun C => ?_, fun C hC => ?_, ?_, ?_⟩
    · simp only [lawRec]; split_ifs <;> norm_num
    · simp only [lawRec]
      rw [if_neg]
      intro h; apply hC; rw [h, Box_empty]; exact Finset.mem_singleton_self _
    · simp [lawRec, Box_empty]
    · rintro W (⟨B, hB, _⟩ | ⟨e, he, _⟩)
      · exact absurd hB (Finset.notMem_empty B)
      · exact absurd (hE e he).2.1 (Finset.notMem_empty _)
  | succ k ih =>
    intro V E hk hE hNC
    by_cases h1 : V.card = 1
    · obtain ⟨B, rfl⟩ := Finset.card_eq_one.1 h1
      have hlaw : lawRec St π ch (k + 1) {B} E = π {B} := by simp [lawRec]
      rw [hlaw]
      refine ⟨hπ.nonneg {B}, fun C hC => hπ.supp _ C (fun h => hC (Omega_subset_Box _ h)), ?_, ?_⟩
      · rw [← Finset.sum_subset (Omega_subset_Box {B}) (fun C _ hC => hπ.supp _ C hC)]
        exact hπ.norm {B} (Finset.singleton_nonempty B) (by simp)
      · rintro W (⟨B', hB', rfl⟩ | ⟨e, he, rfl⟩) D hD
        · rw [Finset.mem_singleton] at hB'; subst hB'
          exact sum_box_marg hπ (Finset.singleton_nonempty _) (subset_refl _) (by simp) hD
        · obtain ⟨hlt, h1, h2⟩ := hE e he
          rw [Finset.mem_singleton] at h1 h2
          exact absurd (h1.trans h2.symm) (ne_of_lt hlt)
    · have h2 : 2 ≤ V.card := by omega
      obtain ⟨⟨v, R, E'⟩, hcht, hvV, hRsub, hRne, hT, hcov, hE', hNC', hkeep, hat⟩ :=
        hch V E h2 hE hNC
      dsimp only at hvV hRsub hRne hT hcov hE' hNC' hkeep hat
      have hν' := ih (V.erase v) E' (by rw [Finset.card_erase_of_mem hvV]; omega) hE' hNC'
      have hlaw : lawRec St π ch (k + 1) V E =
          extend St π (lawRec St π ch k (V.erase v) E') V v R := by
        simp [lawRec, h1, hcht]
      rw [hlaw]
      have hVi : insert v (V.erase v) = V := Finset.insert_erase hvV
      obtain ⟨s1, s2, s3, s4, s5⟩ := step_good hπ (Finset.notMem_erase v V) hRsub hRne hT hν' hcov
      rw [hVi] at s1 s2 s3 s4 s5
      refine ⟨s1, s2, s3, ?_⟩
      rintro W (⟨B, hB, rfl⟩ | ⟨e, he, rfl⟩) D hD
      · by_cases hBv : B = v
        · subst hBv
          exact s5 {B} (Finset.singleton_nonempty _)
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) D hD
        · have hB' : B ∈ V.erase v := Finset.mem_erase.2 ⟨hBv, hB⟩
          exact s4 {B} (Finset.singleton_subset_iff.2 hB')
            (hν'.marg {B} (Or.inl ⟨B, hB', rfl⟩)) D hD
      · by_cases hev : e.1 = v ∨ e.2 = v
        · obtain ⟨ha1, ha2⟩ := hat e he hev
          exact s5 _ (Finset.insert_nonempty _ _)
            (Finset.insert_subset_iff.2 ⟨ha1, Finset.singleton_subset_iff.2 ha2⟩) D hD
        · push Not at hev
          have heE' := hkeep e he hev.1 hev.2
          obtain ⟨_, ha1, ha2⟩ := hE' e heE'
          exact s4 _ (Finset.insert_subset_iff.2 ⟨ha1, Finset.singleton_subset_iff.2 ha2⟩)
            (hν'.marg _ (Or.inr ⟨e, heE', rfl⟩)) D hD
theorem law_good (ch : Rule P) (hch : RuleOK ch) {V : Finset (Fin P.len)}
    {E : Finset (Fin P.len × Fin P.len)} (hE : ValidE V E) (hNC : NC E) :
    GoodLaw St π V E (law St π ch V E) :=
  lawRec_good hπ ch hch _ V E rfl hE hNC
theorem GoodLaw.disjoint_of_ne_zero {V : Finset (Fin P.len)} {E : Finset (Fin P.len × Fin P.len)}
    {ν : Tuple I P → ℝ} (h : GoodLaw St π V E ν) (hE : ValidE V E) {C : Tuple I P}
    (hC : ν C ≠ 0) {e : Fin P.len × Fin P.len} (he : e ∈ E) : Disjoint (C e.1) (C e.2) := by
  have hCB : C ∈ Box St V := by
    by_contra hc; exact hC (h.supp C hc)
  obtain ⟨hlt, h1, h2⟩ := hE e he
  have hWV : ({e.1, e.2} : Finset (Fin P.len)) ⊆ V :=
    Finset.insert_subset_iff.2 ⟨h1, Finset.singleton_subset_iff.2 h2⟩
  have hDB := restrictT_mem_Box hCB hWV
  have hm := h.marg _ (Or.inr ⟨e, he, rfl⟩) _ hDB
  have hle : ν C ≤ msum St ν V {e.1, e.2} (restrictT {e.1, e.2} C) :=
    Finset.single_le_sum (fun C _ => h.nonneg C) (Finset.mem_filter.2 ⟨hCB, rfl⟩)
  rw [hm] at hle
  have hpos : 0 < π {e.1, e.2} (restrictT {e.1, e.2} C) :=
    lt_of_lt_of_le (lt_of_le_of_ne (h.nonneg C) (Ne.symm hC)) hle
  have hO : restrictT {e.1, e.2} C ∈ Omega St {e.1, e.2} := by
    by_contra hc; rw [hπ.supp _ _ hc] at hpos; exact lt_irrefl _ hpos
  simp only [Omega, Finset.mem_filter, Finset.mem_univ, true_and] at hO
  have := hO.2.2 e.1 (by simp) e.2 (by simp) (ne_of_lt hlt)
  simpa [restrictT] using this
end Core
end L22
end CoordBoundaries.Throughput
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace L22
section Wrap
variable {I : Instance} {P : Partition I.T}
theorem restrictT_single_iff (ω : Tuple I P) (B : Fin P.len) (a : Finset (Fin I.n)) :
    restrictT {B} ω = singleT B a ↔ ω B = a := by
  constructor
  · intro h
    have := congrFun h B
    simpa [restrictT, singleT] using this
  · intro h
    funext B'
    by_cases hB : B' = B
    · subst hB; simp [restrictT, singleT, h]
    · simp [restrictT, singleT, hB]
theorem singleT_mem_Box {St : Fin P.len → Finset (Finset (Fin I.n))} {B : Fin P.len}
    {a : Finset (Fin I.n)} (ha : a ∈ St B) : singleT B a ∈ Box St {B} := by
  rw [mem_Box]
  refine ⟨fun B' hB' => ?_, fun B' hB' => ?_⟩
  · have : B' ≠ B := fun h => hB' (h ▸ Finset.mem_singleton_self _)
    simp [singleT, this]
  · rw [Finset.mem_singleton] at hB'; subst hB'; simpa [singleT] using ha
theorem BL_le_BR (hI : I.Valid) (j : Fin I.n) : P.BL j ≤ P.BR j := by
  unfold Partition.BL Partition.BR
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  have := (hI j).2
  omega
noncomputable def chords (P : Partition I.T) (J : Finset (Fin I.n)) :
    Finset (Fin P.len × Fin P.len) :=
  Finset.univ.filter fun e => ∃ j ∈ J, (e.1 : ℕ) = P.BL j ∧ (e.2 : ℕ) = P.BR j
theorem chords_valid (hI : I.Valid) {J : Finset (Fin I.n)} (hJ : ∀ j ∈ J, P.IsGlobal j) :
    ValidE Finset.univ (chords P J) := by
  intro e he
  obtain ⟨j, hj, h1, h2⟩ := (Finset.mem_filter.1 he).2
  refine ⟨?_, Finset.mem_univ _, Finset.mem_univ _⟩
  rw [Fin.lt_def, h1, h2]
  exact lt_of_le_of_ne (BL_le_BR hI j) (hJ j hj)
theorem chords_nc {J : Finset (Fin I.n)} (hNC : P.Noncrossing J) : NC (chords P J) := by
  intro e he f hf h
  obtain ⟨j, hj, h1, h2⟩ := (Finset.mem_filter.1 he).2
  obtain ⟨k, hk, h3, h4⟩ := (Finset.mem_filter.1 hf).2
  simp only [Fin.lt_def, h1, h2, h3, h4] at h
  exact hNC j hj k hk (Or.inl h)
theorem mem_chords {J : Finset (Fin I.n)} {j : Fin I.n} (hj : j ∈ J) (h1 : P.BL j < P.len)
    (h2 : P.BR j < P.len) : ((⟨P.BL j, h1⟩, ⟨P.BR j, h2⟩) : Fin P.len × Fin P.len) ∈ chords P J :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj, rfl, rfl⟩
theorem sep_of_chords {J : Finset (Fin I.n)} {ω τ : Tuple I P}
    (hdisj : ∀ e ∈ chords P J, Disjoint (τ e.1) (τ e.2))
    (hsub : ∀ j ∈ J, ∀ (t : ℕ) (h : t < P.len), (t = P.BL j ∨ t = P.BR j) →
      j ∈ ω ⟨t, h⟩ → j ∈ τ ⟨t, h⟩) :
    ∀ j ∈ J, ¬ (j ∈ atN ω (P.BL j) ∧ j ∈ atN ω (P.BR j)) := by
  rintro j hj ⟨hL, hR⟩
  unfold atN at hL hR
  by_cases h1 : P.BL j < P.len
  · by_cases h2 : P.BR j < P.len
    · rw [dif_pos h1] at hL; rw [dif_pos h2] at hR
      exact Finset.disjoint_left.1 (hdisj _ (mem_chords hj h1 h2))
        (hsub j hj _ h1 (Or.inl rfl) hL) (hsub j hj _ h2 (Or.inr rfl) hR)
    · rw [dif_neg h2] at hR; exact Finset.notMem_empty _ hR
  · rw [dif_neg h1] at hL; exact Finset.notMem_empty _ hL
def psi (H : Fin P.len → Finset (Fin I.n)) (ω : Tuple I P) : Tuple I P := fun B => ω B ∩ H B
noncomputable def recon {K : ℕ} (s : ConfigSol I P K) (H : Fin P.len → Finset (Fin I.n))
    (ν : Tuple I P → ℝ) : Tuple I P → ℝ := fun ω =>
  if ω ∈ outcomes P K then ν (psi H ω) * ∏ B, s.x B (ω B) / s.stateMass H B (ω B ∩ H B) else 0
theorem recon_group {K : ℕ} (s : ConfigSol I P K) (H : Fin P.len → Finset (Fin I.n))
    (ν : Tuple I P → ℝ) (S : Finset (Tuple I P))
    (t : Tuple I P → Fin P.len → Finset (Finset (Fin I.n)))
    (hS : ∀ A ω, (ω ∈ S ∧ psi H ω = A) ↔ ∀ B, ω B ∈ t A B)
    (hSo : S ⊆ outcomes P K) (ht : ∀ A B C, C ∈ t A B → C ∩ H B = A B) :
    ∑ ω ∈ S, recon s H ν ω =
      ∑ A ∈ Box (fun B => (H B).powerset) Finset.univ, ν A *
        ∏ B, ∑ C ∈ t A B, s.x B C / s.stateMass H B (A B) := by
  have hψB : ∀ ω, psi H ω ∈ Box (fun B => (H B).powerset) Finset.univ := fun ω =>
    mem_Box.2 ⟨fun B hB => absurd (Finset.mem_univ B) hB,
      fun B _ => Finset.mem_powerset.2 Finset.inter_subset_right⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := psi H)
    (t := Box (fun B => (H B).powerset) Finset.univ) (fun ω _ => hψB ω)]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  have hset : S.filter (fun ω => psi H ω = A) = Fintype.piFinset (t A) := by
    ext ω
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact hS A ω
  rw [hset, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ω hω => ?_)
  have hω' := (hS A ω).2 (Fintype.mem_piFinset.1 hω)
  have hout : ω ∈ outcomes P K := hSo hω'.1
  simp only [recon, if_pos hout, hω'.2]
  congr 1
  refine Finset.prod_congr rfl (fun B _ => ?_)
  rw [ht A B (ω B) (Fintype.mem_piFinset.1 hω B)]
end Wrap
end L22
open L22 in
theorem lemma_2_2_proof {I : Instance} (hI : I.Valid) {P : Partition I.T} {K : ℕ}
    (s : ConfigSol I P K) :
    (∀ π, s.FullConsistent π → ∀ J : Finset (Fin I.n), (∀ j ∈ J, P.IsGlobal j) →
        P.Noncrossing J →
        ∃ μ, IsLaw P K μ ∧ s.HasMarginals μ ∧ Separates P μ J) ∧
    (∀ H π, s.ProjConsistent H π → ∀ J : Finset (Fin I.n), (∀ j ∈ J, P.IsGlobal j) →
        P.Noncrossing J →
        (∀ j ∈ J, j ∈ trackedAt H (P.BL j) ∧ j ∈ trackedAt H (P.BR j)) →
        ∃ μ, IsLaw P K μ ∧ s.HasMarginals μ ∧ Separates P μ J) := by
  constructor
  · intro π hπ J hJ hNC
    have hπc : Consistent (fun B => P.configs K B) s.x π := hπ
    have hgood := law_good hπc earRule earRule_ok (chords_valid hI hJ) (chords_nc hNC)
    have hout : outcomes P K = Box (fun B => P.configs K B) Finset.univ := by
      rw [Box_univ]; rfl
    refine ⟨law (fun B => P.configs K B) π earRule Finset.univ (chords P J),
      ⟨hgood.nonneg, fun ω hω => hgood.supp ω (by rwa [← hout]), by rw [hout]; exact hgood.total⟩,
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
  · intro H π hproj J hJ hNC htr
    obtain ⟨_, hπc⟩ := hproj
    have hgood := law_good hπc earRule earRule_ok (chords_valid hI hJ) (chords_nc hNC)
    set ν := law (fun B => (H B).powerset) π earRule Finset.univ (chords P J) with hν
    have hp0 : ∀ B a, 0 ≤ s.stateMass H B a := fun B a =>
      Finset.sum_nonneg (fun C _ => s.x_nonneg B C)
    have hνB : ∀ B (a : Finset (Fin I.n)), a ⊆ H B →
        ∑ A ∈ (Box (fun B => (H B).powerset) Finset.univ).filter (fun A => A B = a), ν A =
          s.stateMass H B a := by
      intro B a ha
      have hD := singleT_mem_Box (St := fun B => (H B).powerset) (Finset.mem_powerset.2 ha)
      rw [← hπc.single B a (Finset.mem_powerset.2 ha),
        ← hgood.marg {B} (Or.inl ⟨B, Finset.mem_univ _, rfl⟩) _ hD]
      unfold msum
      exact Finset.sum_congr (Finset.filter_congr
        (fun ω _ => (restrictT_single_iff ω B a).symm)) (fun _ _ => rfl)
    have F1 : ∀ A, ν A ≠ 0 → ∀ B, s.stateMass H B (A B) ≠ 0 := by
      intro A hA B
      have hAB : A ∈ Box (fun B => (H B).powerset) Finset.univ := by
        by_contra hc; exact hA (hgood.supp A hc)
      have hsub : A B ⊆ H B := Finset.mem_powerset.1 ((mem_Box.1 hAB).2 B (Finset.mem_univ _))
      have hle : ν A ≤ s.stateMass H B (A B) := by
        rw [← hνB B (A B) hsub]
        exact Finset.single_le_sum (fun A _ => hgood.nonneg A) (Finset.mem_filter.2 ⟨hAB, rfl⟩)
      exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (hgood.nonneg A) (Ne.symm hA)) hle)
    have hinner : ∀ (A : Tuple I P) (B : Fin P.len),
        ∑ C ∈ (P.configs K B).filter (fun C => C ∩ H B = A B),
        s.x B C / s.stateMass H B (A B) = s.stateMass H B (A B) / s.stateMass H B (A B) := by
      intro A B
      rw [← Finset.sum_div]
      rfl
    refine ⟨recon s H ν, ⟨fun ω => ?_, fun ω hω => ?_, ?_⟩, ?_, ?_⟩
    · simp only [recon]
      split_ifs
      · exact mul_nonneg (hgood.nonneg _) (Finset.prod_nonneg fun B _ =>
          div_nonneg (s.x_nonneg _ _) (hp0 _ _))
      · exact le_refl 0
    · simp only [recon, if_neg hω]
    · rw [recon_group s H ν (outcomes P K)
        (fun A B => (P.configs K B).filter (fun C => C ∩ H B = A B)) ?_ (subset_refl _) ?_]
      · rw [← hgood.total]
        refine Finset.sum_congr rfl (fun A _ => ?_)
        by_cases hA : ν A = 0
        · simp [hA]
        · rw [Finset.prod_congr rfl (fun B _ => hinner A B)]
          rw [Finset.prod_congr rfl (fun B _ => div_self (F1 A hA B))]
          simp
      · intro A ω
        simp only [outcomes, Fintype.mem_piFinset, Finset.mem_filter, psi, funext_iff]
        constructor
        · rintro ⟨h1, h2⟩ B; exact ⟨h1 B, h2 B⟩
        · intro h; exact ⟨fun B => (h B).1, fun B => (h B).2⟩
      · intro A B C hC; exact (Finset.mem_filter.1 hC).2
    · intro B0 C0
      by_cases hC0 : C0 ∈ P.configs K B0
      · set a0 := C0 ∩ H B0 with ha0
        rw [recon_group s H ν ((outcomes P K).filter (fun ω => ω B0 = C0))
          (fun A B => (P.configs K B).filter (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B))
          ?_ (Finset.filter_subset _ _) ?_]
        · have hterm : ∀ A ∈ Box (fun B => (H B).powerset) Finset.univ,
              ν A * ∏ B, ∑ C ∈ (P.configs K B).filter
                (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B),
                s.x B C / s.stateMass H B (A B) =
              if A B0 = a0 then ν A * (s.x B0 C0 / s.stateMass H B0 a0) else 0 := by
            intro A _
            by_cases hA : ν A = 0
            · simp [hA]
            · rw [Fintype.prod_eq_single B0 (fun B hB => ?_)]
              · by_cases hA0 : A B0 = a0
                · have : (P.configs K B0).filter
                      (fun C => (B0 = B0 → C = C0) ∧ C ∩ H B0 = A B0) = {C0} := by
                    ext C
                    simp only [Finset.mem_filter, Finset.mem_singleton]
                    constructor
                    · rintro ⟨_, h, _⟩; exact h trivial
                    · rintro rfl; exact ⟨hC0, fun _ => rfl, hA0.symm⟩
                  rw [this, Finset.sum_singleton, if_pos hA0, hA0]
                · have : (P.configs K B0).filter
                      (fun C => (B0 = B0 → C = C0) ∧ C ∩ H B0 = A B0) = ∅ := by
                    ext C
                    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                    rintro ⟨_, h, h'⟩
                    have hC := h trivial
                    subst hC
                    exact hA0 h'.symm
                  rw [this, Finset.sum_empty, if_neg hA0, mul_zero]
              · have : (P.configs K B).filter (fun C => (B = B0 → C = C0) ∧ C ∩ H B = A B) =
                    (P.configs K B).filter (fun C => C ∩ H B = A B) :=
                  Finset.filter_congr (fun C _ => by simp [hB])
                rw [this, hinner A B, div_self (F1 A hA B)]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul,
            hνB B0 a0 Finset.inter_subset_right]
          by_cases h0 : s.stateMass H B0 a0 = 0
          · have hle : s.x B0 C0 ≤ s.stateMass H B0 a0 :=
              Finset.single_le_sum (fun C _ => s.x_nonneg B0 C) (Finset.mem_filter.2 ⟨hC0, rfl⟩)
            rw [h0] at hle ⊢
            rw [le_antisymm hle (s.x_nonneg B0 C0)]; simp
          · rw [mul_div_cancel₀ _ h0]
        · intro A ω
          simp only [outcomes, Fintype.mem_piFinset, Finset.mem_filter, psi, funext_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩ B
            exact ⟨h1 B, fun hB => hB ▸ h2, h3 B⟩
          · intro h; exact ⟨⟨fun B => (h B).1, (h B0).2.1 rfl⟩, fun B => (h B).2.2⟩
        · intro A B C hC; exact (Finset.mem_filter.1 hC).2.2
      · rw [s.x_supp B0 C0 hC0]
        refine Finset.sum_eq_zero (fun ω hω => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hω
        exact absurd (h2 ▸ (Fintype.mem_piFinset.1 h1) B0) hC0
    · intro ω hω
      have hνω : ν (psi H ω) ≠ 0 := by
        intro h; apply hω; simp only [recon, h, zero_mul, ite_self]
      refine sep_of_chords (τ := psi H ω) (fun e he => hgood.disjoint_of_ne_zero hπc
        (chords_valid hI hJ) hνω he) ?_
      intro j hj t ht htj hjω
      refine Finset.mem_inter.2 ⟨hjω, ?_⟩
      have := htr j hj
      rcases htj with rfl | rfl
      · have h := this.1; unfold trackedAt at h; rwa [dif_pos ht] at h
      · have h := this.2; unfold trackedAt at h; rwa [dif_pos ht] at h
end CoordBoundaries.Throughput
end


