-- Prove2me | solution 1 for HotellingEq.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:19:46.243934+00:00
-- url     : https://prove2.me/submissions/fbc676ae-fa66-4efa-bb38-4e56bd5e2953

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5
import Theorems.hex_be.hex_38.Thm_HotellingEq_lemma_4

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace Counted

@[simp] lemma bind_val' {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma bind_cost' {α β : Type} (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl
@[simp] lemma pure_val' {α : Type} (a : α) : (pure a : Counted α).val = a := rfl
@[simp] lemma pure_cost' {α : Type} (a : α) : (pure a : Counted α).cost = 0 := rfl

lemma existsL_val {α : Type} (l : List α) (p : α → Counted Bool) :
    (existsL l p).val = true ↔ ∃ a ∈ l, (p a).val = true := by
  induction l with
  | nil => simp [existsL]
  | cons a l ih => simp [existsL, ih]

lemma findL_val {α : Type} (l : List α) (p : α → Counted Bool) :
    ((findL l p).val = none ↔ ∀ a ∈ l, (p a).val = false) ∧
    (∀ a, (findL l p).val = some a → a ∈ l ∧ (p a).val = true) := by
  induction l with
  | nil => simp [findL]
  | cons a l ih =>
    constructor
    · simp only [findL, bind_val', pure_val', List.mem_cons, forall_eq_or_imp]
      by_cases h : (p a).val = true
      · simp [h]
      · simp [h, ih.1]
    · intro b hb
      simp only [findL, bind_val', pure_val'] at hb
      by_cases h : (p a).val = true
      · simp [h] at hb; subst hb; simp [h]
      · simp [h] at hb; have := ih.2 b hb; simp [this]

end Counted

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma VoterMeasure.measure_congr {R : ℝ} (V : VoterMeasure R) (A B : Set ℝ)
    (h : A ∩ Set.Icc 0 R = B ∩ Set.Icc 0 R) : V.μ A = V.μ B := by
  rw [← measure_inter_conull (s := A) V.concentrated, h, measure_inter_conull V.concentrated]

lemma utilC_val {R : ℝ} (V : VoterMeasure R) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (utilC (queryF (massOracle V.μ)) R l z r).val = utilTriple V.μ l z r := by
  rcases l with _ | a <;> rcases r with _ | b
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab, massOf]
    have : V.μ (Set.Icc 0 R) = V.μ (region ⊥ ⊤) := V.measure_congr _ _ (by
      ext y; simp [region])
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc 0 ((z + b) / 2)) = V.μ (region ⊥ (((z + b) / 2 : ℝ) : WithTop ℝ)) :=
      V.measure_congr _ _ (by ext y; simp [region]; tauto)
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc ((a + z) / 2) R) = V.μ (region (((a + z) / 2 : ℝ) : WithBot ℝ) ⊤) :=
      V.measure_congr _ _ (by ext y; simp [region]; tauto)
    simp [this]
  · simp only [utilC, botElim, topElim, Option.elim, bind_val', pure_val', queryF, query, sub,
      add, div, Option.getD, utilTriple, lowerBd, upperBd, atomBot, atomTop, massOracle, Fab,
      massOf, mid]
    have : V.μ (Set.Icc ((a + z) / 2) ((z + b) / 2)) =
        V.μ (region (((a + z) / 2 : ℝ) : WithBot ℝ) (((z + b) / 2 : ℝ) : WithTop ℝ)) := by
      congr 1; ext y; simp [region]
    simp [this]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-! ## Neighbours -/

lemma leftNbr_eq_of (S : Finset ℝ) (t : ℝ) (l : WithBot ℝ)
    (h1 : ∀ b ∈ S, b < t → (b : WithBot ℝ) ≤ l) (h2 : ∀ a : ℝ, l = a → a ∈ S ∧ a < t) :
    leftNbr S t = l := by
  unfold leftNbr
  apply le_antisymm
  · apply Finset.max_le
    intro b hb
    rw [Finset.mem_filter] at hb
    exact h1 b hb.1 hb.2
  · rcases l with _ | a
    · exact bot_le
    · obtain ⟨ha, hat⟩ := h2 a rfl
      exact Finset.le_max (Finset.mem_filter.2 ⟨ha, hat⟩)

lemma rightNbr_eq_of (S : Finset ℝ) (t : ℝ) (r : WithTop ℝ)
    (h1 : ∀ b ∈ S, t < b → r ≤ (b : WithTop ℝ)) (h2 : ∀ a : ℝ, r = a → a ∈ S ∧ t < a) :
    rightNbr S t = r := by
  unfold rightNbr
  apply le_antisymm
  · rcases r with _ | a
    · exact le_top
    · obtain ⟨ha, hat⟩ := h2 a rfl
      exact Finset.min_le (Finset.mem_filter.2 ⟨ha, hat⟩)
  · apply Finset.le_min
    intro b hb
    rw [Finset.mem_filter] at hb
    exact h1 b hb.1 hb.2

lemma leftNbr_le (S : Finset ℝ) (t : ℝ) {b : ℝ} (hb : b ∈ S) (hbt : b < t) :
    (b : WithBot ℝ) ≤ leftNbr S t :=
  Finset.le_max (Finset.mem_filter.2 ⟨hb, hbt⟩)

lemma rightNbr_le (S : Finset ℝ) (t : ℝ) {b : ℝ} (hb : b ∈ S) (hbt : t < b) :
    rightNbr S t ≤ (b : WithTop ℝ) :=
  Finset.min_le (Finset.mem_filter.2 ⟨hb, hbt⟩)

lemma leftNbr_mem {S : Finset ℝ} {t a : ℝ} (h : leftNbr S t = (a : WithBot ℝ)) : a ∈ S ∧ a < t := by
  have := Finset.mem_of_max h
  exact Finset.mem_filter.1 this

lemma rightNbr_mem {S : Finset ℝ} {t a : ℝ} (h : rightNbr S t = (a : WithTop ℝ)) : a ∈ S ∧ t < a := by
  have := Finset.mem_of_min h
  exact Finset.mem_filter.1 this

lemma leftNbr_lt (S : Finset ℝ) (t : ℝ) : leftNbr S t < (t : WithBot ℝ) := by
  rcases h : leftNbr S t with _ | a
  · exact WithBot.bot_lt_coe t
  · exact WithBot.coe_lt_coe.2 (leftNbr_mem h).2

lemma lt_rightNbr (S : Finset ℝ) (t : ℝ) : (t : WithTop ℝ) < rightNbr S t := by
  rcases h : rightNbr S t with _ | a
  · exact WithTop.coe_lt_top t
  · exact WithTop.coe_lt_coe.2 (rightNbr_mem h).2

lemma leftNbr_mono {A B : Finset ℝ} (h : A ⊆ B) (t : ℝ) : leftNbr A t ≤ leftNbr B t :=
  Finset.max_mono (Finset.filter_subset_filter _ h)

lemma rightNbr_anti {A B : Finset ℝ} (h : A ⊆ B) (t : ℝ) : rightNbr B t ≤ rightNbr A t :=
  Finset.min_mono (Finset.filter_subset_filter _ h)

@[simp] lemma botSet_bot : botSet (⊥ : WithBot ℝ) = ∅ := rfl
@[simp] lemma botSet_coe (a : ℝ) : botSet (a : WithBot ℝ) = {a} := rfl

lemma mem_botSet {l : WithBot ℝ} {x : ℝ} : x ∈ botSet l ↔ l = (x : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => simp
  | coe a => simp [eq_comm]

lemma leftNbr_insert_self (A : Finset ℝ) (z : ℝ) : leftNbr (insert z A) z = leftNbr A z := by
  unfold leftNbr; congr 1; ext x; simp; intro h; rintro rfl; exact (lt_irrefl _ h).elim

lemma rightNbr_insert_self (A : Finset ℝ) (z : ℝ) : rightNbr (insert z A) z = rightNbr A z := by
  unfold rightNbr; congr 1; ext x; simp; intro h; rintro rfl; exact (lt_irrefl _ h).elim

lemma utilSet_insert_self (μ : Measure ℝ) (A : Finset ℝ) (z : ℝ) :
    utilSet μ (insert z A) z = utilTriple μ (leftNbr A z) z (rightNbr A z) := by
  simp [utilSet, leftNbr_insert_self, rightNbr_insert_self]

/-- Adding a point below another point that is already below `t` does not change the left
neighbour of `t`. -/
lemma leftNbr_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A) (hst : s < t)
    (hl : l < (s : WithBot ℝ)) : leftNbr (A ∪ botSet l) t = leftNbr A t := by
  cases l using WithBot.recBotCoe with
  | bot => simp
  | coe a =>
    have has : a < s := WithBot.coe_lt_coe.1 hl
    unfold leftNbr
    apply le_antisymm
    · apply Finset.max_le
      intro b hb
      simp only [Finset.mem_filter, Finset.mem_union, botSet_coe, Finset.mem_singleton] at hb
      rcases hb with ⟨hb | rfl, hbt⟩
      · exact Finset.le_max (Finset.mem_filter.2 ⟨hb, hbt⟩)
      · exact le_trans (WithBot.coe_le_coe.2 has.le) (Finset.le_max (Finset.mem_filter.2 ⟨hs, hst⟩))
    · exact Finset.max_mono (Finset.filter_subset_filter _ Finset.subset_union_left)

lemma rightNbr_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {t : ℝ} (hl : l ≤ (t : WithBot ℝ)) :
    rightNbr (A ∪ botSet l) t = rightNbr A t := by
  unfold rightNbr
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_union, mem_botSet]
  constructor
  · rintro ⟨hx | hx, htx⟩
    · exact ⟨hx, htx⟩
    · subst hx; exact absurd (WithBot.coe_le_coe.1 hl) (not_le.2 htx)
  · rintro ⟨hx, htx⟩; exact ⟨Or.inl hx, htx⟩

/-! ## Utilities -/

lemma VoterMeasure.real_le {R : ℝ} (V : VoterMeasure R) {A B : Set ℝ} (h : A ⊆ B) :
    massOf V.μ A ≤ massOf V.μ B := by
  have := V.isFinite
  exact measureReal_mono h

lemma mem_region {a : WithBot ℝ} {b : WithTop ℝ} {y : ℝ} :
    y ∈ region a b ↔ a ≤ (y : WithBot ℝ) ∧ (y : WithTop ℝ) ≤ b := Iff.rfl

lemma massOf_union_singleton {R : ℝ} (V : VoterMeasure R) (A : Set ℝ) (x : ℝ) (hx : x ∉ A) :
    massOf V.μ (A ∪ {x}) = massOf V.μ A + massOf V.μ {x} := by
  have := V.isFinite
  unfold massOf
  exact measureReal_union (Set.disjoint_singleton_right.2 hx) (measurableSet_singleton x)

lemma atomTop_nonneg (μ : Measure ℝ) (b : WithTop ℝ) : 0 ≤ atomTop μ b := by
  cases b using WithTop.recTopCoe with
  | top => exact le_rfl
  | coe b => exact ENNReal.toReal_nonneg

lemma atomBot_nonneg (μ : Measure ℝ) (b : WithBot ℝ) : 0 ≤ atomBot μ b := by
  cases b using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe b => exact ENNReal.toReal_nonneg

lemma lowerBd_lt {l : WithBot ℝ} {z : ℝ} (hl : l < (z : WithBot ℝ)) :
    lowerBd l z < (z : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe z
  | coe a =>
    have : a < z := WithBot.coe_lt_coe.1 hl
    show ((mid a z : ℝ) : WithBot ℝ) < z
    exact WithBot.coe_lt_coe.2 (by unfold mid; linarith)

lemma lt_upperBd {r : WithTop ℝ} {z : ℝ} (hr : (z : WithTop ℝ) < r) :
    (z : WithTop ℝ) < upperBd z r := by
  cases r using WithTop.recTopCoe with
  | top => exact WithTop.coe_lt_top z
  | coe b =>
    have : z < b := WithTop.coe_lt_coe.1 hr
    show (z : WithTop ℝ) < ((mid z b : ℝ) : WithTop ℝ)
    exact WithTop.coe_lt_coe.2 (by unfold mid; linarith)

lemma utilTriple_mono_right {R : ℝ} (V : VoterMeasure R) {l : WithBot ℝ} {z : ℝ}
    (hl : l < (z : WithBot ℝ)) {r r' : WithTop ℝ} (hr : (z : WithTop ℝ) < r) (hrr : r ≤ r') :
    utilTriple V.μ l z r ≤ utilTriple V.μ l z r' := by
  unfold utilTriple
  cases r' using WithTop.recTopCoe with
  | top =>
    have h1 : region (lowerBd l z) (upperBd z r) ⊆ region (lowerBd l z) (upperBd z ⊤) := by
      intro y hy; exact ⟨hy.1, le_top⟩
    have h2 := V.real_le h1
    have h3 := atomTop_nonneg V.μ (upperBd z r)
    have h4 : atomTop V.μ (upperBd z ⊤) = 0 := rfl
    linarith
  | coe b' =>
    cases r using WithTop.recTopCoe with
    | top => exact absurd hrr (by simp)
    | coe b =>
      have hbb : b ≤ b' := WithTop.coe_le_coe.1 hrr
      have hzb : z < b := WithTop.coe_lt_coe.1 hr
      rcases hbb.eq_or_lt with h | h
      · subst h; exact le_rfl
      · have hm : mid z b < mid z b' := by unfold mid; linarith
        have hlo := lowerBd_lt hl
        set lo := lowerBd l z
        have e1 : upperBd z (b : WithTop ℝ) = ((mid z b : ℝ) : WithTop ℝ) := rfl
        have e2 : upperBd z (b' : WithTop ℝ) = ((mid z b' : ℝ) : WithTop ℝ) := rfl
        rw [e1, e2]
        have hnot : mid z b' ∉ region lo ((mid z b : ℝ) : WithTop ℝ) := by
          intro hy; exact absurd (WithTop.coe_le_coe.1 hy.2) (not_le.2 hm)
        have hsub : region lo ((mid z b : ℝ) : WithTop ℝ) ∪ {mid z b'} ⊆
            region lo ((mid z b' : ℝ) : WithTop ℝ) := by
          intro y hy
          rcases hy with hy | hy
          · exact ⟨hy.1, le_trans hy.2 (WithTop.coe_le_coe.2 hm.le)⟩
          · rw [Set.mem_singleton_iff] at hy; subst hy
            refine ⟨?_, le_rfl⟩
            have : z < mid z b' := by unfold mid; linarith
            exact le_trans hlo.le (WithBot.coe_le_coe.2 this.le)
        have h1 := V.real_le hsub
        rw [massOf_union_singleton V _ _ hnot] at h1
        have h3 : 0 ≤ atomTop V.μ ((mid z b : ℝ) : WithTop ℝ) := atomTop_nonneg _ _
        have h4 : atomTop V.μ ((mid z b' : ℝ) : WithTop ℝ) = massOf V.μ {mid z b'} := rfl
        rw [h4]
        have h5 : 0 ≤ massOf V.μ {mid z b'} := ENNReal.toReal_nonneg
        linarith

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma utilTriple_mono_left {R : ℝ} (V : VoterMeasure R) {r : WithTop ℝ} {z : ℝ}
    (hr : (z : WithTop ℝ) < r) {l l' : WithBot ℝ} (hl : l < (z : WithBot ℝ)) (hll : l' ≤ l) :
    utilTriple V.μ l z r ≤ utilTriple V.μ l' z r := by
  unfold utilTriple
  cases l' using WithBot.recBotCoe with
  | bot =>
    have h1 : region (lowerBd l z) (upperBd z r) ⊆ region (lowerBd ⊥ z) (upperBd z r) := by
      intro y hy; exact ⟨bot_le, hy.2⟩
    have h2 := V.real_le h1
    have h3 := atomBot_nonneg V.μ (lowerBd l z)
    have h4 : atomBot V.μ (lowerBd ⊥ z) = 0 := rfl
    linarith
  | coe a' =>
    cases l using WithBot.recBotCoe with
    | bot => exact absurd hll (by simp)
    | coe a =>
      have haa : a' ≤ a := WithBot.coe_le_coe.1 hll
      have haz : a < z := WithBot.coe_lt_coe.1 hl
      rcases haa.eq_or_lt with h | h
      · subst h; exact le_rfl
      · have hm : mid a' z < mid a z := by unfold mid; linarith
        have hhi := lt_upperBd hr
        set hi := upperBd z r
        have e1 : lowerBd (a : WithBot ℝ) z = ((mid a z : ℝ) : WithBot ℝ) := rfl
        have e2 : lowerBd (a' : WithBot ℝ) z = ((mid a' z : ℝ) : WithBot ℝ) := rfl
        rw [e1, e2]
        have hnot : mid a' z ∉ region ((mid a z : ℝ) : WithBot ℝ) hi := by
          intro hy; exact absurd (WithBot.coe_le_coe.1 hy.1) (not_le.2 hm)
        have hsub : region ((mid a z : ℝ) : WithBot ℝ) hi ∪ {mid a' z} ⊆
            region ((mid a' z : ℝ) : WithBot ℝ) hi := by
          intro y hy
          rcases hy with hy | hy
          · exact ⟨le_trans (WithBot.coe_le_coe.2 hm.le) hy.1, hy.2⟩
          · rw [Set.mem_singleton_iff] at hy; subst hy
            refine ⟨le_rfl, ?_⟩
            have : mid a' z < z := by unfold mid; linarith
            exact le_trans (WithTop.coe_le_coe.2 this.le) hhi.le
        have h1 := V.real_le hsub
        rw [massOf_union_singleton V _ _ hnot] at h1
        have h3 : 0 ≤ atomBot V.μ ((mid a z : ℝ) : WithBot ℝ) := atomBot_nonneg _ _
        have h4 : atomBot V.μ ((mid a' z : ℝ) : WithBot ℝ) = massOf V.μ {mid a' z} := rfl
        rw [h4]
        have h5 : 0 ≤ massOf V.μ {mid a' z} := ENNReal.toReal_nonneg
        linarith

lemma utilTriple_mono {R : ℝ} (V : VoterMeasure R) {l l' : WithBot ℝ} {z : ℝ}
    {r r' : WithTop ℝ} (hl : l < (z : WithBot ℝ)) (hr : (z : WithTop ℝ) < r) (hll : l' ≤ l)
    (hrr : r ≤ r') : utilTriple V.μ l z r ≤ utilTriple V.μ l' z r' :=
  le_trans (utilTriple_mono_right V hl hr hrr)
    (utilTriple_mono_left V (lt_of_lt_of_le hr hrr) hl hll)

lemma region_formula_nonneg {R : ℝ} (V : VoterMeasure R) (lo : WithBot ℝ) (hi : WithTop ℝ) (z : ℝ)
    (hlo : lo < (z : WithBot ℝ)) (hhi : (z : WithTop ℝ) < hi) :
    0 ≤ massOf V.μ (region lo hi) - atomBot V.μ lo / 2 - atomTop V.μ hi / 2 := by
  cases lo using WithBot.recBotCoe with
  | bot =>
    cases hi using WithTop.recTopCoe with
    | top =>
      have : atomBot V.μ ⊥ = 0 := rfl
      have : atomTop V.μ ⊤ = 0 := rfl
      have : 0 ≤ massOf V.μ (region ⊥ ⊤) := ENNReal.toReal_nonneg
      linarith
    | coe b =>
      have : atomBot V.μ ⊥ = 0 := rfl
      have e : atomTop V.μ (b : WithTop ℝ) = massOf V.μ {b} := rfl
      have hsub : {b} ⊆ region ⊥ (b : WithTop ℝ) := by
        intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨bot_le, le_rfl⟩
      have := V.real_le hsub
      have : 0 ≤ massOf V.μ {b} := ENNReal.toReal_nonneg
      linarith
  | coe a =>
    cases hi using WithTop.recTopCoe with
    | top =>
      have : atomTop V.μ ⊤ = 0 := rfl
      have e : atomBot V.μ (a : WithBot ℝ) = massOf V.μ {a} := rfl
      have hsub : {a} ⊆ region (a : WithBot ℝ) ⊤ := by
        intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨le_rfl, le_top⟩
      have := V.real_le hsub
      have : 0 ≤ massOf V.μ {a} := ENNReal.toReal_nonneg
      linarith
    | coe b =>
      have hab : a < b := by
        have h1 := WithBot.coe_lt_coe.1 hlo
        have h2 := WithTop.coe_lt_coe.1 hhi
        linarith
      have e1 : atomBot V.μ (a : WithBot ℝ) = massOf V.μ {a} := rfl
      have e2 : atomTop V.μ (b : WithTop ℝ) = massOf V.μ {b} := rfl
      have hsub : {a} ∪ {b} ⊆ region (a : WithBot ℝ) (b : WithTop ℝ) := by
        intro y hy
        rcases hy with hy | hy <;> rw [Set.mem_singleton_iff] at hy <;> subst hy
        · exact ⟨le_rfl, WithTop.coe_le_coe.2 hab.le⟩
        · exact ⟨WithBot.coe_le_coe.2 hab.le, le_rfl⟩
      have := V.real_le hsub
      rw [massOf_union_singleton V _ _ (by simp [hab.ne'])] at this
      have : 0 ≤ massOf V.μ {a} := ENNReal.toReal_nonneg
      have : 0 ≤ massOf V.μ {b} := ENNReal.toReal_nonneg
      linarith

lemma utilTriple_nonneg {R : ℝ} (V : VoterMeasure R) {l : WithBot ℝ} {z : ℝ} {r : WithTop ℝ}
    (hl : l < (z : WithBot ℝ)) (hr : (z : WithTop ℝ) < r) : 0 ≤ utilTriple V.μ l z r :=
  region_formula_nonneg V _ _ z (lowerBd_lt hl) (lt_upperBd hr)

lemma utilSet_nonneg {R : ℝ} (V : VoterMeasure R) (S : Finset ℝ) (s : ℝ) :
    0 ≤ utilSet V.μ S s :=
  utilTriple_nonneg V (leftNbr_lt S s) (lt_rightNbr S s)

/-- Removing candidates never lowers the utility of a newcomer at `z`. -/
lemma utilSet_insert_anti {R : ℝ} (V : VoterMeasure R) {A B : Finset ℝ} (h : A ⊆ B) (z : ℝ) :
    utilSet V.μ (insert z B) z ≤ utilSet V.μ (insert z A) z := by
  rw [utilSet_insert_self, utilSet_insert_self]
  exact utilTriple_mono V (leftNbr_lt B z) (lt_rightNbr B z) (leftNbr_mono h z)
    (rightNbr_anti h z)

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- The semantic layers of the table. -/
def Lsem (D : DPSpec) : ℕ → Layer
  | 0 => fun l s r mu md => (baseCell D l s r mu md).val
  | t + 1 => fun l s r mu md => (stepCell D (decide (t = 0)) (Lsem D t) l s r mu md).val

lemma tables_val (D : DPSpec) (m : ℕ) : ∀ t, ∀ t' ≤ t, (tables D m t).val t' = Lsem D t'
  | 0, t', h => by
    have : t' = 0 := by omega
    subst this
    rfl
  | t + 1, t', h => by
    have ih := tables_val D m t
    show (if t' = t + 1 then _ else _) = _
    split_ifs with h'
    · subst h'
      funext l s r mu md
      show (stepCell D (decide (t = 0)) ((tables D m t).val t) l s r mu md).val = _
      rw [ih t le_rfl]
      rfl
    · exact ih t' (by omega)

lemma table_eq (D : DPSpec) (m i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ m) :
    table D m i = Lsem D (m - i) :=
  tables_val D m (m - 1) (m - i) (by omega)

lemma baseCell_val (D : DPSpec) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    (baseCell D l s r mu md).val = true ↔ (D.cell l s r mu md).val = true ∧ r = ⊤ := by
  simp [baseCell, charge]

lemma stepCell_val (D : DPSpec) (last : Bool) (nxt : Layer) (l : WithBot ℝ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) :
    (stepCell D last nxt l s r mu md).val = true ↔ (D.cell l s r mu md).val = true ∧
      ∃ r' : ℝ, r = (r' : WithTop ℝ) ∧ ∃ t ∈ nextDom D last, ∃ mu' ∈ D.vals, ∃ md' ∈ D.vals,
        (r' : WithTop ℝ) < t ∧ D.link mu md mu' md' = true ∧ nxt (s : WithBot ℝ) r' t mu' md' = true := by
  cases r using WithTop.recTopCoe with
  | top =>
    simp only [stepCell, bind_val', pure_val', Bool.and_eq_true]
    have : (topElim (⊤ : WithTop ℝ) (pure false : Counted Bool) (fun r' =>
          existsL (nextDom D last) fun t =>
            existsL D.vals fun mu' =>
              existsL D.vals fun md' => do
                let g ← ltTop r' t
                charge 3
                let v ← lookupLayer nxt (↑s) r' t mu' md'
                pure (g && D.link mu md mu' md' && v))).val = false := rfl
    simp [this]
  | coe r' =>
    simp only [stepCell, bind_val', pure_val', Bool.and_eq_true]
    simp only [topElim, Option.elim]
    rw [existsL_val]
    simp only [existsL_val, bind_val', pure_val', ltTop, lookupLayer, charge, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, t, ht, mu', hmu', md', hmd', ⟨hg, hl⟩, hv⟩
      exact ⟨h1, r', rfl, t, ht, mu', hmu', md', hmd', hg, hl, hv⟩
    · rintro ⟨h1, r'', hr, t, ht, mu', hmu', md', hmd', hg, hl, hv⟩
      have : r' = r'' := WithTop.coe_injective hr
      subst this
      exact ⟨h1, t, ht, mu', hmu', md', hmd', ⟨hg, hl⟩, hv⟩

lemma Lsem_zero (D : DPSpec) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Lsem D 0 l s r mu md = true ↔ (D.cell l s r mu md).val = true ∧ r = ⊤ :=
  baseCell_val D l s r mu md

lemma Lsem_succ (D : DPSpec) (t : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Lsem D (t + 1) l s r mu md = true ↔ (D.cell l s r mu md).val = true ∧
      ∃ r' : ℝ, r = (r' : WithTop ℝ) ∧ ∃ u ∈ nextDom D (decide (t = 0)), ∃ mu' ∈ D.vals,
        ∃ md' ∈ D.vals, (r' : WithTop ℝ) < u ∧ D.link mu md mu' md' = true ∧
          Lsem D t (s : WithBot ℝ) r' u mu' md' = true :=
  stepCell_val D _ _ l s r mu md

lemma mem_nextDom (D : DPSpec) (last : Bool) (u : WithTop ℝ) :
    u ∈ nextDom D last ↔ (last = true ∧ u = ⊤) ∨ (last = false ∧ ∃ a ∈ D.pos, u = (a : WithTop ℝ)) := by
  cases last <;> simp [nextDom, eq_comm]

lemma finalTest_val (D : DPSpec) (m : ℕ) (hm : 1 ≤ m) :
    (finalTest D m).val = true ↔ ∃ s1 ∈ D.pos, ∃ s2 ∈ rightDom D.pos, ∃ mu ∈ D.vals, ∃ md ∈ D.vals,
      Lsem D (m - 1) ⊥ s1 s2 mu md = true := by
  simp only [finalTest, bind_val', existsL_val, lookupLayer]
  rw [tables_val D m (m - 1) (m - 1) le_rfl]
  simp only [startDom, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c, ⟨s1, h1, s2, h2, mu, h3, md, h4, rfl⟩, hv⟩
    exact ⟨s1, h1, s2, h2, mu, h3, md, h4, hv⟩
  · rintro ⟨s1, h1, s2, h2, mu, h3, md, h4, hv⟩
    exact ⟨_, ⟨s1, h1, s2, h2, mu, h3, md, h4, rfl⟩, hv⟩

lemma mapL_val {α β : Type} (l : List α) (f : α → Counted β) :
    (mapL l f).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapL, ih]

lemma maxL_val {α : Type} (init : ℝ) (l : List α) (f : α → Counted ℝ) (v : ℝ) :
    (maxL init l f).val ≤ v ↔ init ≤ v ∧ ∀ a ∈ l, (f a).val ≤ v := by
  induction l with
  | nil => simp [maxL]
  | cons a l ih =>
    simp only [maxL, bind_val', pure_val', le, List.mem_cons, forall_eq_or_imp]
    by_cases h : (f a).val ≤ (maxL init l f).val
    · simp only [h, decide_true, ite_true]
      rw [ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h (ih.2 ⟨h1, h2⟩), h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · simp only [h, decide_false]
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · intro hv
        have : (maxL init l f).val ≤ v := le_trans (le_of_lt (not_le.1 h)) hv
        rw [ih] at this
        exact ⟨this.1, hv, this.2⟩
      · rintro ⟨_, h2, _⟩; exact h2

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma mem_leftDom (P : List ℝ) (l : WithBot ℝ) :
    l ∈ leftDom P ↔ ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P := by
  cases l using WithBot.recBotCoe with
  | bot => simp [leftDom]
  | coe a => simp [leftDom]

lemma mem_rightDom (P : List ℝ) (r : WithTop ℝ) :
    r ∈ rightDom P ↔ ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P := by
  cases r using WithTop.recTopCoe with
  | top => simp [rightDom]
  | coe a => simp [rightDom]

lemma mem_sortedPc (Pc : Finset ℕ) (x : ℝ) : x ∈ sortedPc Pc ↔ x ∈ PcR Pc := by
  simp [sortedPc, PcR]

lemma bestUC_le (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (p : WithBot ℝ) (q : WithTop ℝ) (v : ℝ) :
    (bestUC P util p q).val ≤ v ↔ 0 ≤ v ∧ ∀ z ∈ P, p < (z : WithBot ℝ) → (z : WithTop ℝ) < q →
      (util p z q).val ≤ v := by
  unfold bestUC
  rw [maxL_val]
  have key : ∀ z, (do
      let a ← ltBot p z
      let b ← ltTop z q
      if a && b then util p z q else pure 0 : Counted ℝ).val =
      if p < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < q then (util p z q).val else 0 := by
    intro z
    simp only [bind_val', ltBot, ltTop]
    by_cases h1 : p < (z : WithBot ℝ) <;> by_cases h2 : (z : WithTop ℝ) < q <;> simp [h1, h2]
  simp only [key]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun z hz h1 h2 => ?_⟩
    have := h z hz
    rwa [if_pos ⟨h1, h2⟩] at this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun z hz => ?_⟩
    split_ifs with hh
    · exact h z hz hh.1 hh.2
    · exact h0

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma min_eq_coe_iff (T : Finset ℝ) (s : ℝ) : T.min = (s : WithTop ℝ) ↔ s ∈ T ∧ ∀ b ∈ T, s ≤ b := by
  constructor
  · intro h
    exact ⟨Finset.mem_of_min h, fun b hb => Finset.min_le_of_eq hb h⟩
  · rintro ⟨hs, h⟩
    exact le_antisymm (Finset.min_le hs) (Finset.le_min fun b hb => WithTop.coe_le_coe.2 (h b hb))

lemma rightNbr_coe_iff (T : Finset ℝ) (s a : ℝ) :
    rightNbr T s = (a : WithTop ℝ) ↔ a ∈ T ∧ s < a ∧ ∀ b ∈ T, s < b → a ≤ b := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := rightNbr_mem h
    exact ⟨h1, h2, fun b hb hsb => WithTop.coe_le_coe.1 (h ▸ rightNbr_le T s hb hsb)⟩
  · rintro ⟨h1, h2, h3⟩
    apply rightNbr_eq_of
    · intro b hb hsb; exact WithTop.coe_le_coe.2 (h3 b hb hsb)
    · intro a' ha'; cases WithTop.coe_injective ha'; exact ⟨h1, h2⟩

lemma rightNbr_top_iff (T : Finset ℝ) (s : ℝ) : rightNbr T s = ⊤ ↔ ∀ b ∈ T, b ≤ s := by
  constructor
  · intro h b hb
    by_contra hc
    have := rightNbr_le T s hb (not_le.1 hc)
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    apply rightNbr_eq_of
    · intro b hb hsb; exact absurd (h b hb) (not_le.2 hsb)
    · intro a ha; exact absurd ha (by simp)

/-- (L1) -/
lemma leftNbr_min (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (hT : T.min = (s : WithTop ℝ))
    (hl : l < (s : WithBot ℝ)) : leftNbr (T ∪ botSet l) s = l := by
  rw [min_eq_coe_iff] at hT
  apply leftNbr_eq_of
  · intro b hb hbs
    rcases Finset.mem_union.1 hb with hb | hb
    · exact absurd (hT.2 b hb) (not_le.2 hbs)
    · exact le_of_eq (mem_botSet.1 hb).symm
  · intro a ha
    subst ha
    exact ⟨Finset.mem_union_right _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hl⟩

/-- (L3) a point between `l` and the minimum `s`. -/
lemma nbrs_below_min (T : Finset ℝ) (l : WithBot ℝ) (s z : ℝ) (hT : T.min = (s : WithTop ℝ))
    (hlz : l < (z : WithBot ℝ)) (hzs : z < s) :
    leftNbr (T ∪ botSet l) z = l ∧ rightNbr (T ∪ botSet l) z = (s : WithTop ℝ) := by
  rw [min_eq_coe_iff] at hT
  constructor
  · apply leftNbr_eq_of
    · intro b hb hbz
      rcases Finset.mem_union.1 hb with hb | hb
      · exact absurd (hT.2 b hb) (not_le.2 (hbz.trans hzs))
      · exact le_of_eq (mem_botSet.1 hb).symm
    · intro a ha
      subst ha
      exact ⟨Finset.mem_union_right _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hlz⟩
  · rw [rightNbr_union_botSet _ _ hlz.le, rightNbr_coe_iff]
    exact ⟨hT.1, hzs, fun b hb _ => hT.2 b hb⟩

/-- (L4) a point between the minimum `s` and its right neighbour `r'`. -/
lemma nbrs_above_min (T : Finset ℝ) (l : WithBot ℝ) (s z : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ))
    (hsz : s < z) (hzr : (z : WithTop ℝ) < r) :
    leftNbr (T ∪ botSet l) z = (s : WithBot ℝ) ∧ rightNbr (T ∪ botSet l) z = r := by
  rw [min_eq_coe_iff] at hT
  constructor
  · rw [leftNbr_union_botSet _ _ hT.1 hsz hl]
    apply leftNbr_eq_of
    · intro b hb hbz
      apply WithBot.coe_le_coe.2
      by_contra hc
      have h1 := rightNbr_le T s hb (not_le.1 hc)
      rw [hr] at h1
      exact absurd (lt_of_lt_of_le hzr h1) (not_lt.2 (WithTop.coe_le_coe.2 hbz.le))
    · intro a ha; cases WithBot.coe_injective ha; exact ⟨hT.1, hsz⟩
  · rw [rightNbr_union_botSet _ _ (le_trans hl.le (WithBot.coe_le_coe.2 hsz.le))]
    rw [← hr]
    apply rightNbr_eq_of
    · intro b hb hzb
      exact rightNbr_le T s hb (hsz.trans hzb)
    · intro a ha
      obtain ⟨h1, h2⟩ := rightNbr_mem ha
      refine ⟨h1, ?_⟩
      rw [ha] at hr; rw [← hr] at hzr
      exact WithTop.coe_lt_coe.1 hzr

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma union_botSet_coe (A : Finset ℝ) (s : ℝ) : A ∪ botSet (s : WithBot ℝ) = insert s A := by
  ext x; simp [or_comm]

lemma nbrs_union_botSet (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A) (hst : s < t)
    (hl : l < (s : WithBot ℝ)) :
    leftNbr (A ∪ botSet l) t = leftNbr A t ∧ rightNbr (A ∪ botSet l) t = rightNbr A t :=
  ⟨leftNbr_union_botSet A l hs hst hl,
    rightNbr_union_botSet A l (le_trans hl.le (WithBot.coe_le_coe.2 hst.le))⟩

lemma utilSet_union_botSet (μ : Measure ℝ) (A : Finset ℝ) (l : WithBot ℝ) {s t : ℝ} (hs : s ∈ A)
    (hst : s < t) (hl : l < (s : WithBot ℝ)) : utilSet μ (A ∪ botSet l) t = utilSet μ A t := by
  obtain ⟨h1, h2⟩ := nbrs_union_botSet A l hs hst hl
  simp [utilSet, h1, h2]

lemma utilSet_insert_union_botSet (μ : Measure ℝ) (A : Finset ℝ) (l : WithBot ℝ) {s z : ℝ}
    (hs : s ∈ A) (hsz : s < z) (hl : l < (s : WithBot ℝ)) :
    utilSet μ (insert z (A ∪ botSet l)) z = utilSet μ (insert z A) z := by
  obtain ⟨h1, h2⟩ := nbrs_union_botSet A l hs hsz hl
  rw [utilSet_insert_self, utilSet_insert_self, h1, h2]

/-- The right-hand side of Lemmas 3/4 (with `k = m − i`). -/
def RHSPred (μ : Measure ℝ) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) : Prop :=
  md - ε ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ P ∧ T.card = k + 1 ∧ T.min = (s : WithTop ℝ) ∧
    rightNbr T s = r ∧
    (∀ t ∈ T, BestUBound μ Q (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
      (utilSet μ (T ∪ botSet l) t + ε)) ∧
    (∀ t ∈ T, mu ≤ utilSet μ (T ∪ botSet l) t) ∧
    (∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md)

lemma c_below (μ : Measure ℝ) (Q : Set ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s md : ℝ)
    (hT : T.min = (s : WithTop ℝ))
    (hc : ∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md) :
    BestUBound μ Q l (s : WithTop ℝ) md := by
  intro z hz ⟨hlz, hzs⟩
  have hzs' : z < s := WithTop.coe_lt_coe.1 hzs
  obtain ⟨h1, h2⟩ := nbrs_below_min T l s z hT hlz hzs'
  have hmin := (min_eq_coe_iff T s).1 hT
  have hnot : z ∉ T ∪ botSet l := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · exact absurd (hmin.2 z h) (not_le.2 hzs')
    · rw [mem_botSet] at h; rw [h] at hlz; exact lt_irrefl _ hlz
  have := hc z hz hlz.le hnot
  rwa [utilSet_insert_self, h1, h2] at this

lemma c_above (μ : Measure ℝ) (Q : Set ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s md : ℝ)
    (r : WithTop ℝ) (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ))
    (hc : ∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md) :
    BestUBound μ Q (s : WithBot ℝ) r md := by
  intro z hz ⟨hsz, hzr⟩
  have hsz' : s < z := WithBot.coe_lt_coe.1 hsz
  obtain ⟨h1, h2⟩ := nbrs_above_min T l s z r hT hr hl hsz' hzr
  have hnot : z ∉ T ∪ botSet l := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · have := rightNbr_le T s h hsz'
      rw [hr] at this
      exact absurd (lt_of_lt_of_le hzr this) (lt_irrefl _)
    · rw [mem_botSet] at h; rw [h] at hl
      exact absurd (hl.trans hsz) (lt_irrefl _)
  have := hc z hz (le_trans hl.le hsz.le) hnot
  rwa [utilSet_insert_self, h1, h2] at this

lemma nbrs_min (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ)) :
    leftNbr (T ∪ botSet l) s = l ∧ rightNbr (T ∪ botSet l) s = r :=
  ⟨leftNbr_min T l s hT hl, by rw [rightNbr_union_botSet _ _ hl.le, hr]⟩

lemma utilSet_min (μ : Measure ℝ) (T : Finset ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (hT : T.min = (s : WithTop ℝ)) (hr : rightNbr T s = r) (hl : l < (s : WithBot ℝ)) :
    utilSet μ (T ∪ botSet l) s = utilTriple μ l s r := by
  obtain ⟨h1, h2⟩ := nbrs_min T l s r hT hr hl
  simp [utilSet, h1, h2]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- The semantics of a cell with conditions C1′ (slack `ε`). -/
def CellSem (μ : Measure ℝ) (Q : Set ℝ) (ε : ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Prop :=
  l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧ md - ε ≤ mu ∧
    BestUBound μ Q l r (utilTriple μ l s r + ε) ∧ mu ≤ utilTriple μ l s r ∧
    BestUBound μ Q l (s : WithTop ℝ) md ∧ BestUBound μ Q (s : WithBot ℝ) r md

theorem core_Lsem {R : ℝ} (V : VoterMeasure R) (D : DPSpec) (P Q : Set ℝ) (ε : ℝ)
    (hpos : ∀ x, x ∈ D.pos ↔ x ∈ P)
    (hvals : ∀ x ∈ D.vals, 0 ≤ x)
    (hcell : ∀ l s r mu md, 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem V.μ Q ε l s r mu md))
    (hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md)) :
    ∀ k (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ), s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → l < (s : WithBot ℝ) → mu ∈ D.vals → md ∈ D.vals →
      (Lsem D k l s r mu md = true ↔ RHSPred V.μ Q P ε k l s r mu md) := by
  intro k
  induction k with
  | zero =>
    intro l s r mu md hs hrP hls hmu hmd
    rw [Lsem_zero, hcell _ _ _ _ _ (hvals md hmd)]
    constructor
    · rintro ⟨⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩, rfl⟩
      have hT : ({s} : Finset ℝ).min = (s : WithTop ℝ) := Finset.min_singleton
      have hr : rightNbr {s} s = ⊤ := (rightNbr_top_iff _ _).2 (by simp)
      refine ⟨h1, {s}, by simpa using hs, by simp, hT, hr, ?_, ?_, ?_⟩
      · intro t ht
        rw [Finset.mem_singleton] at ht; subst ht
        obtain ⟨e1, e2⟩ := nbrs_min {t} l t ⊤ hT hr hls
        rw [e1, e2, utilSet_min V.μ {t} l t ⊤ hT hr hls]
        exact hbu
      · intro t ht
        rw [Finset.mem_singleton] at ht; subst ht
        rw [utilSet_min V.μ {t} l t ⊤ hT hr hls]; exact hmuu
      · intro z hz hlz hzn
        have hzs : z ≠ s := fun h => hzn (Finset.mem_union_left _ (by simp [h]))
        have hlz' : l < (z : WithBot ℝ) := lt_of_le_of_ne hlz (fun h => hzn
          (Finset.mem_union_right _ (mem_botSet.2 h)))
        rcases lt_or_gt_of_ne hzs with h | h
        · obtain ⟨e1, e2⟩ := nbrs_below_min {s} l s z hT hlz' h
          rw [utilSet_insert_self, e1, e2]
          exact hbl z hz ⟨hlz', WithTop.coe_lt_coe.2 h⟩
        · obtain ⟨e1, e2⟩ := nbrs_above_min {s} l s z ⊤ hT hr hls h (WithTop.coe_lt_top z)
          rw [utilSet_insert_self, e1, e2]
          exact hbr z hz ⟨WithBot.coe_lt_coe.2 h, WithTop.coe_lt_top z⟩
    · rintro ⟨h1, T, hTP, hcard, hT, hr, ha, hb, hc⟩
      have hmin := (min_eq_coe_iff T s).1 hT
      have hTs : T = {s} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard
        rw [ha] at hmin ⊢
        simp at hmin; rw [hmin.1]
      subst hTs
      have hrt : r = ⊤ := by rw [← hr]; exact (rightNbr_top_iff _ _).2 (by simp)
      subst hrt
      obtain ⟨e1, e2⟩ := nbrs_min {s} l s ⊤ hT hr hls
      have hu := utilSet_min V.μ {s} l s ⊤ hT hr hls
      refine ⟨⟨hls, WithTop.coe_lt_top s, h1, ?_, ?_, c_below V.μ Q {s} l s md hT hc,
        c_above V.μ Q {s} l s md ⊤ hT hr hls hc⟩, rfl⟩
      · have := ha s (by simp); rwa [e1, e2, hu] at this
      · have := hb s (by simp); rwa [hu] at this
  | succ t ih =>
    intro l s r mu md hs hrP hls hmu hmd
    rw [Lsem_succ, hcell _ _ _ _ _ (hvals md hmd)]
    constructor
    · rintro ⟨⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩, r', rfl, u, hu, mu', hmu', md', hmd', hru, hl, hnext⟩
      rw [hlink] at hl
      obtain ⟨hl1, -, hl3⟩ := hl
      have hsr' : s < r' := WithTop.coe_lt_coe.1 hsr
      have huP : ∀ a : ℝ, u = (a : WithTop ℝ) → a ∈ P := by
        intro a ha
        rcases (mem_nextDom D _ u).1 hu with ⟨-, hu'⟩ | ⟨-, b, hb, hb'⟩
        · rw [hu'] at ha; exact absurd ha (by simp)
        · rw [hb'] at ha; have := WithTop.coe_injective ha; subst this; exact (hpos _).1 hb
      obtain ⟨h1', T', hT'P, hcard', hT', hr', ha', hb', hc'⟩ :=
        (ih (s : WithBot ℝ) r' u mu' md' (hrP r' rfl) huP (WithBot.coe_lt_coe.2 hsr') hmu' hmd').1 hnext
      have hmin' := (min_eq_coe_iff T' r').1 hT'
      have hsT' : ∀ b ∈ T', s < b := fun b hb => lt_of_lt_of_le hsr' (hmin'.2 b hb)
      have hsnot : s ∉ T' := fun h => lt_irrefl _ (hsT' s h)
      set T := insert s T' with hTdef
      have hTeq : T' ∪ botSet (s : WithBot ℝ) = T := union_botSet_coe T' s
      have hT : T.min = (s : WithTop ℝ) := by
        rw [min_eq_coe_iff]
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        intro b hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact le_rfl
        · exact (hsT' b hb).le
      have hr : rightNbr T s = (r' : WithTop ℝ) := by
        rw [rightNbr_coe_iff]
        refine ⟨Finset.mem_insert_of_mem hmin'.1, hsr', ?_⟩
        intro b hb hsb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd hsb (lt_irrefl _)
        · exact hmin'.2 b hb
      have hsT : s ∈ T := Finset.mem_insert_self _ _
      refine ⟨h1, T, ?_, ?_, hT, hr, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hs
        · exact hT'P hx
      · rw [Finset.card_insert_of_notMem hsnot, hcard']
      · intro t0 ht0
        rcases Finset.mem_insert.1 ht0 with rfl | ht0
        · obtain ⟨e1, e2⟩ := nbrs_min T l t0 _ hT hr hls
          rw [e1, e2, utilSet_min V.μ T l t0 _ hT hr hls]
          exact hbu
        · obtain ⟨e1, e2⟩ := nbrs_union_botSet T l hsT (hsT' t0 ht0) hls
          rw [e1, e2, utilSet_union_botSet V.μ T l hsT (hsT' t0 ht0) hls, ← hTeq]
          exact ha' t0 ht0
      · intro t0 ht0
        rcases Finset.mem_insert.1 ht0 with rfl | ht0
        · rw [utilSet_min V.μ T l t0 _ hT hr hls]; exact hmuu
        · rw [utilSet_union_botSet V.μ T l hsT (hsT' t0 ht0) hls, ← hTeq]
          exact le_trans hl1 (hb' t0 ht0)
      · intro z hz hlz hzn
        have hzs : z ≠ s := fun h => hzn (Finset.mem_union_left _ (by rw [h]; exact hsT))
        have hlz' : l < (z : WithBot ℝ) := lt_of_le_of_ne hlz (fun h => hzn
          (Finset.mem_union_right _ (mem_botSet.2 h)))
        rcases lt_or_gt_of_ne hzs with h | h
        · obtain ⟨e1, e2⟩ := nbrs_below_min T l s z hT hlz' h
          rw [utilSet_insert_self, e1, e2]
          exact hbl z hz ⟨hlz', WithTop.coe_lt_coe.2 h⟩
        · rw [utilSet_insert_union_botSet V.μ T l hsT h hls, ← hTeq]
          have hzn' : z ∉ T' ∪ botSet (s : WithBot ℝ) := by
            rw [hTeq]; exact fun hh => hzn (Finset.mem_union_left _ hh)
          exact le_trans (hc' z hz (WithBot.coe_le_coe.2 h.le) hzn') hl3
    · rintro ⟨h1, T, hTP, hcard, hT, hr, ha, hb, hc⟩
      have hmin := (min_eq_coe_iff T s).1 hT
      -- `r` is finite
      obtain ⟨b0, hb0T, hb0s⟩ : ∃ b ∈ T, b ≠ s := by
        by_contra hcon
        push Not at hcon
        have : T ⊆ {s} := fun x hx => by rw [Finset.mem_singleton]; exact hcon x hx
        have := Finset.card_le_card this
        rw [hcard] at this; simp at this
      have hsb0 : s < b0 := lt_of_le_of_ne (hmin.2 b0 hb0T) (Ne.symm hb0s)
      obtain ⟨r', rfl⟩ : ∃ r' : ℝ, r = (r' : WithTop ℝ) := by
        cases r using WithTop.recTopCoe with
        | top => exact absurd ((rightNbr_top_iff T s).1 hr b0 hb0T) (not_le.2 hsb0)
        | coe a => exact ⟨a, rfl⟩
      obtain ⟨hr'T, hsr', hr'min⟩ := (rightNbr_coe_iff T s r').1 hr
      set T' := T.erase s with hT'def
      have hTeq : T' ∪ botSet (s : WithBot ℝ) = T := by
        rw [union_botSet_coe]; exact Finset.insert_erase hmin.1
      have hT' : T'.min = (r' : WithTop ℝ) := by
        rw [min_eq_coe_iff]
        refine ⟨Finset.mem_erase.2 ⟨(ne_of_lt hsr').symm, hr'T⟩, ?_⟩
        intro b hb
        obtain ⟨hbs, hbT⟩ := Finset.mem_erase.1 hb
        exact hr'min b hbT (lt_of_le_of_ne (hmin.2 b hbT) (Ne.symm hbs))
      have hcard' : T'.card = t + 1 := by
        rw [Finset.card_erase_of_mem hmin.1, hcard]; rfl
      have hsT' : ∀ b ∈ T', s < b := fun b hb =>
        lt_of_lt_of_le hsr' (Finset.min_le_of_eq hb hT')
      set u := rightNbr T' r' with hu
      have huP : ∀ a : ℝ, u = (a : WithTop ℝ) → a ∈ P := by
        intro a ha
        exact hTP (Finset.mem_of_mem_erase (rightNbr_mem ha).1)
      have hudom : u ∈ nextDom D (decide (t = 0)) := by
        rw [mem_nextDom]
        by_cases ht : t = 0
        · left
          refine ⟨by simp [ht], ?_⟩
          rw [hu, rightNbr_top_iff]
          intro b hb
          subst ht
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard'
          have hr'm := Finset.mem_of_min hT'
          rw [ha] at hb hr'm
          rw [Finset.mem_singleton] at hb hr'm
          rw [hb, hr'm]
        · right
          refine ⟨by simp [ht], ?_⟩
          obtain ⟨b1, hb1T, hb1r⟩ : ∃ b ∈ T', b ≠ r' := by
            by_contra hcon
            push Not at hcon
            have : T' ⊆ {r'} := fun x hx => by rw [Finset.mem_singleton]; exact hcon x hx
            have := Finset.card_le_card this
            rw [hcard'] at this; simp at this; exact ht this
          have hrb1 : r' < b1 := lt_of_le_of_ne (Finset.min_le_of_eq hb1T hT') (Ne.symm hb1r)
          cases hu' : u using WithTop.recTopCoe with
          | top =>
            rw [hu, rightNbr_top_iff] at hu'
            exact absurd (hu' b1 hb1T) (not_le.2 hrb1)
          | coe a => exact ⟨a, (hpos a).2 (huP a hu'), rfl⟩
      have hRHS' : RHSPred V.μ Q P ε t (s : WithBot ℝ) r' u mu md := by
        refine ⟨h1, T', fun x hx => hTP (Finset.mem_of_mem_erase hx), hcard', hT', rfl, ?_, ?_, ?_⟩
        · intro t0 ht0
          rw [hTeq]
          have := ha t0 (Finset.mem_of_mem_erase ht0)
          rwa [utilSet_union_botSet V.μ T l hmin.1 (hsT' t0 ht0) hls,
            (nbrs_union_botSet T l hmin.1 (hsT' t0 ht0) hls).1,
            (nbrs_union_botSet T l hmin.1 (hsT' t0 ht0) hls).2] at this
        · intro t0 ht0
          rw [hTeq]
          have := hb t0 (Finset.mem_of_mem_erase ht0)
          rwa [utilSet_union_botSet V.μ T l hmin.1 (hsT' t0 ht0) hls] at this
        · intro z hz hsz hzn
          rw [hTeq] at hzn ⊢
          have hsz' : s < z := by
            rcases (WithBot.coe_le_coe.1 hsz).lt_or_eq with h | h
            · exact h
            · subst h; exact absurd hmin.1 hzn
          have := hc z hz (le_trans hls.le hsz) (by
            intro hh
            rcases Finset.mem_union.1 hh with hh | hh
            · exact hzn hh
            · rw [mem_botSet] at hh; rw [hh] at hls
              exact absurd (hls.trans (WithBot.coe_lt_coe.2 hsz')) (lt_irrefl _))
          rwa [utilSet_insert_union_botSet V.μ T l hmin.1 hsz' hls] at this
      have hnext := (ih (s : WithBot ℝ) r' u mu md (hTP hr'T) huP (WithBot.coe_lt_coe.2 hsr')
        hmu hmd).2 hRHS'
      obtain ⟨e1, e2⟩ := nbrs_min T l s _ hT hr hls
      have hus := utilSet_min V.μ T l s _ hT hr hls
      refine ⟨⟨hls, WithTop.coe_lt_coe.2 hsr', h1, ?_, ?_, c_below V.μ Q T l s md hT hc,
        c_above V.μ Q T l s md _ hT hr hls hc⟩, r', rfl, u, hudom, mu, hmu, md, hmd,
        lt_rightNbr T' r', ?_, hnext⟩
      · have := ha s hmin.1; rwa [e1, e2, hus] at this
      · have := hb s hmin.1; rwa [hus] at this
      · rw [hlink]; exact ⟨le_rfl, h1, le_rfl⟩

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- A possibly-dummy right candidate as a finite set. -/
def topSet' (r : WithTop ℝ) : Finset ℝ := topElim r ∅ (fun a => {a})

lemma mem_topSet' {r : WithTop ℝ} {x : ℝ} : x ∈ topSet' r ↔ r = (x : WithTop ℝ) := by
  cases r using WithTop.recTopCoe with
  | top => show x ∈ (∅ : Finset ℝ) ↔ _; simp
  | coe a => show x ∈ ({a} : Finset ℝ) ↔ _; simp [eq_comm]

lemma tripleVal_mem_Vset (μ : Measure ℝ) (P : Set ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ)
    (hl : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) (hz : z ∈ P) (hr : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P)
    (hlz : l < (z : WithBot ℝ)) (hzr : (z : WithTop ℝ) < r) : utilTriple μ l z r ∈ Vset μ P := by
  refine ⟨insert z (botSet l ∪ topSet' r), ?_, z, Finset.mem_insert_self _ _, ?_⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe, mem_botSet, mem_topSet'] at hx
    rcases hx with rfl | hx | hx
    · exact hz
    · exact hl x hx
    · exact hr x hx
  · rw [utilSet_insert_self]
    have e1 : leftNbr (botSet l ∪ topSet' r) z = l := by
      apply leftNbr_eq_of
      · intro b hb hbz
        rcases Finset.mem_union.1 hb with hb | hb
        · exact le_of_eq (mem_botSet.1 hb).symm
        · rw [mem_topSet'] at hb; rw [hb] at hzr
          exact absurd (WithTop.coe_lt_coe.1 hzr) (not_lt.2 hbz.le)
      · intro a ha; subst ha
        exact ⟨Finset.mem_union_left _ (mem_botSet.2 rfl), WithBot.coe_lt_coe.1 hlz⟩
    have e2 : rightNbr (botSet l ∪ topSet' r) z = r := by
      apply rightNbr_eq_of
      · intro b hb hzb
        rcases Finset.mem_union.1 hb with hb | hb
        · rw [mem_botSet] at hb; rw [hb] at hlz
          exact absurd (WithBot.coe_lt_coe.1 hlz) (not_lt.2 hzb.le)
        · exact le_of_eq (mem_topSet'.1 hb)
      · intro a ha; subst ha
        exact ⟨Finset.mem_union_right _ (mem_topSet'.2 rfl), WithTop.coe_lt_coe.1 hzr⟩
    rw [e1, e2]

lemma Vset_iff (μ : Measure ℝ) (P : Set ℝ) (x : ℝ) : x ∈ Vset μ P ↔
    ∃ l : WithBot ℝ, ∃ z : ℝ, ∃ r : WithTop ℝ, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) ∧ z ∈ P ∧
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) ∧ l < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < r ∧
      x = utilTriple μ l z r := by
  constructor
  · rintro ⟨S, hS, s, hs, rfl⟩
    refine ⟨leftNbr S s, s, rightNbr S s, ?_, hS hs, ?_, leftNbr_lt S s, lt_rightNbr S s, rfl⟩
    · intro a ha; exact hS (leftNbr_mem ha).1
    · intro a ha; exact hS (rightNbr_mem ha).1
  · rintro ⟨l, z, r, hl, hz, hr, hlz, hzr, rfl⟩
    exact tripleVal_mem_Vset μ P l z r hl hz hr hlz hzr

lemma mem_tripleDom (P : List ℝ) (c : WithBot ℝ × ℝ × WithTop ℝ) :
    c ∈ tripleDom P ↔ c.1 ∈ leftDom P ∧ c.2.1 ∈ P ∧ c.2.2 ∈ rightDom P := by
  obtain ⟨l, z, r⟩ := c
  simp [tripleDom]

lemma mem_valsC (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) (x : ℝ) :
    x ∈ (valsC P util).val ↔ ∃ l : WithBot ℝ, ∃ z : ℝ, ∃ r : WithTop ℝ, l ∈ leftDom P ∧ z ∈ P ∧
      r ∈ rightDom P ∧ l < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < r ∧ x = (util l z r).val := by
  simp only [valsC, bind_val', pure_val', mapL_val, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨L, ⟨⟨l, z, r⟩, hc, rfl⟩, hx⟩
    rw [mem_tripleDom] at hc
    simp only [bind_val', ltBot, ltTop] at hx
    by_cases h1 : l < (z : WithBot ℝ) <;> by_cases h2 : (z : WithTop ℝ) < r <;>
      simp [h1, h2] at hx
    exact ⟨l, z, r, hc.1, hc.2.1, hc.2.2, h1, h2, hx⟩
  · rintro ⟨l, z, r, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨_, ⟨(l, z, r), (mem_tripleDom P _).2 ⟨h1, h2, h3⟩, rfl⟩, ?_⟩
    simp [ltBot, ltTop, h4, h5]

/-! ## Section 2 instantiation -/

lemma mem_vals5 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (x : ℝ) :
    x ∈ (vals5 Pc R (massOracle V.μ)).val ↔ x ∈ Vset V.μ (↑(PcR Pc) : Set ℝ) := by
  rw [vals5, mem_valsC, Vset_iff]
  simp only [utilC_val, mem_leftDom, mem_rightDom, mem_sortedPc, Finset.mem_coe]

lemma vals5_nonneg {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) :
    ∀ x ∈ (vals5 Pc R (massOracle V.μ)).val, 0 ≤ x := by
  intro x hx
  rw [mem_vals5, Vset_iff] at hx
  obtain ⟨l, z, r, -, -, -, hlz, hzr, rfl⟩ := hx
  exact utilTriple_nonneg V hlz hzr

lemma bestUC5_le {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (p : WithBot ℝ) (q : WithTop ℝ)
    (v : ℝ) (hv : 0 ≤ v) :
    (bestUC (sortedPc Pc) (utilC (queryF (massOracle V.μ)) R) p q).val ≤ v ↔
      BestUBound V.μ (↑(PcR Pc) : Set ℝ) p q v := by
  rw [bestUC_le]
  simp only [utilC_val, mem_sortedPc, hv, true_and]
  constructor
  · intro h z hz ⟨h1, h2⟩; exact h z hz h1 h2
  · intro h z hz h1 h2; exact h z hz ⟨h1, h2⟩

lemma cellC1'_val (ε : ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) :
    (cellC1' ε util bestU l s r mu md).val = true ↔ l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧
      md - ε ≤ mu ∧ (bestU l r).val - ε ≤ (util l s r).val ∧ mu ≤ (util l s r).val ∧
      (bestU l (s : WithTop ℝ)).val ≤ md ∧ (bestU (s : WithBot ℝ) r).val ≤ md := by
  simp [cellC1', ltBot, ltTop, le, sub, and_assoc]

lemma cellC1_val (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) :
    (cellC1 util bestU l s r mu md).val = true ↔ l < (s : WithBot ℝ) ∧ (s : WithTop ℝ) < r ∧
      md ≤ mu ∧ (bestU l r).val ≤ (util l s r).val ∧ mu ≤ (util l s r).val ∧
      (bestU l (s : WithTop ℝ)).val ≤ md ∧ (bestU (s : WithBot ℝ) r).val ≤ md := by
  simp [cellC1, ltBot, ltTop, le, and_assoc]

lemma spec5Eps_cell {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (W : List ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hmd : 0 ≤ md) :
    ((spec5Eps Pc R (massOracle V.μ) ε W).cell l s r mu md).val = true ↔
      CellSem V.μ (↑(PcR Pc) : Set ℝ) ε l s r mu md := by
  simp only [spec5Eps]
  rw [cellC1'_val, utilC_val]
  unfold CellSem
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (bestUC5_le V Pc _ _ md hmd).1 h6, (bestUC5_le V Pc _ _ md hmd).1 h7⟩
    exact (bestUC5_le V Pc _ _ _ (by linarith)).1 (by linarith)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (bestUC5_le V Pc _ _ md hmd).2 h6, (bestUC5_le V Pc _ _ md hmd).2 h7⟩
    have := (bestUC5_le V Pc l r _ (by linarith)).2 h4
    linarith

lemma spec5_cell {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ)
    (W : List ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hmd : 0 ≤ md) :
    ((spec5 Pc R (massOracle V.μ) W).cell l s r mu md).val = true ↔
      CellSem V.μ (↑(PcR Pc) : Set ℝ) 0 l s r mu md := by
  simp only [spec5]
  rw [cellC1_val, utilC_val]
  unfold CellSem
  simp only [sub_zero, add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    exact ⟨h1, h2, h3, (bestUC5_le V Pc _ _ _ hu).1 h4, h5, (bestUC5_le V Pc _ _ md hmd).1 h6,
      (bestUC5_le V Pc _ _ md hmd).1 h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have hu := utilTriple_nonneg V h1 h2
    exact ⟨h1, h2, h3, (bestUC5_le V Pc _ _ _ hu).2 h4, h5, (bestUC5_le V Pc _ _ md hmd).2 h6,
      (bestUC5_le V Pc _ _ md hmd).2 h7⟩

lemma linkC2'_iff (ε mu md mu' md' : ℝ) :
    linkC2' ε mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md) := by
  simp [linkC2']

lemma linkC2_iff (mu md mu' md' : ℝ) :
    linkC2 mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - 0 ≤ mu ∧ md' ≤ md) := by
  simp [linkC2]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

theorem lemma_4_core {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ)
    (hs : s ∈ PcR Pc)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5Eps Pc R (massOracle V.μ) ε m i l s r mu md = true ↔
      RHSPred V.μ (↑(PcR Pc) : Set ℝ) (↑(PcR Pc) : Set ℝ) ε (m - i) l s r mu md := by
  unfold table5Eps
  rw [table_eq _ m i hi him]
  apply core_Lsem V _ _ _ ε
  · intro x; simp [spec5Eps, mem_sortedPc]
  · exact vals5_nonneg V Pc
  · intro l s r mu md hmd; exact spec5Eps_cell V Pc ε hε _ l s r mu md hmd
  · intro mu md mu' md'; exact linkC2'_iff ε mu md mu' md'
  · exact hs
  · exact hrP
  · exact hls
  · exact (mem_vals5 V Pc mu).2 hmu
  · exact (mem_vals5 V Pc md).2 hmd

theorem lemma_3_core {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ)
    (hs : s ∈ PcR Pc)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5 Pc R (massOracle V.μ) m i l s r mu md = true ↔
      RHSPred V.μ (↑(PcR Pc) : Set ℝ) (↑(PcR Pc) : Set ℝ) 0 (m - i) l s r mu md := by
  unfold table5
  rw [table_eq _ m i hi him]
  apply core_Lsem V _ _ _ 0
  · intro x; simp [spec5, mem_sortedPc]
  · exact vals5_nonneg V Pc
  · intro l s r mu md hmd; exact spec5_cell V Pc _ l s r mu md hmd
  · intro mu md mu' md'; exact linkC2_iff mu md mu' md'
  · exact hs
  · exact hrP
  · exact hls
  · exact (mem_vals5 V Pc mu).2 hmu
  · exact (mem_vals5 V Pc md).2 hmd

/-- Lemma 4 as stated on the platform. -/
theorem lemma_4' {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (ε : ℝ) (hε : 0 ≤ ε) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5Eps Pc R (massOracle V.μ) ε m i l s r mu md = true ↔
      (md - ε ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t + ε)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by
  rw [lemma_4_core V Pc ε hε m i hi him l s r mu md hs hrP hls hmu hmd]
  rfl

theorem lemma_3' {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m i : ℕ) (hi : 1 ≤ i)
    (him : i ≤ m) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hl : l = ⊥ ↔ i = 1)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ PcR Pc) (hs : s ∈ PcR Pc) (hr : r = ⊤ ↔ i = m)
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ PcR Pc) (hls : l < (s : WithBot ℝ))
    (hsr : (s : WithTop ℝ) < r) (hmu : mu ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) (hmd : md ∈ Vset V.μ (↑(PcR Pc) : Set ℝ)) :
    table5 Pc R (massOracle V.μ) m i l s r mu md = true ↔
      (md ≤ mu ∧ ∃ T : Finset ℝ, (↑T : Set ℝ) ⊆ (↑(PcR Pc) : Set ℝ) ∧ T.card = m - i + 1 ∧
        T.min = (s : WithTop ℝ) ∧ rightNbr T s = r ∧
        (∀ t ∈ T, BestUBound V.μ (↑(PcR Pc) : Set ℝ) (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
          (utilSet V.μ (T ∪ botSet l) t)) ∧
        (∀ t ∈ T, mu ≤ utilSet V.μ (T ∪ botSet l) t) ∧
        (∀ z ∈ PcR Pc, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l →
          utilSet V.μ (insert z (T ∪ botSet l)) z ≤ md)) := by
  rw [lemma_3_core V Pc m i hi him l s r mu md hs hrP hls hmu hmd]
  unfold RHSPred
  simp only [sub_zero, add_zero, Finset.mem_coe]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma nbrs_erase_between (S : Finset ℝ) {x z : ℝ} (hx : x ∈ S)
    (h1 : leftNbr S x < (z : WithBot ℝ)) (h2 : (z : WithTop ℝ) < rightNbr S x) :
    leftNbr (S.erase x) z = leftNbr S x ∧ rightNbr (S.erase x) z = rightNbr S x := by
  constructor
  · apply leftNbr_eq_of
    · intro b hb hbz
      obtain ⟨hbx, hbS⟩ := Finset.mem_erase.1 hb
      rcases lt_or_gt_of_ne hbx with h | h
      · exact leftNbr_le S x hbS h
      · have := lt_of_lt_of_le h2 (rightNbr_le S x hbS h)
        exact absurd (WithTop.coe_lt_coe.1 this) (not_lt.2 hbz.le)
    · intro a ha
      obtain ⟨haS, hax⟩ := leftNbr_mem ha
      rw [ha] at h1
      exact ⟨Finset.mem_erase.2 ⟨hax.ne, haS⟩, WithBot.coe_lt_coe.1 h1⟩
  · apply rightNbr_eq_of
    · intro b hb hzb
      obtain ⟨hbx, hbS⟩ := Finset.mem_erase.1 hb
      rcases lt_or_gt_of_ne hbx with h | h
      · have := lt_of_le_of_lt (leftNbr_le S x hbS h) h1
        exact absurd (WithBot.coe_lt_coe.1 this) (not_lt.2 hzb.le)
      · exact rightNbr_le S x hbS h
    · intro a ha
      obtain ⟨haS, hxa⟩ := rightNbr_mem ha
      rw [ha] at h2
      exact ⟨Finset.mem_erase.2 ⟨hxa.ne', haS⟩, WithTop.coe_lt_coe.1 h2⟩

lemma leftNbr_erase_of_not_lt (S : Finset ℝ) {x z : ℝ} (h : ¬ x < z) :
    leftNbr (S.erase x) z = leftNbr S z := by
  unfold leftNbr; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hb⟩, hbz⟩; exact ⟨hb, hbz⟩
  · rintro ⟨hb, hbz⟩; exact ⟨⟨fun e => h (e ▸ hbz), hb⟩, hbz⟩

lemma rightNbr_erase_of_not_lt (S : Finset ℝ) {x z : ℝ} (h : ¬ z < x) :
    rightNbr (S.erase x) z = rightNbr S z := by
  unfold rightNbr; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨-, hb⟩, hbz⟩; exact ⟨hb, hbz⟩
  · rintro ⟨hb, hbz⟩; exact ⟨⟨fun e => h (e ▸ hbz), hb⟩, hbz⟩

lemma utilSet_erase_outside (μ : Measure ℝ) (S : Finset ℝ) {x z : ℝ} (hx : x ∈ S) (hz : z ∉ S)
    (h : ¬ (leftNbr S x < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < rightNbr S x)) :
    utilSet μ (insert z (S.erase x)) z = utilSet μ (insert z S) z := by
  rw [utilSet_insert_self, utilSet_insert_self]
  have hzx : z ≠ x := fun e => hz (e ▸ hx)
  rcases lt_or_gt_of_ne hzx with hlt | hgt
  · -- z < x: the left neighbour of x is a point `a ∈ S` with `z < a`
    have hzR : (z : WithTop ℝ) < rightNbr S x :=
      lt_trans (WithTop.coe_lt_coe.2 hlt) (lt_rightNbr S x)
    have hL : ¬ leftNbr S x < (z : WithBot ℝ) := fun h' => h ⟨h', hzR⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, leftNbr S x = (a : WithBot ℝ) := by
      cases hh : leftNbr S x using WithBot.recBotCoe with
      | bot => rw [hh] at hL; exact absurd (WithBot.bot_lt_coe z) hL
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨haS, hax⟩ := leftNbr_mem ha
    rw [ha] at hL
    have hza : z < a := lt_of_le_of_ne (WithBot.coe_le_coe.1 (not_lt.1 hL)) (fun e => hz (e ▸ haS))
    rw [leftNbr_erase_of_not_lt S (not_lt.2 hlt.le)]
    congr 1
    apply rightNbr_eq_of
    · intro b hb hzb; exact rightNbr_le S z (Finset.mem_of_mem_erase hb) hzb
    · intro c hc
      obtain ⟨hcS, hzc⟩ := rightNbr_mem hc
      have hca : c ≤ a := WithTop.coe_le_coe.1 (hc ▸ rightNbr_le S z haS hza)
      exact ⟨Finset.mem_erase.2 ⟨(lt_of_le_of_lt hca hax).ne, hcS⟩, hzc⟩
  · have hzL : leftNbr S x < (z : WithBot ℝ) :=
      lt_trans (leftNbr_lt S x) (WithBot.coe_lt_coe.2 hgt)
    have hR : ¬ (z : WithTop ℝ) < rightNbr S x := fun h' => h ⟨hzL, h'⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, rightNbr S x = (a : WithTop ℝ) := by
      cases hh : rightNbr S x using WithTop.recTopCoe with
      | top => rw [hh] at hR; exact absurd (WithTop.coe_lt_top z) hR
      | coe a => exact ⟨a, rfl⟩
    obtain ⟨haS, hxa⟩ := rightNbr_mem ha
    rw [ha] at hR
    have haz : a < z := lt_of_le_of_ne (WithTop.coe_le_coe.1 (not_lt.1 hR)) (fun e => hz (e ▸ haS))
    rw [rightNbr_erase_of_not_lt S (not_lt.2 hgt.le)]
    congr 1
    apply leftNbr_eq_of
    · intro b hb hbz; exact leftNbr_le S z (Finset.mem_of_mem_erase hb) hbz
    · intro c hc
      obtain ⟨hcS, hcz⟩ := leftNbr_mem hc
      have hac : a ≤ c := WithBot.coe_le_coe.1 (hc ▸ leftNbr_le S z haS haz)
      exact ⟨Finset.mem_erase.2 ⟨(lt_of_lt_of_le hxa hac).ne', hcS⟩, hcz⟩

/-- Lemma A: a witness of the final test is an `ϵ`-equilibrium. -/
theorem eps_of_RHS {R : ℝ} (V : VoterMeasure R) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) (h : RHSPred V.μ Q P ε k ⊥ s r mu md) :
    ∃ S : Finset ℝ, IsProfile P (k + 1) S ∧ IsEpsEq V.μ Q 0 ε S := by
  obtain ⟨h1, T, hTP, hcard, -, -, ha, hb, hc⟩ := h
  simp only [botSet_bot, Finset.union_empty] at ha hb hc
  refine ⟨T, ⟨hTP, hcard⟩, ?_⟩
  intro s0 hs0 s' hs'Q hs'T _
  by_cases hbtw : leftNbr T s0 < (s' : WithBot ℝ) ∧ (s' : WithTop ℝ) < rightNbr T s0
  · obtain ⟨e1, e2⟩ := nbrs_erase_between T hs0 hbtw.1 hbtw.2
    rw [utilSet_insert_self, e1, e2]
    have := ha s0 hs0 s' hs'Q hbtw
    linarith
  · rw [utilSet_erase_outside V.μ T hs0 hs'T hbtw]
    have := hc s' hs'Q bot_le hs'T
    have := hb s0 hs0
    linarith

lemma isPNE_iff_eps (μ : Measure ℝ) (Pc : Set ℝ) (S : Finset ℝ) :
    IsPNE μ Pc S ↔ IsEpsEq μ Pc 0 0 S := by
  unfold IsPNE IsEpsEq
  constructor
  · intro h s hs s' hs' hs'S _; have := h s hs s' hs' hs'S; linarith
  · intro h s hs s' hs' hs'S
    have := h s hs s' hs' hs'S (fun t _ _ => abs_nonneg _); linarith

/-- Lemma B: an `ϵ`-equilibrium yields a witness of the final test (finite candidate set). -/
theorem RHS_of_eps {R : ℝ} (V : VoterMeasure R) (P : Finset ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (S : Finset ℝ) (hSP : (↑S : Set ℝ) ⊆ ↑P) (hne : S.Nonempty)
    (h : IsEpsEq V.μ ↑P 0 ε S) :
    ∃ mu md, mu ∈ Vset V.μ ↑P ∧ md ∈ Vset V.μ ↑P ∧
      RHSPred V.μ ↑P ↑P ε (S.card - 1) ⊥ (S.min' hne) (rightNbr S (S.min' hne)) mu md := by
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image S (fun s => utilSet V.μ S s) hne
  set mu := utilSet V.μ S s1
  have hmuV : mu ∈ Vset V.μ ↑P := ⟨S, hSP, s1, hs1, rfl⟩
  -- deviations into `P \ S`
  have hdev : ∀ z ∈ P, z ∉ S → utilSet V.μ (insert z S) z ≤ mu + ε := by
    intro z hzP hzS
    have h1 := utilSet_insert_anti V (Finset.erase_subset s1 S) z
    have h2 := h s1 hs1 z hzP hzS (fun t _ _ => abs_nonneg _)
    linarith
  obtain ⟨md, hmdV, hmd1, hmd2⟩ : ∃ md, md ∈ Vset V.μ ↑P ∧ md - ε ≤ mu ∧
      ∀ z ∈ P, z ∉ S → utilSet V.μ (insert z S) z ≤ md := by
    by_cases hZ : (P.filter (· ∉ S)).Nonempty
    · obtain ⟨z0, hz0, hmax⟩ := Finset.exists_max_image _ (fun z => utilSet V.μ (insert z S) z) hZ
      rw [Finset.mem_filter] at hz0
      refine ⟨utilSet V.μ (insert z0 S) z0, ⟨insert z0 S, ?_, z0, Finset.mem_insert_self _ _, rfl⟩,
        by linarith [hdev z0 hz0.1 hz0.2], fun z hz hzS => hmax z (Finset.mem_filter.2 ⟨hz, hzS⟩)⟩
      intro x hx
      rw [Finset.coe_insert] at hx
      rcases hx with rfl | hx
      · exact hz0.1
      · exact hSP hx
    · refine ⟨mu, hmuV, by linarith, fun z hz hzS => absurd ⟨z, Finset.mem_filter.2 ⟨hz, hzS⟩⟩ hZ⟩
  refine ⟨mu, md, hmuV, hmdV, hmd1, S, hSP, by have := hne.card_pos; omega,
    (min_eq_coe_iff S _).2 ⟨S.min'_mem hne, fun b hb => S.min'_le b hb⟩, rfl, ?_, ?_, ?_⟩
  · simp only [botSet_bot, Finset.union_empty]
    intro t ht z hzP ⟨hz1, hz2⟩
    by_cases hzt : z = t
    · subst hzt; show utilSet V.μ S z ≤ _; linarith
    · have hzS : z ∉ S := by
        intro hzS
        rcases lt_or_gt_of_ne hzt with hh | hh
        · have := lt_of_le_of_lt (leftNbr_le S t hzS hh) hz1; exact lt_irrefl _ this
        · have := lt_of_lt_of_le hz2 (rightNbr_le S t hzS hh); exact lt_irrefl _ this
      have := h t ht z hzP hzS (fun t _ _ => abs_nonneg _)
      obtain ⟨e1, e2⟩ := nbrs_erase_between S ht hz1 hz2
      rw [utilSet_insert_self, e1, e2] at this
      linarith
  · simp only [botSet_bot, Finset.union_empty]
    intro t ht; exact hmin t ht
  · simp only [botSet_bot, Finset.union_empty]
    intro z hz _ hzS
    exact hmd2 z hz hzS

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma rightNbr_mem_rightDom (Pc : Finset ℕ) (S : Finset ℝ) (hS : (↑S : Set ℝ) ⊆ ↑(PcR Pc)) (s : ℝ) :
    rightNbr S s ∈ rightDom (sortedPc Pc) := by
  rw [mem_rightDom]
  intro a ha
  rw [mem_sortedPc]
  exact hS (rightNbr_mem ha).1

/-- Correctness part of Theorem 2. -/
theorem algorithm5Eps_val {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (algorithm5Eps Pc R (massOracle V.μ) ε m).val = true ↔
      ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S := by
  simp only [algorithm5Eps, bind_val']
  rw [finalTest_val _ m hm]
  set D := spec5Eps Pc R (massOracle V.μ) ε (vals5 Pc R (massOracle V.μ)).val
  have hcore := core_Lsem V D (↑(PcR Pc)) (↑(PcR Pc)) ε (by intro x; simp [D, spec5Eps, mem_sortedPc])
    (vals5_nonneg V Pc) (fun l s r mu md hmd => spec5Eps_cell V Pc ε hε _ l s r mu md hmd)
    (fun mu md mu' md' => linkC2'_iff ε mu md mu' md')
  constructor
  · rintro ⟨s1, hs1, s2, hs2, mu, hmu, md, hmd, hL⟩
    have hs1' : s1 ∈ (↑(PcR Pc) : Set ℝ) := by simpa [D, spec5Eps, mem_sortedPc] using hs1
    have hs2' : ∀ a : ℝ, s2 = (a : WithTop ℝ) → a ∈ (↑(PcR Pc) : Set ℝ) := by
      have := (mem_rightDom _ _).1 hs2
      intro a ha; simpa [D, spec5Eps, mem_sortedPc] using this a ha
    have := (hcore (m - 1) ⊥ s1 s2 mu md hs1' hs2' (WithBot.bot_lt_coe s1) hmu hmd).1 hL
    obtain ⟨S, hS1, hS2⟩ := eps_of_RHS V _ _ ε (m - 1) s1 s2 mu md this
    rw [Nat.sub_add_cancel hm] at hS1
    exact ⟨S, hS1, hS2⟩
  · rintro ⟨S, ⟨hSP, hcard⟩, hS⟩
    have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    obtain ⟨mu, md, hmu, hmd, hR⟩ := RHS_of_eps V (PcR Pc) ε hε S hSP hne hS
    rw [hcard] at hR
    have hmu' : mu ∈ D.vals := (mem_vals5 V Pc mu).2 hmu
    have hmd' : md ∈ D.vals := (mem_vals5 V Pc md).2 hmd
    have hs1 : S.min' hne ∈ (↑(PcR Pc) : Set ℝ) := hSP (S.min'_mem hne)
    have hs2 : ∀ a : ℝ, rightNbr S (S.min' hne) = (a : WithTop ℝ) → a ∈ (↑(PcR Pc) : Set ℝ) :=
      fun a ha => hSP (rightNbr_mem ha).1
    refine ⟨S.min' hne, ?_, rightNbr S (S.min' hne), rightNbr_mem_rightDom Pc S hSP _, mu, hmu', md,
      hmd', (hcore (m - 1) ⊥ _ _ mu md hs1 hs2 (WithBot.bot_lt_coe _) hmu' hmd').2 hR⟩
    simpa [D, spec5Eps, mem_sortedPc] using hs1

/-- Correctness part of Theorem 1. -/
theorem algorithm5_val {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ) (hm : 1 ≤ m) :
    (algorithm5 Pc R (massOracle V.μ) m).val = true ↔
      ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsPNE V.μ (↑(PcR Pc) : Set ℝ) S := by
  simp only [algorithm5, bind_val']
  rw [finalTest_val _ m hm]
  set D := spec5 Pc R (massOracle V.μ) (vals5 Pc R (massOracle V.μ)).val
  have hcore := core_Lsem V D (↑(PcR Pc)) (↑(PcR Pc)) 0 (by intro x; simp [D, spec5, mem_sortedPc])
    (vals5_nonneg V Pc) (fun l s r mu md hmd => spec5_cell V Pc _ l s r mu md hmd)
    (fun mu md mu' md' => linkC2_iff mu md mu' md')
  simp only [isPNE_iff_eps]
  constructor
  · rintro ⟨s1, hs1, s2, hs2, mu, hmu, md, hmd, hL⟩
    have hs1' : s1 ∈ (↑(PcR Pc) : Set ℝ) := by simpa [D, spec5, mem_sortedPc] using hs1
    have hs2' : ∀ a : ℝ, s2 = (a : WithTop ℝ) → a ∈ (↑(PcR Pc) : Set ℝ) := by
      have := (mem_rightDom _ _).1 hs2
      intro a ha; simpa [D, spec5, mem_sortedPc] using this a ha
    have := (hcore (m - 1) ⊥ s1 s2 mu md hs1' hs2' (WithBot.bot_lt_coe s1) hmu hmd).1 hL
    obtain ⟨S, hS1, hS2⟩ := eps_of_RHS V _ _ 0 (m - 1) s1 s2 mu md this
    rw [Nat.sub_add_cancel hm] at hS1
    exact ⟨S, hS1, hS2⟩
  · rintro ⟨S, ⟨hSP, hcard⟩, hS⟩
    have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    obtain ⟨mu, md, hmu, hmd, hR⟩ := RHS_of_eps V (PcR Pc) 0 le_rfl S hSP hne hS
    rw [hcard] at hR
    have hmu' : mu ∈ D.vals := (mem_vals5 V Pc mu).2 hmu
    have hmd' : md ∈ D.vals := (mem_vals5 V Pc md).2 hmd
    have hs1 : S.min' hne ∈ (↑(PcR Pc) : Set ℝ) := hSP (S.min'_mem hne)
    have hs2 : ∀ a : ℝ, rightNbr S (S.min' hne) = (a : WithTop ℝ) → a ∈ (↑(PcR Pc) : Set ℝ) :=
      fun a ha => hSP (rightNbr_mem ha).1
    refine ⟨S.min' hne, ?_, rightNbr S (S.min' hne), rightNbr_mem_rightDom Pc S hSP _, mu, hmu', md,
      hmd', (hcore (m - 1) ⊥ _ _ mu md hs1 hs2 (WithBot.bot_lt_coe _) hmu' hmd').2 hR⟩
    simpa [D, spec5, mem_sortedPc] using hs1

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace Counted

lemma existsL_cost {α : Type} (l : List α) (p : α → Counted Bool) (B : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ B) : (existsL l p).cost ≤ l.length * B := by
  induction l with
  | nil => simp [existsL]
  | cons a l ih =>
    simp only [existsL, bind_cost', pure_cost', bind_val', List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma findL_cost {α : Type} (l : List α) (p : α → Counted Bool) (B : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ B) : (findL l p).cost ≤ l.length * B := by
  induction l with
  | nil => simp [findL]
  | cons a l ih =>
    simp only [findL, bind_cost', pure_cost', bind_val', List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma mapL_cost {α β : Type} (l : List α) (f : α → Counted β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).cost ≤ B) : (mapL l f).cost ≤ l.length * B := by
  induction l with
  | nil => simp [mapL]
  | cons a l ih =>
    simp only [mapL, bind_cost', pure_cost', bind_val', List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma maxL_cost {α : Type} (init : ℝ) (l : List α) (f : α → Counted ℝ) (B : ℕ)
    (h : ∀ a ∈ l, (f a).cost ≤ B) : (maxL init l f).cost ≤ l.length * (B + 1) := by
  induction l with
  | nil => simp [maxL]
  | cons a l ih =>
    simp only [maxL, bind_cost', pure_cost', bind_val', List.length_cons, le]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma tabulate_cost {ι β : Type} (dom : List ι) (f : ι → Counted β) (B : ℕ)
    (h : ∀ a ∈ dom, (f a).cost ≤ B) : (tabulate dom f).cost ≤ dom.length * B := by
  unfold tabulate
  simp only
  induction dom with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

end Counted

lemma utilC_cost (F : ℝ → ℝ → ℝ) (R : ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (utilC (queryF F) R l z r).cost ≤ 11 := by
  rcases l with _ | a <;> rcases r with _ | b <;>
    simp [utilC, botElim, topElim, Option.elim, queryF, query, add, div, sub]

lemma bestUC_cost (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) (B : ℕ)
    (hu : ∀ l z r, (util l z r).cost ≤ B) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestUC P util p q).cost ≤ P.length * (B + 3) := by
  unfold bestUC
  have := maxL_cost 0 P (fun z => do
    let a ← ltBot p z
    let b ← ltTop z q
    if a && b then util p z q else pure 0) (B + 2) (by
      intro z _
      simp only [bind_cost', bind_val', ltBot, ltTop]
      split_ifs
      · have := hu p z q; omega
      · simp)
  simpa using this

lemma cellC1_cost (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (Bu Bb : ℕ)
    (hu : ∀ l z r, (util l z r).cost ≤ Bu) (hb : ∀ p q, (bestU p q).cost ≤ Bb)
    (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    (cellC1 util bestU l s r mu md).cost ≤ 7 + Bu + 3 * Bb := by
  simp only [cellC1, bind_cost', bind_val', pure_cost', ltBot, ltTop, le]
  have := hu l s r; have := hb l r; have := hb l s; have := hb s r
  omega

lemma cellC1'_cost (ε : ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (Bu Bb : ℕ)
    (hu : ∀ l z r, (util l z r).cost ≤ Bu) (hb : ∀ p q, (bestU p q).cost ≤ Bb)
    (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    (cellC1' ε util bestU l s r mu md).cost ≤ 9 + Bu + 3 * Bb := by
  simp only [cellC1', bind_cost', bind_val', pure_cost', ltBot, ltTop, le, sub]
  have := hu l s r; have := hb l r; have := hb l s; have := hb s r
  omega

lemma valsC_cost (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) (B : ℕ)
    (hu : ∀ l z r, (util l z r).cost ≤ B) :
    (valsC P util).cost ≤ (tripleDom P).length * (B + 2) := by
  unfold valsC
  simp only [bind_cost', pure_cost', add_zero]
  apply mapL_cost
  intro c _
  simp only [bind_cost', bind_val', ltBot, ltTop]
  split_ifs
  · simp only [bind_cost', pure_cost']; have := hu c.1 c.2.1 c.2.2; omega
  · simp

lemma flatten_length_le {α β : Type} (l : List α) (g : α → List β) (h : ∀ a ∈ l, (g a).length ≤ 1) :
    (l.map g).flatten.length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

lemma valsC_length (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) :
    (valsC P util).val.length ≤ (tripleDom P).length := by
  unfold valsC
  simp only [bind_val', pure_val', mapL_val]
  apply flatten_length_le
  intro c _
  simp only [bind_val', ltBot, ltTop]
  by_cases h1 : c.1 < (c.2.1 : WithBot ℝ) <;> by_cases h2 : (c.2.1 : WithTop ℝ) < c.2.2 <;>
    simp [h1, h2]

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma leftDom_length (P : List ℝ) : (leftDom P).length = P.length + 1 := by simp [leftDom]
lemma rightDom_length (P : List ℝ) : (rightDom P).length = P.length + 1 := by simp [rightDom]

lemma tripleDom_length (P : List ℝ) :
    (tripleDom P).length ≤ (P.length + 1) * (P.length * (P.length + 1)) := by
  unfold tripleDom
  refine le_trans (length_flatMap_le _ _ (P.length * (P.length + 1)) ?_) (by rw [leftDom_length])
  intro l _
  refine length_flatMap_le _ _ (P.length + 1) ?_
  intro z _
  simp [rightDom_length]

lemma cellDom_length (P V : List ℝ) :
    (cellDom P V).length ≤ (P.length + 1) * (P.length * ((P.length + 1) * (V.length * V.length))) := by
  unfold cellDom
  refine le_trans (length_flatMap_le _ _ (P.length * ((P.length + 1) * (V.length * V.length))) ?_)
    (by rw [leftDom_length])
  intro l _
  refine length_flatMap_le _ _ _ ?_
  intro s _
  refine le_trans (length_flatMap_le _ _ (V.length * V.length) ?_) (by rw [rightDom_length])
  intro r _
  refine length_flatMap_le _ _ _ ?_
  intro mu _
  simp

lemma startDom_length (D : DPSpec) :
    (startDom D).length ≤ D.pos.length * ((D.pos.length + 1) * (D.vals.length * D.vals.length)) := by
  unfold startDom
  refine length_flatMap_le _ _ _ ?_
  intro s1 _
  refine le_trans (length_flatMap_le _ _ (D.vals.length * D.vals.length) ?_) (by rw [rightDom_length])
  intro s2 _
  refine length_flatMap_le _ _ _ ?_
  intro mu _
  simp

lemma nextDom_length (D : DPSpec) (last : Bool) : (nextDom D last).length ≤ D.pos.length + 1 := by
  cases last <;> simp [nextDom]

lemma stepCell_cost (D : DPSpec) (last : Bool) (nxt : Layer) (B : ℕ)
    (hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ B) (l : WithBot ℝ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) :
    (stepCell D last nxt l s r mu md).cost ≤
      B + (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5)) := by
  simp only [stepCell, bind_cost', pure_cost', add_zero]
  have h1 := hcell l s r mu md
  have h2 : (topElim r (pure false) (fun r' =>
      existsL (nextDom D last) fun t => existsL D.vals fun mu' => existsL D.vals fun md' => do
        let g ← ltTop r' t
        charge 3
        let v ← lookupLayer nxt (s : WithBot ℝ) r' t mu' md'
        pure (g && D.link mu md mu' md' && v))).cost ≤
      (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5)) := by
    rcases r with _ | r'
    · exact Nat.zero_le _
    · simp only [topElim, Option.elim]
      calc _ ≤ (nextDom D last).length * (D.vals.length * (D.vals.length * 5)) := by
            apply existsL_cost; intro t _
            apply existsL_cost; intro mu' _
            apply existsL_cost; intro md' _
            simp [ltTop, charge, lookupLayer]
        _ ≤ _ := Nat.mul_le_mul_right _ (nextDom_length D last)
  omega

lemma baseCell_cost (D : DPSpec) (B : ℕ)
    (hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ B) (l : WithBot ℝ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) : (baseCell D l s r mu md).cost ≤ B + 1 := by
  simp only [baseCell, bind_cost', pure_cost', charge]
  have := hcell l s r mu md
  omega

lemma tables_cost (D : DPSpec) (m : ℕ) (B : ℕ)
    (hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ B) : ∀ t,
    (tables D m t).cost ≤ (t + 1) * ((cellDom D.pos D.vals).length *
      (B + 1 + (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5))))
  | 0 => by
    simp only [tables, bind_cost', pure_cost', add_zero, zero_add, one_mul]
    apply tabulate_cost
    intro c _
    have := baseCell_cost D B hcell c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
    omega
  | t + 1 => by
    simp only [tables, bind_cost', pure_cost', add_zero]
    have ih := tables_cost D m B hcell t
    have h2 := tabulate_cost (cellDom D.pos D.vals)
      (fun c => stepCell D (decide (t = 0)) ((tables D m t).val t) c.1 c.2.1 c.2.2.1 c.2.2.2.1
        c.2.2.2.2) (B + 1 + (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5))) (by
        intro c _
        have := stepCell_cost D (decide (t = 0)) ((tables D m t).val t) B hcell c.1 c.2.1 c.2.2.1
          c.2.2.2.1 c.2.2.2.2
        omega)
    rw [add_mul, one_mul]
    omega

lemma finalTest_cost (D : DPSpec) (m : ℕ) (hm : 1 ≤ m) (B : ℕ)
    (hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ B) :
    (finalTest D m).cost ≤ m * ((cellDom D.pos D.vals).length *
      (B + 1 + (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5)))) +
      (startDom D).length := by
  simp only [finalTest, bind_cost']
  have h1 := tables_cost D m B hcell (m - 1)
  have h2 := existsL_cost (startDom D) (fun c => lookupLayer ((tables D m (m - 1)).val (m - 1)) ⊥ c.1
    c.2.1 c.2.2.1 c.2.2.2) 1 (by intro c _; simp [lookupLayer])
  have : m - 1 + 1 = m := by omega
  rw [this] at h1
  simp only [mul_one] at h2
  omega

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma sortedPc_length (Pc : Finset ℕ) : (sortedPc Pc).length = Pc.card := by
  simp [sortedPc]

/-- The generic polynomial bound for Algorithm 5 runs with a cell of cost `≤ 30 + 42 n`. -/
lemma alg5_cost_bound (n m W B Tc S0 c0 N : ℕ) (hN : N = m + n + 1) (hm : 1 ≤ m)
    (hW : W ≤ (n + 1) * (n * (n + 1))) (hB : B ≤ 29 + 42 * n)
    (hTc : Tc ≤ (n + 1) * (n * ((n + 1) * (W * W))))
    (hS0 : S0 ≤ n * ((n + 1) * (W * W))) (hc0 : c0 ≤ (n + 1) * (n * (n + 1)) * 13) :
    c0 + (m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) + S0) ≤ 100 * N ^ 17 := by
  have h1 : 1 ≤ N := by omega
  have hn : n + 1 ≤ N := by omega
  have hn' : n ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hW' : W ≤ N ^ 3 := by
    calc W ≤ (n + 1) * (n * (n + 1)) := hW
      _ ≤ N * (N * N) := by gcongr
      _ = N ^ 3 := by ring
  have hWW : W * W ≤ N ^ 6 := by
    calc W * W ≤ N ^ 3 * N ^ 3 := Nat.mul_le_mul hW' hW'
      _ = N ^ 6 := by ring
  have hTc' : Tc ≤ N ^ 9 := by
    calc Tc ≤ (n + 1) * (n * ((n + 1) * (W * W))) := hTc
      _ ≤ N * (N * (N * N ^ 6)) := by gcongr
      _ = N ^ 9 := by ring
  have hpow : ∀ i j : ℕ, i ≤ j → N ^ i ≤ N ^ j := fun i j hij => Nat.pow_le_pow_right h1 hij
  have hinner : B + 1 + (n + 1) * (W * (W * 5)) ≤ 77 * N ^ 7 := by
    have e1 : (n + 1) * (W * (W * 5)) ≤ 5 * N ^ 7 := by
      calc (n + 1) * (W * (W * 5)) = 5 * ((n + 1) * (W * W)) := by ring
        _ ≤ 5 * (N * N ^ 6) := by gcongr
        _ = 5 * N ^ 7 := by ring
    have e2 : n ≤ N ^ 7 := le_trans hn' (by simpa using hpow 1 7 (by norm_num))
    have e3 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ h1
    omega
  have hmain : m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) ≤ 77 * N ^ 17 := by
    calc m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) ≤ N * (N ^ 9 * (77 * N ^ 7)) := by gcongr
      _ = 77 * N ^ 17 := by ring
  have hS0' : S0 ≤ N ^ 17 := by
    calc S0 ≤ n * ((n + 1) * (W * W)) := hS0
      _ ≤ N * (N * N ^ 6) := by gcongr
      _ = N ^ 8 := by ring
      _ ≤ N ^ 17 := hpow 8 17 (by norm_num)
  have hc0' : c0 ≤ 13 * N ^ 17 := by
    calc c0 ≤ (n + 1) * (n * (n + 1)) * 13 := hc0
      _ ≤ N * (N * N) * 13 := by gcongr
      _ = 13 * N ^ 3 := by ring
      _ ≤ 13 * N ^ 17 := Nat.mul_le_mul_left 13 (hpow 3 17 (by norm_num))
  omega

lemma vals5_cost (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) :
    (vals5 Pc R F).cost ≤ (Pc.card + 1) * (Pc.card * (Pc.card + 1)) * 13 := by
  have := valsC_cost (sortedPc Pc) (utilC (queryF F) R) 11 (fun l z r => utilC_cost F R l z r)
  have h2 := tripleDom_length (sortedPc Pc)
  rw [sortedPc_length] at h2
  unfold vals5
  calc _ ≤ _ := this
    _ ≤ (Pc.card + 1) * (Pc.card * (Pc.card + 1)) * 13 := Nat.mul_le_mul h2 (by norm_num)

lemma vals5_length (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) :
    (vals5 Pc R F).val.length ≤ (Pc.card + 1) * (Pc.card * (Pc.card + 1)) := by
  have := valsC_length (sortedPc Pc) (utilC (queryF F) R)
  have h2 := tripleDom_length (sortedPc Pc)
  rw [sortedPc_length] at h2
  exact le_trans this h2

lemma bestUC5_cost (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestUC (sortedPc Pc) (utilC (queryF F) R) p q).cost ≤ Pc.card * 14 := by
  have := bestUC_cost (sortedPc Pc) (utilC (queryF F) R) 11 (fun l z r => utilC_cost F R l z r) p q
  rwa [sortedPc_length] at this

theorem algorithm5_cost (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (algorithm5 Pc R F m).cost ≤ 100 * (m + Pc.card + 1) ^ 17 := by
  simp only [algorithm5, bind_cost']
  set V := (vals5 Pc R F).val
  set D := spec5 Pc R F V
  have hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ 29 + 42 * Pc.card := by
    intro l s r mu md
    have := cellC1_cost (utilC (queryF F) R) (bestUC (sortedPc Pc) (utilC (queryF F) R)) 11
      (Pc.card * 14) (fun l z r => utilC_cost F R l z r) (fun p q => bestUC5_cost Pc R F p q)
      l s r mu md
    show (cellC1 _ _ l s r mu md).cost ≤ _
    omega
  have h1 := finalTest_cost D m hm _ hcell
  have hpos : D.pos.length = Pc.card := sortedPc_length Pc
  have hvals : D.vals.length ≤ (Pc.card + 1) * (Pc.card * (Pc.card + 1)) := vals5_length Pc R F
  have hTc := cellDom_length D.pos D.vals
  have hS0 := startDom_length D
  rw [hpos] at hTc hS0 h1
  exact le_trans (Nat.add_le_add_left h1 _) (alg5_cost_bound Pc.card m D.vals.length _ _ _ _ _ rfl hm
    hvals le_rfl hTc hS0 (vals5_cost Pc R F))

theorem algorithm5Eps_cost (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (ε : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    (algorithm5Eps Pc R F ε m).cost ≤ 100 * (m + Pc.card + 1) ^ 17 := by
  simp only [algorithm5Eps, bind_cost']
  set V := (vals5 Pc R F).val
  set D := spec5Eps Pc R F ε V
  have hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ 29 + 42 * Pc.card := by
    intro l s r mu md
    have := cellC1'_cost ε (utilC (queryF F) R) (bestUC (sortedPc Pc) (utilC (queryF F) R)) 11
      (Pc.card * 14) (fun l z r => utilC_cost F R l z r) (fun p q => bestUC5_cost Pc R F p q)
      l s r mu md
    show (cellC1' _ _ _ l s r mu md).cost ≤ _
    omega
  have h1 := finalTest_cost D m hm _ hcell
  have hpos : D.pos.length = Pc.card := sortedPc_length Pc
  have hvals : D.vals.length ≤ (Pc.card + 1) * (Pc.card * (Pc.card + 1)) := vals5_length Pc R F
  have hTc := cellDom_length D.pos D.vals
  have hS0 := startDom_length D
  rw [hpos] at hTc hS0 h1
  exact le_trans (Nat.add_le_add_left h1 _) (alg5_cost_bound Pc.card m D.vals.length _ _ _ _ _ rfl hm
    hvals le_rfl hTc hS0 (vals5_cost Pc R F))

theorem theorem_1' : ∃ C : ℝ, ∃ k : ℕ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ m →
      ((algorithm5 Pc R (massOracle V.μ) m).val = true ↔
        ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsPNE V.μ (↑(PcR Pc) : Set ℝ) S) ∧
      ((algorithm5 Pc R (massOracle V.μ) m).cost : ℝ) ≤ C * ((m : ℝ) + Pc.card + 1) ^ k := by
  refine ⟨100, 17, fun {R} V Pc m hm => ⟨algorithm5_val V Pc m hm, ?_⟩⟩
  have := algorithm5_cost Pc R (massOracle V.μ) m hm
  exact_mod_cast this

theorem theorem_2' : ∃ C : ℝ, ∃ k : ℕ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ m → ∀ ε : ℝ, 0 ≤ ε →
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).val = true ↔
        ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S) ∧
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).cost : ℝ) ≤ C * ((m : ℝ) + Pc.card + 1) ^ k := by
  refine ⟨100, 17, fun {R} V Pc m hm ε hε => ⟨algorithm5Eps_val V Pc m hm ε hε, ?_⟩⟩
  have := algorithm5Eps_cost Pc R (massOracle V.μ) ε m hm
  exact_mod_cast this

end HotellingEq


namespace HotellingEq

open MeasureTheory Counted

/-- Correctness of Algorithm 5, the backward direction through Lemma 3. -/
theorem algorithm5Eps_val_L4 {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (algorithm5Eps Pc R (massOracle V.μ) ε m).val = true ↔
      ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S := by
  constructor
  · exact (algorithm5Eps_val V Pc m hm ε hε).1
  · rintro ⟨S, ⟨hSP, hcard⟩, hS⟩
    simp only [algorithm5Eps, bind_val']
    rw [finalTest_val _ m hm]
    have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    obtain ⟨mu, md, hmu, hmd, hR⟩ := RHS_of_eps V (PcR Pc) ε hε S hSP hne hS
    rw [hcard] at hR
    have hs1 : S.min' hne ∈ PcR Pc := hSP (S.min'_mem hne)
    have hs2 : ∀ a : ℝ, rightNbr S (S.min' hne) = (a : WithTop ℝ) → a ∈ PcR Pc :=
      fun a ha => hSP (rightNbr_mem ha).1
    have hr : rightNbr S (S.min' hne) = ⊤ ↔ 1 = m := by
      rw [rightNbr_top_iff]
      constructor
      · intro h
        have : S ⊆ {S.min' hne} := by
          intro b hb
          rw [Finset.mem_singleton]
          exact le_antisymm (h b hb) (S.min'_le b hb)
        have := Finset.card_le_card this
        rw [hcard] at this; simp at this; omega
      · intro h b hb
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard.trans h.symm)
        have h1 : S.min' hne = a := Finset.mem_singleton.1 (by rw [← ha]; exact S.min'_mem hne)
        have hb' : b = a := Finset.mem_singleton.1 (by rw [← ha]; exact hb)
        rw [hb', h1]
    have hsr : ((S.min' hne : ℝ) : WithTop ℝ) < rightNbr S (S.min' hne) := lt_rightNbr S _
    have key := (lemma_4 V Pc ε hε m 1 le_rfl hm ⊥ (S.min' hne) (rightNbr S (S.min' hne)) mu md
      (by simp) (by intro a ha; exact absurd ha (by simp)) hs1 hr hs2 (WithBot.bot_lt_coe _) hsr
      hmu hmd).2 (by
        unfold RHSPred at hR
        simp only [Finset.mem_coe] at hR
        exact hR)
    unfold table5Eps at key
    rw [table_eq _ m 1 le_rfl hm] at key
    refine ⟨S.min' hne, (mem_sortedPc Pc _).2 hs1, rightNbr S (S.min' hne),
      rightNbr_mem_rightDom Pc S hSP _, mu, (mem_vals5 V Pc mu).2 hmu, md, (mem_vals5 V Pc md).2 hmd,
      key⟩

end HotellingEq

open HotellingEq in
theorem solution : ∃ C : ℝ, ∃ k : ℕ, ∀ {R : ℝ} (V : VoterMeasure R) (Pc : Finset ℕ) (m : ℕ),
    1 ≤ m → ∀ ε : ℝ, 0 ≤ ε →
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).val = true ↔
        ∃ S : Finset ℝ, IsProfile (↑(PcR Pc) : Set ℝ) m S ∧ IsEpsEq V.μ (↑(PcR Pc) : Set ℝ) 0 ε S) ∧
      ((algorithm5Eps Pc R (massOracle V.μ) ε m).cost : ℝ) ≤ C * ((m : ℝ) + Pc.card + 1) ^ k := by
  refine ⟨100, 17, fun {R} V Pc m hm ε hε => ⟨algorithm5Eps_val_L4 V Pc m hm ε hε, ?_⟩⟩
  have := algorithm5Eps_cost Pc R (massOracle V.μ) ε m hm
  exact_mod_cast this
