-- Prove2me | solution 1 for HotellingEq.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:56:54.042494+00:00
-- url     : https://prove2.me/submissions/9b5f7321-3403-41ab-a955-8012af30d244

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5
import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance
import Definitions.hex_89.hex_a6.Def_HotellingEq_decideSec3
import Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4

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


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

namespace IntInstance

lemma μ_apply (I : IntInstance) (A : Set ℝ) :
    I.μ A = ∑ p ∈ I.Pv, (I.F p : ENNReal) * A.indicator 1 ((p : ℕ) : ℝ) := by
  simp only [IntInstance.μ, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply,
    smul_eq_mul]

lemma mass_eq (I : IntInstance) (A : Set ℝ) :
    massOf I.μ A = ∑ p ∈ I.Pv, (I.F p : ℝ) * (if ((p : ℕ) : ℝ) ∈ A then 1 else 0) := by
  unfold massOf
  rw [μ_apply, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : ((p : ℕ) : ℝ) ∈ A <;> simp [h]
  · intro p _
    by_cases h : ((p : ℕ) : ℝ) ∈ A <;> simp [h]

/-- The integer-voter instance as a voter measure on `[0, R]`. -/
def toVM (I : IntInstance) : VoterMeasure (I.R : ℝ) where
  μ := I.μ
  isFinite := by
    constructor
    rw [μ_apply]
    apply ENNReal.sum_lt_top.2
    intro p _
    apply ENNReal.mul_lt_top (by simp)
    by_cases h : ((p : ℕ) : ℝ) ∈ (Set.univ : Set ℝ) <;> simp [h]
  concentrated := by
    rw [μ_apply]
    apply Finset.sum_eq_zero
    intro p hp
    have : ((p : ℕ) : ℝ) ∉ (Set.Icc (0 : ℝ) I.R)ᶜ := by
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_not]
      exact ⟨by positivity, by exact_mod_cast I.Pv_le p hp⟩
    simp [this]
  R_pos := by have := I.R_pos; exact_mod_cast this

@[simp] lemma toVM_μ (I : IntInstance) : I.toVM.μ = I.μ := rfl

end IntInstance

/-- The weight of a voter at `x` in the region of `z` with neighbours `l`, `r`. -/
def wt (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) (x : ℝ) : ℝ :=
  (if x ∈ region (lowerBd l z) (upperBd z r) then 1 else 0) -
    (if lowerBd l z = (x : WithBot ℝ) then 1 / 2 else 0) -
    (if upperBd z r = (x : WithTop ℝ) then 1 / 2 else 0)

lemma utilTriple_int (I : IntInstance) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    utilTriple I.μ l z r = ∑ p ∈ I.Pv, (I.F p : ℝ) * wt l z r ((p : ℕ) : ℝ) := by
  unfold utilTriple wt
  have hA : atomBot I.μ (lowerBd l z) = ∑ p ∈ I.Pv, (I.F p : ℝ) *
      (if lowerBd l z = (((p : ℕ) : ℝ) : WithBot ℝ) then 1 else 0) := by
    cases h : lowerBd l z using WithBot.recBotCoe with
    | bot => simp only [atomBot, botElim, WithBot.bot_ne_coe, if_false, mul_zero,
        Finset.sum_const_zero]; rfl
    | coe a =>
      show massOf I.μ {a} = _
      rw [I.mass_eq]
      apply Finset.sum_congr rfl
      intro p _
      simp [eq_comm]
  have hB : atomTop I.μ (upperBd z r) = ∑ p ∈ I.Pv, (I.F p : ℝ) *
      (if upperBd z r = (((p : ℕ) : ℝ) : WithTop ℝ) then 1 else 0) := by
    cases h : upperBd z r using WithTop.recTopCoe with
    | top => simp only [atomTop, topElim, WithTop.top_ne_coe, if_false, mul_zero,
        Finset.sum_const_zero]; rfl
    | coe a =>
      show massOf I.μ {a} = _
      rw [I.mass_eq]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hh : a = ((p : ℕ) : ℝ)
      · subst hh; simp
      · rw [if_neg (fun e => hh e.symm), if_neg]
        intro e; exact hh (by exact_mod_cast e)
  rw [I.mass_eq, hA, hB, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> ring

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

/-! ## Reflection-equivariant maps of the line -/

/-- Distance-type coordinate: the fractional part, measured from the nearest even integer below
(`⌊x⌋` even) or from the odd integer above. -/
def dEven (x : ℝ) : ℝ := if Even ⌊x⌋ then Int.fract x else 1 - Int.fract x

/-- The map `Φ_h`: on `[n, n+1)` with `n` even, `n + t ↦ n + h t`; with `n` odd,
`n + t ↦ n + 1 - h (1 - t)`. -/
def PhiMap (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if Even ⌊x⌋ then ⌊x⌋ + h (Int.fract x) else ⌊x⌋ + 1 - h (1 - Int.fract x)

structure GoodH (h : ℝ → ℝ) : Prop where
  mono : StrictMonoOn h (Set.Icc 0 1)
  zero : h 0 = 0
  one : h 1 = 1

lemma floor_refl (p : ℤ) (x : ℝ) (hx : Int.fract x ≠ 0) :
    ⌊2 * (p : ℝ) - x⌋ = 2 * p - ⌊x⌋ - 1 ∧ Int.fract (2 * (p : ℝ) - x) = 1 - Int.fract x := by
  have h0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) (Ne.symm hx)
  have h1 := Int.fract_lt_one x
  have hxx := Int.floor_add_fract x
  have hfl : ⌊2 * (p : ℝ) - x⌋ = 2 * p - ⌊x⌋ - 1 := by
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨hfl, ?_⟩
  rw [← Int.self_sub_floor, hfl]; push_cast; linarith

namespace GoodH

variable {h : ℝ → ℝ} (H : GoodH h)
include H

lemma nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ h t := by
  rcases ht.1.eq_or_lt with e | e
  · subst e; rw [H.zero]
  · rw [← H.zero]; exact (H.mono ⟨le_rfl, zero_le_one⟩ ht e).le

lemma pos {t : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) 1) : 0 < h t := by
  rw [← H.zero]; exact H.mono ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2⟩ ht.1

lemma lt_one {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) : h t < 1 := by
  rw [← H.one]; exact H.mono ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2

lemma le_one {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : h t ≤ 1 := by
  rcases ht.2.eq_or_lt with e | e
  · subst e; rw [H.one]
  · exact (H.lt_one ⟨ht.1, e⟩).le

/-- `Φ_h(x)` lies in `[⌊x⌋, ⌊x⌋ + 1)` and equals `⌊x⌋` iff `x` is an integer. -/
lemma phi_floor (x : ℝ) : (⌊x⌋ : ℝ) ≤ PhiMap h x ∧ PhiMap h x < ⌊x⌋ + 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold PhiMap
  split_ifs
  · exact ⟨by linarith [H.nonneg ⟨h0, h1.le⟩], by linarith [H.lt_one ⟨h0, h1⟩]⟩
  · have a1 := H.le_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
    have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
    exact ⟨by linarith, by linarith⟩

lemma phi_strictMono : StrictMono (PhiMap h) := by
  intro x y hxy
  rcases (Int.floor_mono hxy.le).lt_or_eq with hlt | heq
  · have h1 := (H.phi_floor x).2
    have h2 := (H.phi_floor y).1
    have : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast hlt
    linarith
  · have hf : Int.fract x < Int.fract y := by
      unfold Int.fract; rw [heq]; linarith
    have h0x := Int.fract_nonneg x
    have h1y := Int.fract_lt_one y
    unfold PhiMap
    rw [heq]
    split_ifs
    · have := H.mono ⟨h0x, by linarith⟩ ⟨by linarith, h1y.le⟩ hf
      linarith
    · have := H.mono (a := 1 - Int.fract y) (b := 1 - Int.fract x) ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
      linarith

lemma phi_int (n : ℤ) : PhiMap h n = n := by
  unfold PhiMap
  simp only [Int.floor_intCast, Int.fract_intCast, sub_zero]
  split_ifs
  · rw [H.zero]; ring
  · rw [H.one]; ring

lemma phi_refl (p : ℤ) (x : ℝ) : PhiMap h (2 * (p : ℝ) - x) = 2 * p - PhiMap h x := by
  by_cases hx : Int.fract x = 0
  · have hxint : x = (⌊x⌋ : ℝ) := by
      have := Int.floor_add_fract x; rw [hx, add_zero] at this; exact this.symm
    rw [hxint]
    have : 2 * (p : ℝ) - (⌊x⌋ : ℝ) = ((2 * p - ⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [this, H.phi_int, H.phi_int]; push_cast; ring
  · obtain ⟨hfl, hfr⟩ := floor_refl p x hx
    unfold PhiMap
    rw [hfl, hfr]
    have hpar : Even (2 * p - ⌊x⌋ - 1) ↔ ¬ Even ⌊x⌋ := by
      rw [Int.even_sub_one, Int.even_sub]
      simp [Int.even_mul]
    by_cases he : Even ⌊x⌋
    · have : ¬ Even (2 * p - ⌊x⌋ - 1) := by rw [hpar]; exact not_not.2 he
      simp only [this, he, if_false, if_true]
      push_cast; ring_nf
    · have : Even (2 * p - ⌊x⌋ - 1) := hpar.2 he
      simp only [this, he, if_false, if_true]
      push_cast; ring_nf

lemma dEven_phi (x : ℝ) : dEven (PhiMap h x) = h (dEven x) := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  by_cases he : Even ⌊x⌋
  · have hv : PhiMap h x = ⌊x⌋ + h (Int.fract x) := by simp [PhiMap, he]
    have hlt := H.lt_one ⟨h0, h1⟩
    have hnn := H.nonneg ⟨h0, h1.le⟩
    have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
      rw [hv, Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract (PhiMap h x) = h (Int.fract x) := by
      rw [← Int.self_sub_floor, hfl, hv]; ring
    simp [dEven, hfl, hfr, he]
  · by_cases ht : Int.fract x = 0
    · have hv : PhiMap h x = ⌊x⌋ := by simp [PhiMap, he, ht, H.one]
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by rw [hv, Int.floor_intCast]
      have hfr : Int.fract (PhiMap h x) = 0 := by rw [hv, Int.fract_intCast]
      simp [dEven, hfl, hfr, he, ht, H.one]
    · have hpos : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm ht)
      have hv : PhiMap h x = ⌊x⌋ + 1 - h (1 - Int.fract x) := by simp [PhiMap, he]
      have a1 := H.lt_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
        rw [hv, Int.floor_eq_iff]; constructor <;> linarith
      have hfr : Int.fract (PhiMap h x) = 1 - h (1 - Int.fract x) := by
        rw [← Int.self_sub_floor, hfl, hv]; ring
      simp [dEven, hfl, hfr, he]

lemma dEven_mem (x : ℝ) : dEven x ∈ Set.Icc (0:ℝ) 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold dEven; split_ifs <;> constructor <;> linarith

end GoodH

lemma dEven_mem (x : ℝ) : dEven x ∈ Set.Icc (0:ℝ) 1 := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  unfold dEven; split_ifs <;> constructor <;> linarith

/-- If `h' ∘ h = id` on `[0, 1]`, then `Φ_{h'} ∘ Φ_h = id`. -/
lemma phi_inv {h h' : ℝ → ℝ} (H : GoodH h) (H' : GoodH h')
    (hinv : ∀ t ∈ Set.Icc (0:ℝ) 1, h' (h t) = t) (x : ℝ) : PhiMap h' (PhiMap h x) = x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  by_cases he : Even ⌊x⌋
  · have hv : PhiMap h x = ⌊x⌋ + h (Int.fract x) := by simp [PhiMap, he]
    have hlt := H.lt_one ⟨h0, h1⟩
    have hnn := H.nonneg ⟨h0, h1.le⟩
    have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
      rw [hv, Int.floor_eq_iff]; constructor <;> linarith
    have hfr : Int.fract (PhiMap h x) = h (Int.fract x) := by
      rw [← Int.self_sub_floor, hfl, hv]; ring
    rw [show PhiMap h' (PhiMap h x) = if Even ⌊PhiMap h x⌋ then (⌊PhiMap h x⌋ : ℝ) +
        h' (Int.fract (PhiMap h x)) else ⌊PhiMap h x⌋ + 1 - h' (1 - Int.fract (PhiMap h x)) from rfl,
      hfl, hfr]
    simp only [he, if_true]
    rw [hinv _ ⟨h0, h1.le⟩]
    exact Int.floor_add_fract x
  · by_cases ht : Int.fract x = 0
    · have hv : PhiMap h x = ⌊x⌋ := by simp [PhiMap, he, ht, H.one]
      rw [hv, H'.phi_int]
      have := Int.floor_add_fract x; rw [ht, add_zero] at this; exact this
    · have hpos : 0 < Int.fract x := lt_of_le_of_ne h0 (Ne.symm ht)
      have hv : PhiMap h x = ⌊x⌋ + 1 - h (1 - Int.fract x) := by simp [PhiMap, he]
      have a1 := H.lt_one (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have a2 := H.pos (t := 1 - Int.fract x) ⟨by linarith, by linarith⟩
      have hfl : ⌊PhiMap h x⌋ = ⌊x⌋ := by
        rw [hv, Int.floor_eq_iff]; constructor <;> linarith
      have hfr : Int.fract (PhiMap h x) = 1 - h (1 - Int.fract x) := by
        rw [← Int.self_sub_floor, hfl, hv]; ring
      rw [show PhiMap h' (PhiMap h x) = if Even ⌊PhiMap h x⌋ then (⌊PhiMap h x⌋ : ℝ) +
          h' (Int.fract (PhiMap h x)) else ⌊PhiMap h x⌋ + 1 - h' (1 - Int.fract (PhiMap h x)) from rfl,
        hfl, hfr]
      simp only [he, if_false]
      rw [show 1 - (1 - h (1 - Int.fract x)) = h (1 - Int.fract x) by ring,
        hinv _ ⟨by linarith, by linarith⟩]
      have := Int.floor_add_fract x
      linarith

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- A map of the line that is strictly increasing and commutes with every reflection in an
integer. -/
structure ReflMap (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  refl : ∀ (p : ℤ) (x : ℝ), f (2 * (p : ℝ) - x) = 2 * p - f x

namespace ReflMap

variable {f : ℝ → ℝ} (F : ReflMap f)
include F

lemma sum_le_iff (p : ℤ) (a z : ℝ) : f a + f z ≤ 2 * p ↔ a + z ≤ 2 * p := by
  have := F.mono.le_iff_le (a := z) (b := 2 * (p : ℝ) - a)
  rw [F.refl] at this
  constructor
  · intro h; have := this.1 (by linarith); linarith
  · intro h; have := this.2 (by linarith); linarith

lemma sum_eq_iff (p : ℤ) (a z : ℝ) : f a + f z = 2 * p ↔ a + z = 2 * p := by
  have := F.mono.injective.eq_iff (a := z) (b := 2 * (p : ℝ) - a)
  rw [F.refl] at this
  constructor
  · intro h; have := this.1 (by linarith); linarith
  · intro h; have := this.2 (by linarith); linarith

lemma lowerBd_le_iff (p : ℤ) (l : WithBot ℝ) (z : ℝ) :
    lowerBd (WithBot.map f l) (f z) ≤ (((p : ℝ)) : WithBot ℝ) ↔ lowerBd l z ≤ ((p : ℝ) : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact Iff.rfl
  | coe a =>
    simp only [WithBot.map_coe]
    show (((mid (f a) (f z) : ℝ)) : WithBot ℝ) ≤ _ ↔ (((mid a z : ℝ)) : WithBot ℝ) ≤ _
    rw [WithBot.coe_le_coe, WithBot.coe_le_coe]
    unfold mid
    have := F.sum_le_iff p a z
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma lowerBd_eq_iff (p : ℤ) (l : WithBot ℝ) (z : ℝ) :
    lowerBd (WithBot.map f l) (f z) = (((p : ℝ)) : WithBot ℝ) ↔ lowerBd l z = ((p : ℝ) : WithBot ℝ) := by
  cases l using WithBot.recBotCoe with
  | bot => exact Iff.rfl
  | coe a =>
    simp only [WithBot.map_coe]
    show (((mid (f a) (f z) : ℝ)) : WithBot ℝ) = _ ↔ (((mid a z : ℝ)) : WithBot ℝ) = _
    rw [WithBot.coe_inj, WithBot.coe_inj]
    unfold mid
    have := F.sum_eq_iff p a z
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma le_upperBd_iff (p : ℤ) (r : WithTop ℝ) (z : ℝ) :
    (((p : ℝ)) : WithTop ℝ) ≤ upperBd (f z) (WithTop.map f r) ↔ ((p : ℝ) : WithTop ℝ) ≤ upperBd z r := by
  cases r using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe b =>
    simp only [WithTop.map_coe]
    show _ ≤ (((mid (f z) (f b) : ℝ)) : WithTop ℝ) ↔ _ ≤ (((mid z b : ℝ)) : WithTop ℝ)
    rw [WithTop.coe_le_coe, WithTop.coe_le_coe]
    unfold mid
    have h1 := F.sum_le_iff p z b
    have h2 := F.sum_eq_iff p z b
    constructor
    · intro h
      by_contra hc
      have : f z + f b < 2 * p := by
        rcases (show z + b < 2 * p by linarith).le.lt_or_eq with hh | hh
        · exact lt_of_le_of_ne (h1.2 hh.le) (fun e => by have := h2.1 e; linarith)
        · linarith
      linarith
    · intro h
      by_contra hc
      have : z + b < 2 * p := by
        rcases (show f z + f b < 2 * p by linarith).le.lt_or_eq with hh | hh
        · exact lt_of_le_of_ne (h1.1 hh.le) (fun e => by have := h2.2 e; linarith)
        · linarith
      linarith

lemma upperBd_eq_iff (p : ℤ) (r : WithTop ℝ) (z : ℝ) :
    upperBd (f z) (WithTop.map f r) = (((p : ℝ)) : WithTop ℝ) ↔ upperBd z r = ((p : ℝ) : WithTop ℝ) := by
  cases r using WithTop.recTopCoe with
  | top => exact Iff.rfl
  | coe b =>
    simp only [WithTop.map_coe]
    show (((mid (f z) (f b) : ℝ)) : WithTop ℝ) = _ ↔ (((mid z b : ℝ)) : WithTop ℝ) = _
    rw [WithTop.coe_inj, WithTop.coe_inj]
    unfold mid
    have := F.sum_eq_iff p z b
    constructor <;> intro h <;> [have := this.1 (by linarith); have := this.2 (by linarith)] <;> linarith

lemma wt_map (p : ℤ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    wt (WithBot.map f l) (f z) (WithTop.map f r) (p : ℝ) = wt l z r (p : ℝ) := by
  unfold wt
  have e1 : ((p : ℝ) ∈ region (lowerBd (WithBot.map f l) (f z)) (upperBd (f z) (WithTop.map f r))) ↔
      ((p : ℝ) ∈ region (lowerBd l z) (upperBd z r)) := by
    rw [mem_region, mem_region, F.lowerBd_le_iff, F.le_upperBd_iff]
  rw [if_congr e1 rfl rfl, if_congr (F.lowerBd_eq_iff p l z) rfl rfl,
    if_congr (F.upperBd_eq_iff p r z) rfl rfl]

lemma utilTriple_map (I : IntInstance) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    utilTriple I.μ (WithBot.map f l) (f z) (WithTop.map f r) = utilTriple I.μ l z r := by
  rw [utilTriple_int, utilTriple_int]
  apply Finset.sum_congr rfl
  intro p _
  have := F.wt_map (p : ℤ) l z r
  push_cast at this
  rw [this]

lemma leftNbr_image (S : Finset ℝ) (x : ℝ) :
    leftNbr (S.image f) (f x) = WithBot.map f (leftNbr S x) := by
  apply leftNbr_eq_of
  · intro b hb hbx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    have hcx : c < x := F.mono.lt_iff_lt.1 hbx
    have := leftNbr_le S x hc hcx
    cases h : leftNbr S x using WithBot.recBotCoe with
    | bot => rw [h] at this; exact absurd this (by simp)
    | coe a =>
      rw [h] at this
      simp only [WithBot.map_coe, WithBot.coe_le_coe] at this ⊢
      exact F.mono.monotone this
  · intro a' ha'
    cases h : leftNbr S x using WithBot.recBotCoe with
    | bot => rw [h] at ha'; simp at ha'
    | coe a =>
      rw [h, WithBot.map_coe] at ha'
      have := WithBot.coe_injective ha'
      subst this
      obtain ⟨haS, hax⟩ := leftNbr_mem h
      exact ⟨Finset.mem_image_of_mem f haS, F.mono hax⟩

lemma rightNbr_image (S : Finset ℝ) (x : ℝ) :
    rightNbr (S.image f) (f x) = WithTop.map f (rightNbr S x) := by
  apply rightNbr_eq_of
  · intro b hb hbx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    have hcx : x < c := F.mono.lt_iff_lt.1 hbx
    have := rightNbr_le S x hc hcx
    cases h : rightNbr S x using WithTop.recTopCoe with
    | top => rw [h] at this; exact absurd this (by simp)
    | coe a =>
      rw [h] at this
      simp only [WithTop.map_coe, WithTop.coe_le_coe] at this ⊢
      exact F.mono.monotone this
  · intro a' ha'
    cases h : rightNbr S x using WithTop.recTopCoe with
    | top => rw [h] at ha'; simp at ha'
    | coe a =>
      rw [h, WithTop.map_coe] at ha'
      have := WithTop.coe_injective ha'
      subst this
      obtain ⟨haS, hax⟩ := rightNbr_mem h
      exact ⟨Finset.mem_image_of_mem f haS, F.mono hax⟩

lemma utilSet_image (I : IntInstance) (S : Finset ℝ) (x : ℝ) :
    utilSet I.μ (S.image f) (f x) = utilSet I.μ S x := by
  unfold utilSet
  rw [F.leftNbr_image, F.rightNbr_image, F.utilTriple_map]

/-- Transfer of an equilibrium along a reflection-equivariant bijection fixing `0` and `R`. -/
theorem pne_image (I : IntInstance) (g : ℝ → ℝ) (hfg : ∀ y, f (g y) = y)
    (hf0 : f 0 = 0) (hfR : f (I.R : ℝ) = I.R) (S : Finset ℝ) (h : IsPNE I.μ I.Pc S) :
    IsPNE I.μ I.Pc (S.image f) := by
  intro s' hs' y hy hyn
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
  set x := g y
  have hfx : f x = y := hfg y
  have hx : x ∈ I.Pc := by
    have h1 : f 0 ≤ f x := by rw [hf0, hfx]; exact hy.1
    have h2 : f x ≤ f I.R := by rw [hfR, hfx]; exact hy.2
    exact ⟨F.mono.le_iff_le.1 h1, F.mono.le_iff_le.1 h2⟩
  have hxn : x ∉ S := fun hxS => hyn (hfx ▸ Finset.mem_image_of_mem f hxS)
  have key := h s hs x hx hxn
  have e : insert y ((S.image f).erase (f s)) = (insert x (S.erase s)).image f := by
    rw [Finset.image_insert, Finset.image_erase F.mono.injective, hfx]
  rw [e, ← hfx, F.utilSet_image, F.utilSet_image]
  exact key

end ReflMap

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- The three-piece linear map sending `a ↦ b`, fixing `0` and every point `≥ c`. -/
def Emap (a b c : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then x * (b / a) else if x ≤ c then b + (x - a) * ((c - b) / (c - a)) else x

section Emap

variable {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b) (hbc : b < c)
include ha hac hb hbc

lemma Emap_piece1 {x : ℝ} (hx : x ≤ a) : Emap a b c x = x * (b / a) ∧ Emap a b c x ≤ b := by
  refine ⟨by simp [Emap, hx], ?_⟩
  simp only [Emap, hx, if_true]
  have : x * (b / a) ≤ a * (b / a) := mul_le_mul_of_nonneg_right hx (by positivity)
  rwa [mul_div_cancel₀ b ha.ne'] at this

lemma Emap_piece2 {x : ℝ} (hx1 : a < x) (hx2 : x ≤ c) :
    Emap a b c x = b + (x - a) * ((c - b) / (c - a)) ∧ b < Emap a b c x ∧ Emap a b c x ≤ c := by
  have e : Emap a b c x = b + (x - a) * ((c - b) / (c - a)) := by
    simp [Emap, not_le.2 hx1, hx2]
  refine ⟨e, ?_, ?_⟩
  · rw [e]; have : 0 < (x - a) * ((c - b) / (c - a)) := mul_pos (by linarith)
      (div_pos (by linarith) (by linarith))
    linarith
  · rw [e]
    have : (x - a) * ((c - b) / (c - a)) ≤ (c - a) * ((c - b) / (c - a)) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (by linarith) (by linarith))
    rw [mul_div_cancel₀ _ (show c - a ≠ 0 by linarith)] at this
    linarith

lemma Emap_piece3 {x : ℝ} (hx : c < x) : Emap a b c x = x := by
  simp [Emap, not_le.2 hx, not_le.2 (hac.trans hx)]

lemma Emap_strictMono : StrictMono (Emap a b c) := by
  intro x y hxy
  have hs1 : 0 < b / a := div_pos hb ha
  have hs2 : 0 < (c - b) / (c - a) := div_pos (by linarith) (by linarith)
  by_cases hx1 : x ≤ a
  · obtain ⟨ex, -⟩ := Emap_piece1 ha hac hb hbc hx1
    by_cases hy1 : y ≤ a
    · obtain ⟨ey, -⟩ := Emap_piece1 ha hac hb hbc hy1
      rw [ex, ey]; exact mul_lt_mul_of_pos_right hxy hs1
    · have h1 := (Emap_piece1 ha hac hb hbc hx1).2
      by_cases hy2 : y ≤ c
      · have := (Emap_piece2 ha hac hb hbc (not_le.1 hy1) hy2).2.1; linarith
      · rw [Emap_piece3 ha hac hb hbc (not_le.1 hy2)]; linarith [not_le.1 hy2]
  · by_cases hx2 : x ≤ c
    · obtain ⟨ex, -, hxc⟩ := Emap_piece2 ha hac hb hbc (not_le.1 hx1) hx2
      by_cases hy2 : y ≤ c
      · obtain ⟨ey, -, -⟩ := Emap_piece2 ha hac hb hbc (by linarith [not_le.1 hx1]) hy2
        rw [ex, ey]
        have := mul_lt_mul_of_pos_right (show x - a < y - a by linarith) hs2
        linarith
      · rw [Emap_piece3 ha hac hb hbc (not_le.1 hy2)]; linarith [not_le.1 hy2]
    · rw [Emap_piece3 ha hac hb hbc (not_le.1 hx2), Emap_piece3 ha hac hb hbc (by linarith [not_le.1 hx2])]
      exact hxy

lemma Emap_inv (x : ℝ) : Emap b a c (Emap a b c x) = x := by
  by_cases hx1 : x ≤ a
  · obtain ⟨ex, hle⟩ := Emap_piece1 ha hac hb hbc hx1
    rw [(Emap_piece1 hb hbc ha hac hle).1, ex]
    field_simp
  · by_cases hx2 : x ≤ c
    · obtain ⟨ex, hlt, hle⟩ := Emap_piece2 ha hac hb hbc (not_le.1 hx1) hx2
      rw [(Emap_piece2 hb hbc ha hac hlt hle).1, ex]
      have h1 : c - a ≠ 0 := by linarith
      have h2 : c - b ≠ 0 := by linarith
      field_simp
      ring
    · rw [Emap_piece3 ha hac hb hbc (not_le.1 hx2), Emap_piece3 hb hbc ha hac (not_le.1 hx2)]

lemma Emap_goodH (hc1 : c ≤ 1) : GoodH (Emap a b c) := by
  refine ⟨(Emap_strictMono ha hac hb hbc).strictMonoOn _, ?_, ?_⟩
  · rw [(Emap_piece1 ha hac hb hbc ha.le).1]; ring
  · rcases hc1.lt_or_eq with h | h
    · exact Emap_piece3 ha hac hb hbc h
    · subst h
      rw [(Emap_piece2 ha hac hb hbc hac le_rfl).1]
      have h1 : (1:ℝ) - a ≠ 0 := by linarith
      field_simp
      ring

lemma Emap_fix {x : ℝ} (hx : c ≤ x) : Emap a b c x = x := by
  rcases hx.lt_or_eq with h | h
  · exact Emap_piece3 ha hac hb hbc h
  · subst h
    rw [(Emap_piece2 ha hac hb hbc hac le_rfl).1]
    have h1 : c - a ≠ 0 := by linarith
    field_simp
    ring

end Emap

lemma GoodH.reflMap {h : ℝ → ℝ} (H : GoodH h) : ReflMap (PhiMap h) :=
  ⟨H.phi_strictMono, H.phi_refl⟩

/-- The `(0,1)`-valued distance types of a profile. -/
def Dset (S : Finset ℝ) : Finset ℝ := (S.image dEven).filter (fun t => 0 < t ∧ t < 1)

lemma mem_Dset {S : Finset ℝ} {t : ℝ} : t ∈ Dset S ↔ (∃ s ∈ S, dEven s = t) ∧ 0 < t ∧ t < 1 := by
  simp [Dset, and_assoc]

lemma mem_Dset_image {h : ℝ → ℝ} (H : GoodH h) (S : Finset ℝ) (t : ℝ) :
    t ∈ Dset (S.image (PhiMap h)) ↔ ∃ t0 ∈ Dset S, t = h t0 := by
  rw [mem_Dset]
  constructor
  · rintro ⟨⟨s', hs', rfl⟩, h0, h1⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
    rw [H.dEven_phi] at h0 h1 ⊢
    have hm := dEven_mem s
    refine ⟨dEven s, mem_Dset.2 ⟨⟨s, hs, rfl⟩, ?_, ?_⟩, rfl⟩
    · rcases hm.1.eq_or_lt with e | e
      · rw [← e, H.zero] at h0; exact absurd h0 (lt_irrefl _)
      · exact e
    · rcases hm.2.eq_or_lt with e | e
      · rw [e, H.one] at h1; exact absurd h1 (lt_irrefl _)
      · exact e
  · rintro ⟨t0, ht0, rfl⟩
    obtain ⟨⟨s, hs, rfl⟩, h0, h1⟩ := mem_Dset.1 ht0
    refine ⟨⟨PhiMap h s, Finset.mem_image_of_mem _ hs, H.dEven_phi s⟩, H.pos ⟨h0, h1.le⟩,
      H.lt_one ⟨h0.le, h1⟩⟩

lemma Dset_card_le (S : Finset ℝ) : (Dset S).card ≤ S.card :=
  le_trans (Finset.card_filter_le _ _) Finset.card_image_le

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

/-- One step: apply `Φ_E` with `E = Emap a b c`. -/
lemma step_transfer (I : IntInstance) (m : ℕ) {a b c : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b)
    (hbc : b < c) (hc1 : c ≤ 1) (S : Finset ℝ) (hP : IsProfile I.Pc m S) (hN : IsPNE I.μ I.Pc S) :
    IsProfile I.Pc m (S.image (PhiMap (Emap a b c))) ∧
      IsPNE I.μ I.Pc (S.image (PhiMap (Emap a b c))) := by
  have H := Emap_goodH ha hac hb hbc hc1
  have H' := Emap_goodH hb hbc ha hac hc1
  have F := H.reflMap
  have hfg : ∀ y, PhiMap (Emap a b c) (PhiMap (Emap b a c) y) = y :=
    phi_inv H' H (fun t _ => Emap_inv hb hbc ha hac t)
  have hf0 : PhiMap (Emap a b c) 0 = 0 := by exact_mod_cast H.phi_int 0
  have hfR : PhiMap (Emap a b c) (I.R : ℝ) = I.R := by exact_mod_cast H.phi_int (I.R : ℤ)
  refine ⟨⟨?_, ?_⟩, F.pne_image I _ hfg hf0 hfR S hN⟩
  · intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
    have h := hP.1 hs
    constructor
    · rw [← hf0]; exact F.mono.monotone h.1
    · rw [← hfR]; exact F.mono.monotone h.2
  · rw [Finset.card_image_of_injective _ F.mono.injective]; exact hP.2

theorem place_values (I : IntInstance) (m : ℕ) : ∀ i : ℕ, ∀ c : ℝ, 0 < c → c ≤ 1 →
    (i : ℝ) / 2 ^ m < c → ∀ S : Finset ℝ, IsProfile I.Pc m S → IsPNE I.μ I.Pc S →
    ((Dset S).filter (· < c)).card ≤ i →
    ∃ S' : Finset ℝ, IsProfile I.Pc m S' ∧ IsPNE I.μ I.Pc S' ∧
      (∀ t ∈ Dset S', t < c → ∃ k : ℕ, 1 ≤ k ∧ k ≤ i ∧ t = k / 2 ^ m) ∧
      (∀ t ∈ Dset S', c ≤ t → t ∈ Dset S) := by
  intro i
  induction i with
  | zero =>
    intro c _ _ _ S hP hN hcard
    refine ⟨S, hP, hN, ?_, fun t ht _ => ht⟩
    intro t ht htc
    have : ((Dset S).filter (· < c)).card = 0 := by omega
    rw [Finset.card_eq_zero] at this
    have hmem : t ∈ (Dset S).filter (· < c) := Finset.mem_filter.2 ⟨ht, htc⟩
    rw [this] at hmem
    exact absurd hmem (Finset.notMem_empty t)
  | succ i ih =>
    intro c hc0 hc1 hic S hP hN hcard
    set X := (Dset S).filter (· < c) with hX
    by_cases hXe : X.Nonempty
    · set a := X.max' hXe
      have haX : a ∈ X := X.max'_mem hXe
      have ha0 : 0 < a := (mem_Dset.1 (Finset.mem_filter.1 haX).1).2.1
      have hac : a < c := (Finset.mem_filter.1 haX).2
      set b : ℝ := ((i + 1 : ℕ) : ℝ) / 2 ^ m with hbdef
      have hb0 : 0 < b := by positivity
      have hbc : b < c := hic
      obtain ⟨hP1, hN1⟩ := step_transfer I m ha0 hac hb0 hbc hc1 S hP hN
      set S1 := S.image (PhiMap (Emap a b c))
      have H := Emap_goodH ha0 hac hb0 hbc hc1
      have hEmono := Emap_strictMono ha0 hac hb0 hbc
      have hEa : Emap a b c a = b := by
        rw [(Emap_piece1 ha0 hac hb0 hbc le_rfl).1]; field_simp
      have hib : (i : ℝ) / 2 ^ m < b := by
        rw [hbdef]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
      have hcard1 : ((Dset S1).filter (· < b)).card ≤ i := by
        have hsub : (Dset S1).filter (· < b) ⊆ (X.erase a).image (Emap a b c) := by
          intro t ht
          rw [Finset.mem_filter, mem_Dset_image H] at ht
          obtain ⟨⟨t0, ht0, rfl⟩, htb⟩ := ht
          have ht0a : t0 < a := by
            have : Emap a b c t0 < Emap a b c a := by rw [hEa]; exact htb
            exact hEmono.lt_iff_lt.1 this
          exact Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ht0a.ne,
            Finset.mem_filter.2 ⟨ht0, ht0a.trans hac⟩⟩)
        have := Finset.card_le_card hsub
        have h2 := Finset.card_image_le (s := X.erase a) (f := Emap a b c)
        rw [Finset.card_erase_of_mem haX] at h2
        omega
      obtain ⟨S', hP', hN', hlow, hhigh⟩ := ih b hb0 (hbc.le.trans hc1) hib S1 hP1 hN1 hcard1
      refine ⟨S', hP', hN', ?_, ?_⟩
      · intro t ht htc
        by_cases htb : t < b
        · obtain ⟨k, hk1, hk2, hk⟩ := hlow t ht htb
          exact ⟨k, hk1, by omega, hk⟩
        · have ht1 := hhigh t ht (not_lt.1 htb)
          rw [mem_Dset_image H] at ht1
          obtain ⟨t0, ht0, rfl⟩ := ht1
          have h1 : a ≤ t0 := by
            have : Emap a b c a ≤ Emap a b c t0 := by rw [hEa]; exact not_lt.1 htb
            exact hEmono.le_iff_le.1 this
          have h2 : t0 < c := by
            by_contra hcon
            rw [Emap_fix ha0 hac hb0 hbc (not_lt.1 hcon)] at htc
            exact hcon htc
          have h3 : t0 ≤ a := X.le_max' t0 (Finset.mem_filter.2 ⟨ht0, h2⟩)
          have : t0 = a := le_antisymm h3 h1
          rw [this, hEa]
          exact ⟨i + 1, by omega, le_rfl, rfl⟩
      · intro t ht hct
        have ht1 := hhigh t ht (hbc.le.trans hct)
        rw [mem_Dset_image H] at ht1
        obtain ⟨t0, ht0, rfl⟩ := ht1
        have h2 : c ≤ t0 := by
          by_contra hcon
          have : Emap a b c t0 < Emap a b c c := hEmono (not_le.1 hcon)
          rw [Emap_fix ha0 hac hb0 hbc le_rfl] at this
          linarith
        rwa [Emap_fix ha0 hac hb0 hbc h2]
    · refine ⟨S, hP, hN, ?_, fun t ht _ => ht⟩
      intro t ht htc
      exact absurd ⟨t, Finset.mem_filter.2 ⟨ht, htc⟩⟩ hXe

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

lemma mem_chi_of (R m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) R)
    (hd : dEven s = 0 ∨ dEven s = 1 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ dEven s = k / 2 ^ m) :
    s ∈ chi R m := by
  refine ⟨?_, hs⟩
  have hsx := Int.floor_add_fract s
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  have hn0 : 0 ≤ ⌊s⌋ := Int.floor_nonneg.2 hs.1
  have hnR : (⌊s⌋ : ℝ) ≤ R := le_trans (Int.floor_le s) hs.2
  have hpow : (m : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  -- the integer `⌊s⌋` as a natural number
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ⌊s⌋ := ⟨⌊s⌋.toNat, Int.toNat_of_nonneg hn0⟩
  have hnR' : n ≤ R := by
    have : ((n : ℤ) : ℝ) ≤ R := by rw [hn]; exact hnR
    exact_mod_cast this
  have hsn : s = (n : ℝ) + Int.fract s := by
    have : (n : ℝ) = (⌊s⌋ : ℝ) := by exact_mod_cast hn
    linarith
  show ∃ x : ℕ, x ≤ R ∧ ∃ k : ℕ, k ≤ 2 * m ∧
    (s = (x : ℝ) + (k : ℝ) / 2 ^ m ∨ s = (x : ℝ) - (k : ℝ) / 2 ^ m)
  by_cases he : Even ⌊s⌋
  · have hdv : dEven s = Int.fract s := by simp [dEven, he]
    rcases hd with hd | hd | ⟨k, hk1, hk2, hk⟩
    · exact ⟨n, hnR', 0, by omega, Or.inl (by rw [hsn, ← hdv, hd]; simp)⟩
    · rw [hdv] at hd; linarith
    · exact ⟨n, hnR', k, by omega, Or.inl (by rw [hsn, ← hdv, hk])⟩
  · have hdv : dEven s = 1 - Int.fract s := by simp [dEven, he]
    rcases hd with hd | hd | ⟨k, hk1, hk2, hk⟩
    · rw [hdv] at hd; linarith
    · rw [hdv] at hd
      exact ⟨n, hnR', 0, by omega, Or.inl (by rw [hsn]; simp; linarith)⟩
    · have hkm : (k : ℝ) / 2 ^ m < 1 := by
        rw [div_lt_one (by positivity)]
        have : (k : ℝ) ≤ m := by exact_mod_cast hk2
        linarith
      have ht : 0 < Int.fract s := by rw [hdv] at hk; linarith
      have hnR2 : n + 1 ≤ R := by
        have : (n : ℝ) < R := by linarith [hs.2]
        have : n < R := by exact_mod_cast this
        omega
      refine ⟨n + 1, hnR2, k, by omega, Or.inr ?_⟩
      rw [hsn]; push_cast; rw [hdv] at hk; linarith

theorem theorem_4' (I : IntInstance) (m : ℕ)
    (h : ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) :
    ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S ∧ ∀ s ∈ S, s ∈ chi I.R m := by
  obtain ⟨S, hP, hN⟩ := h
  have hpow : (m : ℝ) / 2 ^ m < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast Nat.lt_two_pow_self
  have hcard : ((Dset S).filter (· < (1:ℝ))).card ≤ m :=
    le_trans (Finset.card_filter_le _ _) (le_trans (Dset_card_le S) hP.2.le)
  obtain ⟨S', hP', hN', hlow, -⟩ := place_values I m m 1 one_pos le_rfl hpow S hP hN hcard
  refine ⟨S', hP', hN', fun s hs => mem_chi_of I.R m s (hP'.1 hs) ?_⟩
  have hm := dEven_mem s
  rcases hm.1.eq_or_lt with e | e
  · exact Or.inl e.symm
  rcases hm.2.eq_or_lt with e' | e'
  · exact Or.inr (Or.inl e')
  right; right
  exact hlow (dEven s) (mem_Dset.2 ⟨⟨s, hs, rfl⟩, e, e'⟩) e'

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- `core_Lsem` with the cell semantics needed only at positions of `P`. -/
theorem core_LsemP {R : ℝ} (V : VoterMeasure R) (D : DPSpec) (P Q : Set ℝ) (ε : ℝ)
    (hpos : ∀ x, x ∈ D.pos ↔ x ∈ P)
    (hvals : ∀ x ∈ D.vals, 0 ≤ x)
    (hcell : ∀ l s r mu md, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) → s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem V.μ Q ε l s r mu md))
    (hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md)) :
    ∀ k (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ), (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) → s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → l < (s : WithBot ℝ) → mu ∈ D.vals → md ∈ D.vals →
      (Lsem D k l s r mu md = true ↔ RHSPred V.μ Q P ε k l s r mu md) := by
  intro k
  induction k with
  | zero =>
    intro l s r mu md hlP hs hrP hls hmu hmd
    rw [Lsem_zero, hcell _ _ _ _ _ hlP hs hrP (hvals md hmd)]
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
    intro l s r mu md hlP hs hrP hls hmu hmd
    rw [Lsem_succ, hcell _ _ _ _ _ hlP hs hrP (hvals md hmd)]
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
        (ih (s : WithBot ℝ) r' u mu' md' (fun a ha => (WithBot.coe_injective ha) ▸ hs) (hrP r' rfl) huP (WithBot.coe_lt_coe.2 hsr') hmu' hmd').1 hnext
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
      have hnext := (ih (s : WithBot ℝ) r' u mu md (fun a ha => (WithBot.coe_injective ha) ▸ hs) (hTP hr'T) huP (WithBot.coe_lt_coe.2 hsr')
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

open MeasureTheory Counted Classical

@[simp] lemma botElim_bot' {β : Sort*} (b : β) (f : ℝ → β) : botElim (⊥ : WithBot ℝ) b f = b := rfl
@[simp] lemma botElim_coe' {β : Sort*} (a : ℝ) (b : β) (f : ℝ → β) : botElim (a : WithBot ℝ) b f = f a := rfl
@[simp] lemma topElim_top' {β : Sort*} (b : β) (f : ℝ → β) : topElim (⊤ : WithTop ℝ) b f = b := rfl
@[simp] lemma topElim_coe' {β : Sort*} (a : ℝ) (b : β) (f : ℝ → β) : topElim (a : WithTop ℝ) b f = f a := rfl

lemma filterL_val {α : Type} (l : List α) (p : α → Counted Bool) :
    (filterL l p).val = l.filter (fun a => (p a).val) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [filterL, bind_val', pure_val', ih, List.filter_cons]

lemma sumL_val {α : Type} (l : List α) (f : α → Counted ℝ) :
    (sumL l f).val = (l.map fun a => (f a).val).sum := by
  simp [sumL, bind_val', mapL_val]

lemma voterList_sum (I : IntInstance) (g : ℝ × ℝ → ℝ) :
    ((voterList I).map g).sum = ∑ p ∈ I.Pv, g ((p : ℝ), ((I.F p : ℕ) : ℝ)) := by
  unfold voterList
  rw [List.map_map]
  have h := List.sum_toFinset (fun p : ℕ => g ((p : ℝ), ((I.F p : ℕ) : ℝ)))
    (Finset.sort_nodup I.Pv (· ≤ ·))
  rw [Finset.sort_toFinset] at h
  rw [h]; rfl

lemma util3C_val (I : IntInstance) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ)
    (hl : l < (z : WithBot ℝ)) (hr : (z : WithTop ℝ) < r) :
    (util3C (voterList I) l z r).val = utilTriple I.μ l z r := by
  rw [utilTriple_int]
  unfold util3C
  simp only [bind_val', sumL_val]
  rw [voterList_sum]
  apply Finset.sum_congr rfl
  intro p _
  set x : ℝ := ((p : ℕ) : ℝ)
  set w : ℝ := ((I.F p : ℕ) : ℝ)
  clear_value x w
  cases l using WithBot.recBotCoe with
  | bot =>
    cases r using WithTop.recTopCoe with
    | top =>
      simp [wt, region, lowerBd, upperBd]
    | coe b =>
      have hzb : z < b := WithTop.coe_lt_coe.1 hr
      simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid]
      split_ifs <;>
        simp only [pure_val', not_or, not_and_or, not_lt, not_le, ← ne_eq, ne_iff_lt_or_gt] at * <;>
        (try clear hl hr) <;>
        (try casesm* _ ∧ _, _ ∨ _) <;> first | (exfalso; linarith) | (ring_nf; done)
  | coe a =>
    have haz : a < z := WithBot.coe_lt_coe.1 hl
    cases r using WithTop.recTopCoe with
    | top =>
      simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid]
      split_ifs <;>
        simp only [pure_val', not_or, not_and_or, not_lt, not_le, ← ne_eq, ne_iff_lt_or_gt] at * <;>
        (try clear hl hr) <;>
        (try casesm* _ ∧ _, _ ∨ _) <;> first | (exfalso; linarith) | (ring_nf; done)
    | coe b =>
      have hzb : z < b := WithTop.coe_lt_coe.1 hr
      have hm : (a + z) / 2 < (z + b) / 2 := by linarith
      rcases lt_trichotomy x ((a + z) / 2) with h1 | rfl | h1
      · have h2 : x < (z + b) / 2 := by linarith
        simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid, h1, h1.ne, h1.ne', not_le.2 h1, not_lt.2 h1.le, h2, h2.ne, h2.ne', h2.le]
      · simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid, hm, hm.ne, hm.ne', hm.le, not_le.2 hm, not_lt.2 hm.le,
          (show z + b ≠ z + a by intro h; linarith)]
        ring
      · rcases lt_trichotomy x ((z + b) / 2) with h2 | rfl | h2
        · simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid, h1, h1.ne, h1.ne', h1.le, not_lt.2 h1.le, h2, h2.ne, h2.ne', h2.le]
        · simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid, h1, h1.ne, h1.ne', h1.le, not_lt.2 h1.le]
          ring
        · have h1' : (a + z) / 2 < x := h1
          simp [pure_val', add, div, lt, eq, wt, region, lowerBd, upperBd, mid, h1, h1.ne, h1.ne', h1.le, not_lt.2 h1.le, h2, h2.ne, h2.ne', not_le.2 h2, not_lt.2 h2.le]

lemma argmaxC_val (l : List (ℝ × ℝ)) :
    (l = [] ∧ (argmaxC l).val = none) ∨
      (∃ a ∈ l, (argmaxC l).val = some a ∧ ∀ b ∈ l, b.1 ≤ a.1) := by
  induction l with
  | nil => left; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    right
    rcases ih with ⟨rfl, h⟩ | ⟨b, hb, h, hmax⟩
    · refine ⟨a, by simp, ?_, by simp⟩
      simp [argmaxC, bind_val', pure_val']
    · by_cases hab : b.1 ≤ a.1
      · refine ⟨a, by simp, ?_, ?_⟩
        · simp [argmaxC, bind_val', pure_val', h, le, hab]
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact le_rfl
          · exact (hmax c hc).trans hab
      · refine ⟨b, by simp [hb], ?_, ?_⟩
        · simp [argmaxC, bind_val', pure_val', h, le, hab]
        · intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact (not_le.1 hab).le
          · exact hmax c hc

lemma argmax_scored (cands : List ℝ) (f : ℝ → ℝ) :
    let B := ((argmaxC (cands.map fun z => (f z, z))).val.map Prod.fst).getD 0
    (∀ c ∈ cands, f c ≤ B) ∧ (B = 0 ∨ ∃ c ∈ cands, f c = B) := by
  intro B
  rcases argmaxC_val (cands.map fun z => (f z, z)) with ⟨h1, h2⟩ | ⟨a, ha, h, hmax⟩
  · have : cands = [] := by simpa using h1
    subst this
    exact ⟨by simp, Or.inl (by simp only [B, List.map_nil] at h2 ⊢; rw [h2]; rfl)⟩
  · have hB : B = a.1 := by simp [B, h]
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    refine ⟨fun d hd => ?_, Or.inr ⟨c, hc, hB.symm⟩⟩
    rw [hB]
    exact hmax _ (List.mem_map.2 ⟨d, hd, rfl⟩)

lemma insertC_val (x : ℝ) (l : List ℝ) : (insertC x l).val = l.orderedInsert (· ≤ ·) x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insertC, bind_val', pure_val', le, h, List.orderedInsert]
    · simp [insertC, bind_val', pure_val', le, h, List.orderedInsert, ih]

lemma sortC_val (l : List ℝ) : (sortC l).val = l.insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortC, bind_val', ih, insertC_val, List.insertionSort]

lemma sorted_consec (L : List ℝ) (hL : L.Pairwise (· ≤ ·)) (a b : ℝ)
    (hab : (a, b) ∈ L.zip L.tail) (t : ℝ) (ht : t ∈ L) : t ≤ a ∨ b ≤ t := by
  induction L with
  | nil => simp at hab
  | cons u0 L' ih =>
    cases L' with
    | nil => simp at hab
    | cons u1 L'' =>
      have hz : (u0 :: u1 :: L'').zip (u1 :: L'') = (u0, u1) :: (u1 :: L'').zip L'' := rfl
      rw [List.tail_cons, hz, List.mem_cons] at hab
      rw [List.pairwise_cons] at hL
      rcases hab with hab | hab
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        rcases List.mem_cons.1 ht with rfl | ht
        · exact Or.inl le_rfl
        · right
          rcases List.mem_cons.1 ht with rfl | ht
          · exact le_rfl
          · exact (List.pairwise_cons.1 hL.2).1 t ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · left
          exact hL.1 a (List.of_mem_zip hab).1
        · exact ih hL.2 hab ht

lemma sorted_gap (L : List ℝ) (hL : L.Pairwise (· ≤ ·)) (z : ℝ) (hu : ∃ u ∈ L, u ≤ z)
    (hw : ∃ w ∈ L, z ≤ w) : z ∈ L ∨ ∃ ab ∈ L.zip L.tail, ab.1 < z ∧ z < ab.2 := by
  induction L with
  | nil => simp at hu
  | cons u0 L' ih =>
    rw [List.pairwise_cons] at hL
    rcases lt_trichotomy z u0 with h | rfl | h
    · exfalso
      obtain ⟨u, hu, huz⟩ := hu
      rcases List.mem_cons.1 hu with rfl | hu
      · linarith
      · linarith [hL.1 u hu]
    · exact Or.inl (by simp)
    · cases L' with
      | nil =>
        exfalso
        obtain ⟨w, hw, hzw⟩ := hw
        simp at hw; linarith
      | cons u1 L'' =>
        have hz : (u0 :: u1 :: L'').zip (u1 :: L'') = (u0, u1) :: (u1 :: L'').zip L'' := rfl
        rcases lt_or_ge z u1 with h1 | h1
        · right
          exact ⟨(u0, u1), by rw [List.tail_cons, hz]; simp, h, h1⟩
        · have hw' : ∃ w ∈ u1 :: L'', z ≤ w := by
            obtain ⟨w, hw, hzw⟩ := hw
            rcases List.mem_cons.1 hw with rfl | hw
            · linarith
            · exact ⟨w, hw, hzw⟩
          rcases ih hL.2 ⟨u1, by simp, h1⟩ hw' with h2 | ⟨ab, hab, h3⟩
          · exact Or.inl (List.mem_cons_of_mem _ h2)
          · right
            refine ⟨ab, ?_, h3⟩
            rw [List.tail_cons, hz]
            exact List.mem_cons_of_mem _ hab

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- `z` and `z'` lie on the same side of the threshold `t`. -/
def SameSide (t z z' : ℝ) : Prop := (z < t ↔ z' < t) ∧ (z = t ↔ z' = t)

lemma sameSide_of {a b t z c : ℝ} (hz : a < z ∧ z < b) (hc : a < c ∧ c < b) (ht : t ≤ a ∨ b ≤ t) :
    SameSide t z c := by
  rcases ht with ht | ht
  · constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · constructor
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith

lemma wt_congr (l : WithBot ℝ) (z z' : ℝ) (r : WithTop ℝ) (x : ℝ)
    (hl : ∀ a : ℝ, l = (a : WithBot ℝ) → SameSide (2 * x - a) z z')
    (hr : ∀ b : ℝ, r = (b : WithTop ℝ) → SameSide (2 * x - b) z z') :
    wt l z r x = wt l z' r x := by
  have kl : ∀ a : ℝ, SameSide (2 * x - a) z z' →
      (((a + z) / 2 ≤ x ↔ (a + z') / 2 ≤ x) ∧ ((a + z) / 2 = x ↔ (a + z') / 2 = x)) := by
    intro a ⟨h1, h2⟩
    constructor
    · constructor
      · intro h
        rcases h.lt_or_eq with h | h
        · have := h1.1 (by linarith); linarith
        · have := h2.1 (by linarith); linarith
      · intro h
        rcases h.lt_or_eq with h | h
        · have := h1.2 (by linarith); linarith
        · have := h2.2 (by linarith); linarith
    · constructor
      · intro h; have := h2.1 (by linarith); linarith
      · intro h; have := h2.2 (by linarith); linarith
  have kr : ∀ b : ℝ, SameSide (2 * x - b) z z' →
      ((x ≤ (z + b) / 2 ↔ x ≤ (z' + b) / 2) ∧ ((z + b) / 2 = x ↔ (z' + b) / 2 = x)) := by
    intro b ⟨h1, h2⟩
    constructor
    · constructor
      · intro h
        by_contra hc
        have := h1.2 (by linarith)
        linarith
      · intro h
        by_contra hc
        have := h1.1 (by linarith)
        linarith
    · constructor
      · intro h; have := h2.1 (by linarith); linarith
      · intro h; have := h2.2 (by linarith); linarith
  unfold wt region lowerBd upperBd mid
  cases l using WithBot.recBotCoe with
  | bot =>
    cases r using WithTop.recTopCoe with
    | top => rfl
    | coe b =>
      obtain ⟨e1, e2⟩ := kr b (hr b rfl)
      simp only [botElim_bot', topElim_coe', WithTop.coe_le_coe, WithTop.coe_inj, bot_le, true_and,
        WithBot.bot_ne_coe, if_false, Set.mem_ofPred_eq, e1, e2]
  | coe a =>
    obtain ⟨d1, d2⟩ := kl a (hl a rfl)
    cases r using WithTop.recTopCoe with
    | top =>
      simp only [botElim_coe', topElim_top', WithBot.coe_le_coe, WithBot.coe_inj, le_top, and_true,
        WithTop.top_ne_coe, if_false, Set.mem_ofPred_eq, d1, d2]
    | coe b =>
      obtain ⟨e1, e2⟩ := kr b (hr b rfl)
      simp only [botElim_coe', topElim_coe', WithBot.coe_le_coe, WithBot.coe_inj, WithTop.coe_le_coe,
        WithTop.coe_inj, Set.mem_ofPred_eq, d1, d2, e1, e2]

def lo5 (p : WithBot ℝ) : ℝ := botElim p 0 id
def hi5 (R : ℝ) (q : WithTop ℝ) : ℝ := topElim q R id

def inside5 (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) : List (ℝ × ℝ) :=
  vl.filter (fun v => decide (lo5 p ≤ v.1) && decide (v.1 ≤ hi5 R q))

def X0_5 (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) : List ℝ :=
  (lo5 p :: hi5 R q :: (botElim p [] (fun x => (inside5 vl R p q).map fun v => 2 * v.1 - x) ++
     topElim q [] (fun y => (inside5 vl R p q).map fun v => 2 * v.1 - y))).filter
     (fun y => decide (lo5 p ≤ y) && decide (y ≤ hi5 R q))

def X5 (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) : List ℝ :=
  (X0_5 vl R p q).insertionSort (· ≤ ·)

def cands5 (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) : List ℝ :=
  (X5 vl R p q ++ ((X5 vl R p q).zip (X5 vl R p q).tail).map (fun ab : ℝ × ℝ => (ab.1 + ab.2) / 2)).filter
    (fun z => decide (p < (z : WithBot ℝ)) && decide ((z : WithTop ℝ) < q))

lemma bestU3C_eq (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestU3C vl R p q).val = ((argmaxC ((cands5 vl R p q).map fun z =>
      ((util3C vl p z q).val, z))).val.map Prod.fst).getD 0 := by
  cases p using WithBot.recBotCoe <;> cases q using WithTop.recTopCoe <;>
    simp only [bestU3C, bestResp3, bind_val', pure_val', filterL_val, mapL_val, sortC_val, cands5, X5,
      X0_5, inside5, lo5, hi5, botElim_bot', botElim_coe', topElim_top', topElim_coe', le, add, div,
      mul, sub, ltBot, ltTop, List.map_map] <;> rfl

lemma mem_X5 {vl : List (ℝ × ℝ)} {R : ℝ} {p : WithBot ℝ} {q : WithTop ℝ} (y : ℝ) :
    y ∈ X5 vl R p q ↔ y ∈ X0_5 vl R p q := (List.perm_insertionSort _ _).mem_iff

lemma X5_sorted (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (X5 vl R p q).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _

lemma mem_X5_bounds {vl : List (ℝ × ℝ)} {R : ℝ} {p : WithBot ℝ} {q : WithTop ℝ} {y : ℝ}
    (h : y ∈ X5 vl R p q) : lo5 p ≤ y ∧ y ≤ hi5 R q := by
  rw [mem_X5, X0_5, List.mem_filter] at h
  simpa using h.2

lemma mem_cands5 {vl : List (ℝ × ℝ)} {R : ℝ} {p : WithBot ℝ} {q : WithTop ℝ} {c : ℝ}
    (h : c ∈ cands5 vl R p q) : InOpen p q c ∧ lo5 p ≤ c ∧ c ≤ hi5 R q := by
  unfold cands5 at h
  rw [List.mem_filter] at h
  obtain ⟨h1, h2⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨h2, ?_⟩
  rcases List.mem_append.1 h1 with h | h
  · exact mem_X5_bounds h
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 h
    have ha := mem_X5_bounds (List.of_mem_zip hab).1
    have hb := mem_X5_bounds (List.mem_of_mem_tail (List.of_mem_zip hab).2)
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma mem_voterList (I : IntInstance) {v : ℕ} (hv : v ∈ I.Pv) :
    ((v : ℝ), ((I.F v : ℕ) : ℝ)) ∈ voterList I := by
  unfold voterList
  exact List.mem_map.2 ⟨v, (Finset.mem_sort _).2 hv, rfl⟩

lemma thr5 (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ) (z : ℝ) (hzo : InOpen p q z)
    (a b : ℝ) (hab : (a, b) ∈ (X5 (voterList I) (I.R : ℝ) p q).zip (X5 (voterList I) (I.R : ℝ) p q).tail)
    (v : ℕ) (hv : v ∈ I.Pv) (e : ℝ) (he : p = (e : WithBot ℝ) ∨ q = (e : WithTop ℝ)) :
    2 * (v : ℝ) - e ≤ a ∨ b ≤ 2 * (v : ℝ) - e := by
  set vl := voterList I
  set R : ℝ := ((I.R : ℕ) : ℝ)
  have haX := (List.of_mem_zip hab).1
  have hbX := List.mem_of_mem_tail (List.of_mem_zip hab).2
  have ha := mem_X5_bounds haX
  have hb := mem_X5_bounds hbX
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hvR : (v : ℝ) ≤ R := Nat.cast_le.2 (I.Pv_le v hv)
  -- position of `e` relative to the ends
  have hel : ∀ x0 : ℝ, p = (x0 : WithBot ℝ) → x0 ≤ e := by
    intro x0 hx0
    rcases he with he | he
    · rw [hx0] at he; exact le_of_eq (WithBot.coe_injective he)
    · have h1 : x0 < z := by rw [hx0] at hzo; exact WithBot.coe_lt_coe.1 hzo.1
      have h2 : z < e := by rw [he] at hzo; exact WithTop.coe_lt_coe.1 hzo.2
      linarith
  have heh : ∀ y0 : ℝ, q = (y0 : WithTop ℝ) → e ≤ y0 := by
    intro y0 hy0
    rcases he with he | he
    · have h1 : e < z := by rw [he] at hzo; exact WithBot.coe_lt_coe.1 hzo.1
      have h2 : z < y0 := by rw [hy0] at hzo; exact WithTop.coe_lt_coe.1 hzo.2
      linarith
    · rw [hy0] at he; exact le_of_eq (WithTop.coe_injective he).symm
  by_cases hin : lo5 p ≤ v ∧ (v : ℝ) ≤ hi5 R q
  · by_cases htin : lo5 p ≤ 2 * (v : ℝ) - e ∧ 2 * (v : ℝ) - e ≤ hi5 R q
    · have hvin : ((v : ℝ), ((I.F v : ℕ) : ℝ)) ∈ inside5 vl R p q := by
        unfold inside5
        rw [List.mem_filter]
        exact ⟨mem_voterList I hv, by simpa using hin⟩
      have htX : 2 * (v : ℝ) - e ∈ X5 vl R p q := by
        rw [mem_X5, X0_5, List.mem_filter]
        refine ⟨?_, by simpa using htin⟩
        apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
        rcases he with he | he
        · subst he
          apply List.mem_append_left
          exact List.mem_map.2 ⟨((v : ℝ), ((I.F v : ℕ) : ℝ)), hvin, rfl⟩
        · subst he
          apply List.mem_append_right
          exact List.mem_map.2 ⟨((v : ℝ), ((I.F v : ℕ) : ℝ)), hvin, rfl⟩
      exact sorted_consec _ (X5_sorted vl R p q) a b hab _ htX
    · rw [not_and_or, not_le, not_le] at htin
      rcases htin with h | h
      · left; linarith [ha.1]
      · right; linarith [hb.2]
  · rw [not_and_or, not_le, not_le] at hin
    rcases hin with h | h
    · left
      cases p using WithBot.recBotCoe with
      | bot => simp [lo5] at h; linarith
      | coe x0 =>
        have := hel x0 rfl
        simp only [lo5, botElim_coe', id] at h ha
        linarith [ha.1]
    · right
      cases q using WithTop.recTopCoe with
      | top => simp [hi5] at h; linarith
      | coe y0 =>
        have := heh y0 rfl
        simp only [hi5, topElim_coe', id] at h hb
        linarith [hb.2]

lemma cover5 (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ) (z : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) I.R) (hzo : InOpen p q z) :
    ∃ c ∈ cands5 (voterList I) (I.R : ℝ) p q, utilTriple I.μ p z q = utilTriple I.μ p c q := by
  set vl := voterList I
  set R : ℝ := ((I.R : ℕ) : ℝ)
  have hzlo : lo5 p ≤ z := by
    cases p using WithBot.recBotCoe with
    | bot => exact hz.1
    | coe x0 => exact (WithBot.coe_lt_coe.1 hzo.1).le
  have hzhi : z ≤ hi5 R q := by
    cases q using WithTop.recTopCoe with
    | top => exact hz.2
    | coe y0 => exact (WithTop.coe_lt_coe.1 hzo.2).le
  have hloX : lo5 p ∈ X5 vl R p q := by
    rw [mem_X5, X0_5, List.mem_filter]
    refine ⟨List.mem_cons_self, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> linarith
  have hhiX : hi5 R q ∈ X5 vl R p q := by
    rw [mem_X5, X0_5, List.mem_filter]
    refine ⟨List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> linarith
  rcases sorted_gap _ (X5_sorted vl R p q) z ⟨_, hloX, hzlo⟩ ⟨_, hhiX, hzhi⟩ with
    hzX | ⟨⟨a, b⟩, hab, h1, h2⟩
  · refine ⟨z, ?_, rfl⟩
    unfold cands5
    rw [List.mem_filter]
    refine ⟨List.mem_append_left _ hzX, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact hzo
  · simp only at h1 h2
    have haX := (List.of_mem_zip hab).1
    have hbX := List.mem_of_mem_tail (List.of_mem_zip hab).2
    have ha := mem_X5_bounds haX
    have hb := mem_X5_bounds hbX
    have hcin : (a + b) / 2 ∈ cands5 vl R p q := by
      unfold cands5
      rw [List.mem_filter]
      refine ⟨List.mem_append_right _ (List.mem_map.2 ⟨(a, b), hab, rfl⟩), ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · cases p using WithBot.recBotCoe with
        | bot => exact WithBot.bot_lt_coe _
        | coe x0 =>
          simp only [lo5, botElim_coe', id] at ha
          exact WithBot.coe_lt_coe.2 (by linarith [ha.1])
      · cases q using WithTop.recTopCoe with
        | top => exact WithTop.coe_lt_top _
        | coe y0 =>
          simp only [hi5, topElim_coe', id] at hb
          exact WithTop.coe_lt_coe.2 (by linarith [hb.2])
    refine ⟨(a + b) / 2, hcin, ?_⟩
    rw [utilTriple_int, utilTriple_int]
    apply Finset.sum_congr rfl
    intro v hv
    congr 1
    apply wt_congr
    · intro e he
      exact sameSide_of ⟨h1, h2⟩ ⟨by linarith, by linarith⟩
        (thr5 I p q z hzo a b hab v hv e (Or.inl he))
    · intro e he
      exact sameSide_of ⟨h1, h2⟩ ⟨by linarith, by linarith⟩
        (thr5 I p q z hzo a b hab v hv e (Or.inr he))

/-- **Lemma 5**: `best-u(p, q)` computed by `bestResp3` bounds every utility over
`(p, q) ∩ [0, R]` and is either `0` or attained there. -/
theorem lemma5_spec (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ)
    (hp : ∀ a : ℝ, p = (a : WithBot ℝ) → 0 ≤ a) (hq : ∀ b : ℝ, q = (b : WithTop ℝ) → b ≤ I.R) :
    (∀ z ∈ Set.Icc (0 : ℝ) I.R, InOpen p q z →
      utilTriple I.μ p z q ≤ (bestU3C (voterList I) I.R p q).val) ∧
    ((bestU3C (voterList I) I.R p q).val = 0 ∨
      ∃ z ∈ Set.Icc (0 : ℝ) I.R, InOpen p q z ∧
        utilTriple I.μ p z q = (bestU3C (voterList I) I.R p q).val) := by
  set vl := voterList I
  set R : ℝ := ((I.R : ℕ) : ℝ)
  have hlo : 0 ≤ lo5 p := by
    cases p using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe x0 => exact hp x0 rfl
  have hhi : hi5 R q ≤ R := by
    cases q using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe y0 => exact hq y0 rfl
  have hval : ∀ c ∈ cands5 vl R p q, (util3C vl p c q).val = utilTriple I.μ p c q :=
    fun c hc => util3C_val I p c q (mem_cands5 hc).1.1 (mem_cands5 hc).1.2
  have hAB := argmax_scored (cands5 vl R p q) (fun z => (util3C vl p z q).val)
  simp only at hAB
  obtain ⟨hA, hB⟩ := hAB
  rw [bestU3C_eq]
  constructor
  · intro z hz hzo
    obtain ⟨c, hc, he⟩ := cover5 I p q z hz hzo
    rw [he, ← hval c hc]
    exact hA c hc
  · rcases hB with h | ⟨c, hc, he⟩
    · exact Or.inl h
    · right
      have hcb := mem_cands5 hc
      refine ⟨c, ⟨by linarith [hcb.2.1], by linarith [hcb.2.2]⟩, hcb.1, ?_⟩
      rw [← hval c hc]; exact he

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma bestResp3_eq (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestResp3 vl R p q).val = (argmaxC ((cands5 vl R p q).map fun z =>
      ((util3C vl p z q).val, z))).val := by
  cases p using WithBot.recBotCoe <;> cases q using WithTop.recTopCoe <;>
    simp only [bestResp3, bind_val', pure_val', filterL_val, mapL_val, sortC_val, cands5, X5,
      X0_5, inside5, lo5, hi5, botElim_bot', botElim_coe', topElim_top', topElim_coe', le, add, div,
      mul, sub, ltBot, ltTop] <;> rfl

lemma filterL_cost {α : Type} (l : List α) (p : α → Counted Bool) (B : ℕ)
    (h : ∀ a ∈ l, (p a).cost ≤ B) : (filterL l p).cost ≤ l.length * B := by
  induction l with
  | nil => simp [filterL]
  | cons a l ih =>
    simp only [filterL, bind_cost', pure_cost', List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma filterL_length {α : Type} (l : List α) (p : α → Counted Bool) :
    (filterL l p).val.length ≤ l.length := by
  rw [filterL_val]; exact List.length_filter_le _ _

lemma mapL_length {α β : Type} (l : List α) (f : α → Counted β) :
    (mapL l f).val.length = l.length := by
  rw [mapL_val, List.length_map]

lemma insertC_cost (x : ℝ) (l : List ℝ) : (insertC x l).cost ≤ l.length := by
  induction l with
  | nil => simp [insertC]
  | cons y ys ih =>
    by_cases h : x ≤ y
    · simp [insertC, bind_cost', le, h]
    · simp only [insertC, bind_cost', le, h, decide_false, Bool.false_eq_true, if_false, pure_cost',
        List.length_cons]
      omega

lemma sortC_length (l : List ℝ) : (sortC l).val.length = l.length := by
  rw [sortC_val, List.length_insertionSort]

lemma sortC_cost (l : List ℝ) : (sortC l).cost ≤ l.length * l.length := by
  induction l with
  | nil => simp [sortC]
  | cons x xs ih =>
    simp only [sortC, bind_cost', List.length_cons]
    have h1 := insertC_cost x (sortC xs).val
    rw [sortC_length] at h1
    nlinarith

lemma argmaxC_cost (l : List (ℝ × ℝ)) : (argmaxC l).cost ≤ l.length := by
  induction l with
  | nil => simp [argmaxC]
  | cons a l ih =>
    simp only [argmaxC, bind_cost', List.length_cons]
    rcases h : (argmaxC l).val with _ | b
    · simp; omega
    · simp [le]; omega

lemma util3C_cost (vl : List (ℝ × ℝ)) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (util3C vl l z r).cost ≤ 6 * vl.length + 4 := by
  unfold util3C
  simp only [bind_cost', sumL]
  have hlo : (botElim l (pure (none : Option ℝ)) (fun x => do
      let s ← add x z
      let a ← div s 2
      pure (some a))).cost ≤ 2 := by
    cases l using WithBot.recBotCoe <;> simp [add, div]
  have hhi : (topElim r (pure (none : Option ℝ)) (fun y => do
      let s ← add z y
      let b ← div s 2
      pure (some b))).cost ≤ 2 := by
    cases r using WithTop.recTopCoe <;> simp [add, div]
  refine le_trans (add_le_add hlo (add_le_add hhi (add_le_add (mapL_cost vl _ 5 ?_) le_rfl))) ?_
  · intro v _
    generalize (botElim l (pure (none : Option ℝ)) (fun x => do
      let s ← add x z
      let a ← div s 2
      pure (some a))).val = lo
    generalize (topElim r (pure (none : Option ℝ)) (fun y => do
      let s ← add z y
      let b ← div s 2
      pure (some b))).val = hi
    rcases lo with _ | a <;> rcases hi with _ | b <;>
      simp only [bind_cost', bind_val', pure_cost', pure_val', lt, eq] <;> (try split_ifs) <;>
      (try simp only [div, pure_cost']) <;> omega
  · rw [mapL_length]; omega

lemma bind_le {α β : Type} {x : Counted α} {f : α → Counted β} (P : α → Prop) {a b : ℕ}
    (hx : x.cost ≤ a) (hP : P x.val) (hf : ∀ v, P v → (f v).cost ≤ b) : (x >>= f).cost ≤ a + b := by
  simp only [bind_cost']
  have := hf _ hP
  omega

lemma bestResp3_cost (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestResp3 vl R p q).cost ≤ 2 * vl.length + (2 * vl.length + (2 * vl.length +
      (2 * (2 * vl.length + 2) + ((2 * vl.length + 2) * (2 * vl.length + 2) +
      (2 * (2 * vl.length + 2) + (2 * (4 * vl.length + 4) +
      ((4 * vl.length + 4) * (6 * vl.length + 4) + (4 * vl.length + 4)))))))) := by
  set n := vl.length with hn
  unfold bestResp3
  dsimp only
  refine bind_le (fun l : List (ℝ × ℝ) => l.length ≤ n)
    (le_trans (filterL_cost vl _ 2 ?_) (le_of_eq (mul_comm _ _))) (filterL_length _ _)
    (fun inside hin => ?_)
  · intro v _; simp [le]
  refine bind_le (fun l : List ℝ => l.length ≤ n) ?_ ?_ (fun rl hrl => ?_)
  · cases p using WithBot.recBotCoe with
    | bot => simp
    | coe x =>
      simp only [botElim_coe']
      refine le_trans (mapL_cost inside _ 2 (fun v _ => by simp [mul, sub])) ?_
      nlinarith
  · cases p using WithBot.recBotCoe with
    | bot => simp
    | coe x => simp only [botElim_coe', mapL_length]; exact hin
  refine bind_le (fun l : List ℝ => l.length ≤ n) ?_ ?_ (fun rr hrr => ?_)
  · cases q using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      simp only [topElim_coe']
      refine le_trans (mapL_cost inside _ 2 (fun v _ => by simp [mul, sub])) ?_
      nlinarith
  · cases q using WithTop.recTopCoe with
    | top => simp
    | coe y => simp only [topElim_coe', mapL_length]; exact hin
  refine bind_le (fun l : List ℝ => l.length ≤ 2 * n + 2)
    (le_trans (filterL_cost _ _ 2 (fun v _ => by simp [le])) ?_) ?_ (fun X0 hX0 => ?_)
  · simp only [List.length_cons, List.length_append]; omega
  · refine le_trans (filterL_length _ _) ?_
    simp only [List.length_cons, List.length_append]; omega
  refine bind_le (fun l : List ℝ => l.length ≤ 2 * n + 2)
    (le_trans (sortC_cost X0) (Nat.mul_le_mul hX0 hX0)) (by rw [sortC_length]; exact hX0)
    (fun X hX => ?_)
  have hzip : (X.zip X.tail).length ≤ 2 * n + 2 := by
    rw [List.length_zip]; exact le_trans (min_le_left _ _) hX
  refine bind_le (fun l : List ℝ => l.length ≤ 2 * n + 2)
    (le_trans (mapL_cost _ _ 2 (fun v _ => by simp [add, div])) (by nlinarith))
    (by rw [mapL_length]; exact hzip) (fun mids hmids => ?_)
  refine bind_le (fun l : List ℝ => l.length ≤ 4 * n + 4)
    (le_trans (filterL_cost _ _ 2 (fun v _ => by simp [ltBot, ltTop])) ?_) ?_
    (fun cands hc => ?_)
  · rw [List.length_append]; nlinarith
  · refine le_trans (filterL_length _ _) ?_
    rw [List.length_append]; omega
  refine bind_le (fun l : List (ℝ × ℝ) => l.length ≤ 4 * n + 4)
    (le_trans (mapL_cost _ _ (6 * n + 4) (fun v _ => by
      simp only [bind_cost', pure_cost', add_zero]; exact util3C_cost vl p v q)) (by nlinarith))
    (by rw [mapL_length]; exact hc) (fun scored hs => ?_)
  exact le_trans (argmaxC_cost scored) hs

lemma voterList_length (I : IntInstance) : (voterList I).length = I.Pv.card := by
  simp [voterList]

lemma mem_cands5_Pc (I : IntInstance) {p : WithBot ℝ} {q : WithTop ℝ}
    (hp : ∀ a : ℝ, p = (a : WithBot ℝ) → a ∈ I.Pc) (hq : ∀ b : ℝ, q = (b : WithTop ℝ) → b ∈ I.Pc)
    {c : ℝ} (hc : c ∈ cands5 (voterList I) (I.R : ℝ) p q) : c ∈ I.Pc ∧ InOpen p q c := by
  have h := mem_cands5 hc
  refine ⟨⟨?_, ?_⟩, h.1⟩
  · have : 0 ≤ lo5 p := by
      cases p using WithBot.recBotCoe with
      | bot => exact le_rfl
      | coe x0 => exact (hp x0 rfl).1
    linarith [h.2.1]
  · have : hi5 (I.R : ℝ) q ≤ I.R := by
      cases q using WithTop.recTopCoe with
      | top => exact le_rfl
      | coe y0 => exact (hq y0 rfl).2
    linarith [h.2.2]

theorem lemma_5' : ∃ C : ℝ, ∃ k : ℕ, ∀ (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ),
    (∀ a : ℝ, p = (a : WithBot ℝ) → a ∈ I.Pc) → (∀ b : ℝ, q = (b : WithTop ℝ) → b ∈ I.Pc) →
    (∀ a b : ℝ, p = (a : WithBot ℝ) → q = (b : WithTop ℝ) → a < b) →
      ((lemma5Proc I p q).val = none ↔ ∀ z ∈ I.Pc, ¬ InOpen p q z) ∧
      (∀ v z : ℝ, (lemma5Proc I p q).val = some (v, z) →
        z ∈ I.Pc ∧ InOpen p q z ∧ v = utilTriple I.μ p z q ∧ BestUBound I.μ I.Pc p q v) ∧
      ((lemma5Proc I p q).cost : ℝ) ≤ C * ((I.Pv.card : ℝ) + 1) ^ k := by
  refine ⟨100, 2, fun I p q hp hq _ => ?_⟩
  have hval : (lemma5Proc I p q).val = (argmaxC ((cands5 (voterList I) (I.R : ℝ) p q).map fun z =>
      ((util3C (voterList I) p z q).val, z))).val := by
    simp only [lemma5Proc, bind_val', voterListC]
    exact bestResp3_eq _ _ _ _
  have hu : ∀ c ∈ cands5 (voterList I) (I.R : ℝ) p q,
      (util3C (voterList I) p c q).val = utilTriple I.μ p c q :=
    fun c hc => util3C_val I p c q (mem_cands5 hc).1.1 (mem_cands5 hc).1.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hval]
    constructor
    · intro h z hz hzo
      obtain ⟨c, hc, -⟩ := cover5 I p q z hz hzo
      rcases argmaxC_val ((cands5 (voterList I) (I.R : ℝ) p q).map fun z =>
          ((util3C (voterList I) p z q).val, z)) with ⟨h1, -⟩ | ⟨a, -, h2, -⟩
      · rw [List.map_eq_nil_iff] at h1; rw [h1] at hc; simp at hc
      · rw [h2] at h; simp at h
    · intro h
      have hnil : cands5 (voterList I) (I.R : ℝ) p q = [] := by
        rcases hcl : cands5 (voterList I) (I.R : ℝ) p q with _ | ⟨c, l⟩
        · rfl
        · exfalso
          have hc : c ∈ cands5 (voterList I) (I.R : ℝ) p q := by rw [hcl]; simp
          obtain ⟨h1, h2⟩ := mem_cands5_Pc I hp hq hc
          exact h c h1 h2
      rw [hnil]; rfl
  · intro v z hvz
    rw [hval] at hvz
    rcases argmaxC_val ((cands5 (voterList I) (I.R : ℝ) p q).map fun z =>
        ((util3C (voterList I) p z q).val, z)) with ⟨-, h2⟩ | ⟨a, ha, h2, hmax⟩
    · rw [h2] at hvz; simp at hvz
    · rw [h2] at hvz
      obtain rfl := Option.some.inj hvz
      obtain ⟨c, hc, hca⟩ := List.mem_map.1 ha
      simp only [Prod.mk.injEq] at hca
      obtain ⟨rfl, rfl⟩ := hca
      obtain ⟨h1, h3⟩ := mem_cands5_Pc I hp hq hc
      refine ⟨h1, h3, hu c hc, ?_⟩
      intro z' hz' hz'o
      obtain ⟨c', hc', he⟩ := cover5 I p q z' hz' hz'o
      rw [he, ← hu c' hc']
      exact hmax _ (List.mem_map.2 ⟨c', hc', rfl⟩)
  · have h1 := bestResp3_cost (voterList I) (I.R : ℝ) p q
    rw [voterList_length] at h1
    have h2 : (lemma5Proc I p q).cost = I.Pv.card + (bestResp3 (voterList I) (I.R : ℝ) p q).cost := by
      simp only [lemma5Proc, bind_cost', voterListC]
    have h3 : (lemma5Proc I p q).cost ≤ 100 * (I.Pv.card + 1) ^ 2 := by
      rw [h2]; nlinarith
    have h4 : ((lemma5Proc I p q).cost : ℝ) ≤ ((100 * (I.Pv.card + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h3
    have h5 : ((100 * (I.Pv.card + 1) ^ 2 : ℕ) : ℝ) = 100 * ((I.Pv.card : ℝ) + 1) ^ 2 := by
      push_cast; ring
    rw [h5] at h4
    exact h4

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma powTwo_val (m : ℕ) : (powTwo m).val = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [powTwo, bind_val', mul, ih, pow_succ]

lemma mem_chiC (R m : ℕ) (y : ℝ) : y ∈ (chiC R m).val ↔ y ∈ chi R m := by
  simp only [chiC, bind_val', pure_val', mapL_val, powTwo_val, List.mem_flatten, List.mem_map,
    List.mem_flatMap, List.mem_range, filterL_val, List.mem_filter, add, sub, div, le,
    Bool.and_eq_true, decide_eq_true_eq]
  unfold chi chiSet
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨L, ⟨⟨x, k⟩, ⟨x', hx', k', hk', hxk⟩, rfl⟩, hy⟩
    simp only [Prod.mk.injEq] at hxk
    obtain ⟨rfl, rfl⟩ := hxk
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
      decide_eq_true_eq] at hy
    refine ⟨⟨x', by omega, k', by omega, ?_⟩, ?_⟩
    · rcases hy.1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    · exact hy.2
  · rintro ⟨⟨x, hx, k, hk, hy⟩, hy0, hyR⟩
    refine ⟨_, ⟨(x, k), ⟨x, by omega, k, by omega, rfl⟩, rfl⟩, ?_⟩
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hy, hy0, hyR⟩

lemma chi_sub (R m : ℕ) {y : ℝ} (h : y ∈ chi R m) : y ∈ Set.Icc (0 : ℝ) R := h.2

lemma bestU3C_spec (I : IntInstance) (p : WithBot ℝ) (q : WithTop ℝ)
    (hp : ∀ a : ℝ, p = (a : WithBot ℝ) → a ∈ Set.Icc (0 : ℝ) I.R)
    (hq : ∀ b : ℝ, q = (b : WithTop ℝ) → b ∈ Set.Icc (0 : ℝ) I.R) :
    0 ≤ (bestU3C (voterList I) I.R p q).val ∧
    ∀ v : ℝ, 0 ≤ v → ((bestU3C (voterList I) I.R p q).val ≤ v ↔
      BestUBound I.μ (Set.Icc (0 : ℝ) I.R) p q v) := by
  obtain ⟨h1, h2⟩ := lemma5_spec I p q (fun a ha => (hp a ha).1) (fun b hb => (hq b hb).2)
  constructor
  · rcases h2 with h | ⟨z, _, hzo, he⟩
    · rw [h]
    · rw [← he]
      have := utilTriple_nonneg I.toVM hzo.1 hzo.2
      simpa using this
  · intro v hv
    constructor
    · intro hB z hz hzo
      exact le_trans (h1 z hz hzo) hB
    · intro hB
      rcases h2 with h | ⟨z, hz, hzo, he⟩
      · rw [h]; exact hv
      · rw [← he]; exact hB z hz hzo

/-- The table specification run by `decideSec3`. -/
def spec3 (I : IntInstance) (m : ℕ) : DPSpec where
  pos := (chiC I.R m).val
  vals := (valsC (chiC I.R m).val (util3C (voterList I))).val ++
    (mapL ((leftDom (chiC I.R m).val).flatMap fun l => (rightDom (chiC I.R m).val).map fun r => (l, r))
      (fun lr => bestU3C (voterList I) (I.R : ℝ) lr.1 lr.2)).val
  cell := cellC1 (util3C (voterList I)) (bestU3C (voterList I) (I.R : ℝ))
  link := linkC2

lemma decideSec3_val_eq (I : IntInstance) (m : ℕ) :
    (decideSec3 I m).val = (finalTest (spec3 I m) m).val := by
  simp only [decideSec3, bind_val', voterListC]
  rfl

lemma spec3_cell (I : IntInstance) (m : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ)
    (hlP : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ {x : ℝ | x ∈ (chiC I.R m).val})
    (hsP : s ∈ {x : ℝ | x ∈ (chiC I.R m).val})
    (hrP : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ {x : ℝ | x ∈ (chiC I.R m).val}) (hmd : 0 ≤ md) :
    ((spec3 I m).cell l s r mu md).val = true ↔
      CellSem I.toVM.μ (Set.Icc (0 : ℝ) I.R) 0 l s r mu md := by
  have hl' : ∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ Set.Icc (0 : ℝ) I.R :=
    fun a ha => ((mem_chiC _ _ _).1 (hlP a ha)).2
  have hs' : s ∈ Set.Icc (0 : ℝ) I.R := ((mem_chiC _ _ _).1 hsP).2
  have hr' : ∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ Set.Icc (0 : ℝ) I.R :=
    fun a ha => ((mem_chiC _ _ _).1 (hrP a ha)).2
  have hsl : ∀ a : ℝ, (s : WithBot ℝ) = (a : WithBot ℝ) → a ∈ Set.Icc (0 : ℝ) I.R :=
    fun a ha => (WithBot.coe_injective ha) ▸ hs'
  have hsr : ∀ a : ℝ, (s : WithTop ℝ) = (a : WithTop ℝ) → a ∈ Set.Icc (0 : ℝ) I.R :=
    fun a ha => (WithTop.coe_injective ha) ▸ hs'
  simp only [spec3]
  rw [cellC1_val]
  unfold CellSem
  simp only [sub_zero, add_zero, IntInstance.toVM_μ]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [util3C_val I l s r h1 h2] at h4 h5
    have hu := utilTriple_nonneg I.toVM h1 h2
    simp only [IntInstance.toVM_μ] at hu
    exact ⟨h1, h2, h3, ((bestU3C_spec I l r hl' hr').2 _ hu).1 h4, h5,
      ((bestU3C_spec I l _ hl' hsr).2 md hmd).1 h6, ((bestU3C_spec I _ r hsl hr').2 md hmd).1 h7⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [util3C_val I l s r h1 h2]
    have hu := utilTriple_nonneg I.toVM h1 h2
    simp only [IntInstance.toVM_μ] at hu
    exact ⟨h1, h2, h3, ((bestU3C_spec I l r hl' hr').2 _ hu).2 h4, h5,
      ((bestU3C_spec I l _ hl' hsr).2 md hmd).2 h6, ((bestU3C_spec I _ r hsl hr').2 md hmd).2 h7⟩

lemma spec3_vals_nonneg (I : IntInstance) (m : ℕ) : ∀ x ∈ (spec3 I m).vals, 0 ≤ x := by
  intro x hx
  simp only [spec3, List.mem_append] at hx
  rcases hx with hx | hx
  · rw [mem_valsC] at hx
    obtain ⟨l, z, r, -, -, -, hlz, hzr, rfl⟩ := hx
    rw [util3C_val I l z r hlz hzr]
    have := utilTriple_nonneg I.toVM hlz hzr
    simpa using this
  · rw [mapL_val, List.mem_map] at hx
    obtain ⟨⟨l, r⟩, hlr, rfl⟩ := hx
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hlr
    obtain ⟨l', hl', r', hr', rfl, rfl⟩ := hlr
    rw [mem_leftDom] at hl'
    rw [mem_rightDom] at hr'
    exact (bestU3C_spec I l' r' (fun a ha => ((mem_chiC _ _ _).1 (hl' a ha)).2)
      (fun a ha => ((mem_chiC _ _ _).1 (hr' a ha)).2)).1

/-- An equilibrium against deviations in `Q` yields a witness of the final test whose `min-u` and
`max-d` are both the minimum utility. -/
theorem RHS_of_PNE {R : ℝ} (V : VoterMeasure R) (P Q : Set ℝ) (S : Finset ℝ)
    (hSP : (↑S : Set ℝ) ⊆ P) (hne : S.Nonempty) (h : IsPNE V.μ Q S) :
    ∃ s1 ∈ S, RHSPred V.μ Q P 0 (S.card - 1) ⊥ (S.min' hne) (rightNbr S (S.min' hne))
      (utilSet V.μ S s1) (utilSet V.μ S s1) := by
  obtain ⟨s1, hs1, hmin⟩ := Finset.exists_min_image S (fun s => utilSet V.μ S s) hne
  set mu := utilSet V.μ S s1
  have hdev : ∀ z ∈ Q, z ∉ S → utilSet V.μ (insert z S) z ≤ mu := by
    intro z hzQ hzS
    have h1 := utilSet_insert_anti V (Finset.erase_subset s1 S) z
    have h2 := h s1 hs1 z hzQ hzS
    linarith
  refine ⟨s1, hs1, by linarith, S, hSP, by have := hne.card_pos; omega,
    (min_eq_coe_iff S _).2 ⟨S.min'_mem hne, fun b hb => S.min'_le b hb⟩, rfl, ?_, ?_, ?_⟩
  · simp only [botSet_bot, Finset.union_empty, add_zero]
    intro t ht z hzQ ⟨hz1, hz2⟩
    by_cases hzt : z = t
    · subst hzt; exact le_rfl
    · have hzS : z ∉ S := by
        intro hzS
        rcases lt_or_gt_of_ne hzt with hh | hh
        · have := lt_of_le_of_lt (leftNbr_le S t hzS hh) hz1; exact lt_irrefl _ this
        · have := lt_of_lt_of_le hz2 (rightNbr_le S t hzS hh); exact lt_irrefl _ this
      have := h t ht z hzQ hzS
      obtain ⟨e1, e2⟩ := nbrs_erase_between S ht hz1 hz2
      rw [utilSet_insert_self, e1, e2] at this
      exact this
  · simp only [botSet_bot, Finset.union_empty]
    intro t ht; exact hmin t ht
  · simp only [botSet_bot, Finset.union_empty]
    intro z hz _ hzS
    exact hdev z hz hzS

/-- **Correctness part of Theorem 5.** -/
theorem decideSec3_val (I : IntInstance) (m : ℕ) (hm : 1 ≤ m) :
    (decideSec3 I m).val = true ↔ ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S := by
  rw [decideSec3_val_eq, finalTest_val _ m hm]
  set D := spec3 I m
  set Pset : Set ℝ := {x : ℝ | x ∈ (chiC I.R m).val}
  have hPsub : Pset ⊆ I.Pc := fun x hx => ((mem_chiC _ _ _).1 hx).2
  have hcore := core_LsemP I.toVM D Pset (Set.Icc (0 : ℝ) I.R) 0 (fun x => Iff.rfl)
    (spec3_vals_nonneg I m)
    (fun l s r mu md hl hs hr hmd => spec3_cell I m l s r mu md hl hs hr hmd)
    (fun mu md mu' md' => linkC2_iff mu md mu' md')
  constructor
  · rintro ⟨s1, hs1, s2, hs2, mu, hmu, md, hmd, hL⟩
    have hs2' : ∀ a : ℝ, s2 = (a : WithTop ℝ) → a ∈ Pset := (mem_rightDom _ _).1 hs2
    have := (hcore (m - 1) ⊥ s1 s2 mu md (fun a ha => absurd ha (WithBot.bot_ne_coe)) hs1 hs2'
      (WithBot.bot_lt_coe s1) hmu hmd).1 hL
    obtain ⟨S, hS1, hS2⟩ := eps_of_RHS I.toVM _ _ 0 (m - 1) s1 s2 mu md this
    rw [Nat.sub_add_cancel hm] at hS1
    refine ⟨S, ⟨hS1.1.trans hPsub, hS1.2⟩, ?_⟩
    rw [isPNE_iff_eps]
    exact hS2
  · intro h
    obtain ⟨S, ⟨hSP, hcard⟩, hS, hchi⟩ := theorem_4' I m h
    have hne : S.Nonempty := by rw [← Finset.card_pos, hcard]; omega
    have hSP' : (↑S : Set ℝ) ⊆ Pset := fun x hx => (mem_chiC _ _ _).2 (hchi x hx)
    obtain ⟨s1, hs1, hR⟩ := RHS_of_PNE I.toVM Pset (Set.Icc (0 : ℝ) I.R) S hSP' hne hS
    rw [hcard] at hR
    have hmu : utilSet I.toVM.μ S s1 ∈ D.vals := by
      simp only [D, spec3, List.mem_append]
      left
      rw [mem_valsC]
      refine ⟨leftNbr S s1, s1, rightNbr S s1, ?_, hSP' hs1, ?_, leftNbr_lt S s1, lt_rightNbr S s1, ?_⟩
      · rw [mem_leftDom]; intro a ha; exact hSP' (leftNbr_mem ha).1
      · rw [mem_rightDom]; intro a ha; exact hSP' (rightNbr_mem ha).1
      · rw [util3C_val I _ _ _ (leftNbr_lt S s1) (lt_rightNbr S s1)]; rfl
    have hs2 : ∀ a : ℝ, rightNbr S (S.min' hne) = (a : WithTop ℝ) → a ∈ Pset :=
      fun a ha => hSP' (rightNbr_mem ha).1
    refine ⟨S.min' hne, hSP' (S.min'_mem hne), rightNbr S (S.min' hne), (mem_rightDom _ _).2 hs2,
      _, hmu, _, hmu, (hcore (m - 1) ⊥ _ _ _ _ (fun a ha => absurd ha (WithBot.bot_ne_coe))
        (hSP' (S.min'_mem hne)) hs2 (WithBot.bot_lt_coe _) hmu hmu).2 hR⟩

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma powTwo_cost (m : ℕ) : (powTwo m).cost = m := by
  induction m with
  | zero => rfl
  | succ n ih => simp [powTwo, bind_cost', mul, ih]

lemma flatten_map_length_le {α β : Type} (l : List α) (g : α → List β) (B : ℕ)
    (h : ∀ a ∈ l, (g a).length ≤ B) : (l.map g).flatten.length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    nlinarith

lemma chiPairs_length (R m : ℕ) :
    ((List.range (R + 1)).flatMap fun x => (List.range (2 * m + 1)).map fun k => (x, k)).length ≤
      (R + 1) * (2 * m + 1) := by
  refine le_trans (length_flatMap_le _ _ (2 * m + 1) (fun x _ => by simp)) ?_
  simp

lemma chiC_cost (R m : ℕ) : (chiC R m).cost ≤ m + (R + 1) * (2 * m + 1) * 7 := by
  unfold chiC
  simp only [bind_cost', pure_cost', add_zero, powTwo_cost]
  have := mapL_cost ((List.range (R + 1)).flatMap fun x => (List.range (2 * m + 1)).map fun k => (x, k))
    (fun xk => do
      let q ← div (xk.2 : ℝ) (powTwo m).val
      let a ← add (xk.1 : ℝ) q
      let b ← sub (xk.1 : ℝ) q
      filterL [a, b] (fun y => do
        let c ← le 0 y
        let d ← le y (R : ℝ)
        pure (c && d))) 7 (fun xk _ => by simp [div, add, sub, filterL, le])
  have h2 := chiPairs_length R m
  nlinarith

lemma chiC_length (R m : ℕ) : (chiC R m).val.length ≤ (R + 1) * (2 * m + 1) * 2 := by
  unfold chiC
  simp only [bind_val', pure_val', mapL_val]
  refine le_trans (flatten_map_length_le _ _ 2 (fun xk _ => ?_)) ?_
  · exact le_trans (filterL_length _ _) (by simp)
  · exact Nat.mul_le_mul_right 2 (chiPairs_length R m)

lemma chi_eq (R m : ℕ) : chi R m = {y : ℝ | y ∈ (chiC R m).val} := by
  ext y; exact (mem_chiC R m y).symm

lemma chi_finite (R m : ℕ) : (chi R m).Finite := by
  rw [chi_eq]; exact List.finite_toSet _

lemma chi_ncard_le (R m : ℕ) : (chi R m).ncard ≤ (chiC R m).val.length := by
  rw [chi_eq]
  have : {y : ℝ | y ∈ (chiC R m).val} = ↑((chiC R m).val.toFinset) := by ext y; simp
  rw [this, Set.ncard_coe_finset]
  exact List.toFinset_card_le _

lemma chi_ncard_ge (R m : ℕ) : R * (min (2 * m) (2 ^ m - 1) + 1) ≤ (chi R m).ncard := by
  set K := min (2 * m) (2 ^ m - 1)
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have hK : K < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  set T : Finset ℝ := (Finset.range R ×ˢ Finset.range (K + 1)).image
    (fun xk : ℕ × ℕ => (xk.1 : ℝ) + (xk.2 : ℝ) / 2 ^ m)
  have hinj : Set.InjOn (fun xk : ℕ × ℕ => (xk.1 : ℝ) + (xk.2 : ℝ) / 2 ^ m)
      ↑(Finset.range R ×ˢ Finset.range (K + 1)) := by
    rintro ⟨x, k⟩ hxk ⟨x', k'⟩ hxk' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hxk hxk'
    simp only at he
    have he' : ((x * 2 ^ m + k : ℕ) : ℝ) = ((x' * 2 ^ m + k' : ℕ) : ℝ) := by
      push_cast
      field_simp at he
      linarith
    have he'' : x * 2 ^ m + k = x' * 2 ^ m + k' := by exact_mod_cast he'
    have hk : k < 2 ^ m := by omega
    have hk' : k' < 2 ^ m := by omega
    have h1 : (x * 2 ^ m + k) / 2 ^ m = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]
    have h2 : (x' * 2 ^ m + k') / 2 ^ m = x' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hk', zero_add]
    have hx : x = x' := by rw [← h1, ← h2, he'']
    subst hx
    have : k = k' := by omega
    rw [this]
  have hcard : T.card = R * (K + 1) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]
  have hsub : (↑T : Set ℝ) ⊆ chi R m := by
    intro y hy
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range] at hy
    obtain ⟨⟨x, k⟩, ⟨hx, hk⟩, rfl⟩ := hy
    simp only at hx hk ⊢
    have hkK : k ≤ K := by omega
    have hk2 : (k : ℝ) / 2 ^ m < 1 := by
      rw [div_lt_one hpos]; exact_mod_cast (show k < 2 ^ m by omega)
    have hk0 : 0 ≤ (k : ℝ) / 2 ^ m := by positivity
    have hxR : (x : ℝ) + 1 ≤ R := by exact_mod_cast hx
    refine ⟨⟨x, by omega, k, le_trans hkK (min_le_left _ _), Or.inl rfl⟩, ?_, ?_⟩
    · positivity
    · linarith
  have := Set.ncard_le_ncard hsub (chi_finite R m)
  rw [Set.ncard_coe_finset, hcard] at this
  exact this

lemma chi_ncard_ge' (R m : ℕ) : R * (2 * m + 1) ≤ 2 * (chi R m).ncard := by
  have h := chi_ncard_ge R m
  have h2 : 2 * m + 1 ≤ 2 * (min (2 * m) (2 ^ m - 1) + 1) := by
    have := Nat.lt_two_pow_self (n := m)
    omega
  nlinarith

lemma bestU3C_cost (vl : List (ℝ × ℝ)) (R : ℝ) (p : WithBot ℝ) (q : WithTop ℝ) :
    (bestU3C vl R p q).cost ≤ 100 * (vl.length + 1) ^ 2 := by
  have := bestResp3_cost vl R p q
  simp only [bestU3C, bind_cost', pure_cost', add_zero]
  nlinarith

def pairs3 (P : List ℝ) : List (WithBot ℝ × WithTop ℝ) :=
  (leftDom P).flatMap fun l => (rightDom P).map fun r => (l, r)

lemma pairs3_length (P : List ℝ) : (pairs3 P).length ≤ (P.length + 1) * (P.length + 1) := by
  unfold pairs3
  refine le_trans (length_flatMap_le _ _ (P.length + 1) (fun l _ => by simp [rightDom_length])) ?_
  rw [leftDom_length]

lemma decideSec3_cost_eq (I : IntInstance) (m : ℕ) :
    (decideSec3 I m).cost = (chiC I.R m).cost + (I.Pv.card +
      ((valsC (chiC I.R m).val (util3C (voterList I))).cost +
      ((mapL (pairs3 (chiC I.R m).val) (fun lr => bestU3C (voterList I) (I.R : ℝ) lr.1 lr.2)).cost +
      (finalTest (spec3 I m) m).cost))) := by
  simp only [decideSec3, bind_cost', voterListC]
  rfl

/-- The arithmetic of the cost bound of Theorem 5. -/
lemma sec3_cost_bound (L n m T V Cv Cb F S0 Bc : ℕ) (hm : 1 ≤ m)
    (hT : T ≤ (L + 1) * (L * (L + 1))) (hV : V ≤ T + (L + 1) * (L + 1))
    (hCv : Cv ≤ T * (6 * n + 4 + 2)) (hCb : Cb ≤ (L + 1) * (L + 1) * (100 * (n + 1) ^ 2))
    (hBc : Bc ≤ 7 + (6 * n + 4) + 3 * (100 * (n + 1) ^ 2))
    (hF : F ≤ m * ((L + 1) * (L * ((L + 1) * (V * V))) * (Bc + 1 + (L + 1) * (V * (V * 5)))) + S0)
    (hS0 : S0 ≤ L * ((L + 1) * (V * V))) :
    n + (Cv + (Cb + F)) ≤ 2000 * m * (L + 1) ^ 16 * (n + 1) ^ 2 := by
  set W := L + 1 with hW
  set A := n + 1 with hA
  have hW1 : 1 ≤ W := by omega
  have hA1 : 1 ≤ A := by omega
  have hLW : L ≤ W := by omega
  have hpow : ∀ i j : ℕ, i ≤ j → W ^ i ≤ W ^ j := fun i j hij => Nat.pow_le_pow_right hW1 hij
  have hT' : T ≤ W ^ 3 := by
    calc T ≤ W * (L * W) := hT
      _ ≤ W * (W * W) := by gcongr
      _ = W ^ 3 := by ring
  have hV' : V ≤ 2 * W ^ 3 := by
    have : W * W ≤ W ^ 3 := by
      calc W * W = W ^ 2 := by ring
        _ ≤ W ^ 3 := hpow 2 3 (by norm_num)
    omega
  have hVV : V * V ≤ 4 * W ^ 6 := by
    calc V * V ≤ (2 * W ^ 3) * (2 * W ^ 3) := Nat.mul_le_mul hV' hV'
      _ = 4 * W ^ 6 := by ring
  have hcell : (L + 1) * (L * ((L + 1) * (V * V))) ≤ 4 * W ^ 9 := by
    calc (L + 1) * (L * ((L + 1) * (V * V))) ≤ W * (W * (W * (4 * W ^ 6))) := by gcongr
      _ = 4 * W ^ 9 := by ring
  have hinner : Bc + 1 + (L + 1) * (V * (V * 5)) ≤ 334 * A ^ 2 * W ^ 7 := by
    have e1 : (L + 1) * (V * (V * 5)) ≤ 20 * W ^ 7 := by
      calc (L + 1) * (V * (V * 5)) = 5 * (W * (V * V)) := by ring
        _ ≤ 5 * (W * (4 * W ^ 6)) := by gcongr
        _ = 20 * W ^ 7 := by ring
    have hAA : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have e2 : Bc + 1 ≤ 314 * A ^ 2 := by omega
    have e3 : 1 ≤ W ^ 7 := Nat.one_le_pow _ _ hW1
    have e4 : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA1
    have e5 : A ^ 2 ≤ A ^ 2 * W ^ 7 := Nat.le_mul_of_pos_right _ e3
    have e6 : W ^ 7 ≤ A ^ 2 * W ^ 7 := Nat.le_mul_of_pos_left _ e4
    have : 334 * A ^ 2 * W ^ 7 = 314 * (A ^ 2 * W ^ 7) + 20 * (A ^ 2 * W ^ 7) := by ring
    omega
  have hF' : F ≤ 1336 * m * W ^ 16 * A ^ 2 + 4 * W ^ 9 := by
    have hS0' : S0 ≤ 4 * W ^ 9 := by
      calc S0 ≤ L * ((L + 1) * (V * V)) := hS0
        _ ≤ W * (W * (4 * W ^ 6)) := by gcongr
        _ = 4 * W ^ 8 := by ring
        _ ≤ 4 * W ^ 9 := Nat.mul_le_mul_left 4 (hpow 8 9 (by norm_num))
    calc F ≤ m * ((L + 1) * (L * ((L + 1) * (V * V))) * (Bc + 1 + (L + 1) * (V * (V * 5)))) + S0 := hF
      _ ≤ m * (4 * W ^ 9 * (334 * A ^ 2 * W ^ 7)) + 4 * W ^ 9 := by gcongr
      _ = 1336 * m * W ^ 16 * A ^ 2 + 4 * W ^ 9 := by ring
  have hCv' : Cv ≤ 6 * A * W ^ 3 := by
    calc Cv ≤ T * (6 * n + 4 + 2) := hCv
      _ ≤ W ^ 3 * (6 * A) := by gcongr; omega
      _ = 6 * A * W ^ 3 := by ring
  have hCb' : Cb ≤ 100 * A ^ 2 * W ^ 2 := by
    calc Cb ≤ (L + 1) * (L + 1) * (100 * (n + 1) ^ 2) := hCb
      _ = 100 * A ^ 2 * W ^ 2 := by ring
  -- everything below `m W^16 A^2`
  have hmW : W ^ 16 * A ^ 2 ≤ m * W ^ 16 * A ^ 2 := by
    calc W ^ 16 * A ^ 2 = 1 * (W ^ 16 * A ^ 2) := by ring
      _ ≤ m * (W ^ 16 * A ^ 2) := Nat.mul_le_mul_right _ hm
      _ = m * W ^ 16 * A ^ 2 := by ring
  have b1 : n ≤ W ^ 16 * A ^ 2 := by
    have h1 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h2 : A ^ 2 ≤ W ^ 16 * A ^ 2 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hW1)
    omega
  have b2 : 6 * A * W ^ 3 ≤ 6 * (W ^ 16 * A ^ 2) := by
    have : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have := hpow 3 16 (by norm_num)
    calc 6 * A * W ^ 3 ≤ 6 * A ^ 2 * W ^ 16 := by gcongr
      _ = 6 * (W ^ 16 * A ^ 2) := by ring
  have b3 : 100 * A ^ 2 * W ^ 2 ≤ 100 * (W ^ 16 * A ^ 2) := by
    have := hpow 2 16 (by norm_num)
    calc 100 * A ^ 2 * W ^ 2 ≤ 100 * A ^ 2 * W ^ 16 := by gcongr
      _ = 100 * (W ^ 16 * A ^ 2) := by ring
  have b4 : 4 * W ^ 9 ≤ 4 * (W ^ 16 * A ^ 2) := by
    have := hpow 9 16 (by norm_num)
    have : 1 ≤ A ^ 2 := Nat.one_le_pow _ _ hA1
    have h9 : W ^ 9 ≤ W ^ 16 := hpow 9 16 (by norm_num)
    have h16 : W ^ 16 ≤ W ^ 16 * A ^ 2 := Nat.le_mul_of_pos_right _ this
    omega
  have : 1336 * m * W ^ 16 * A ^ 2 = 1336 * (m * W ^ 16 * A ^ 2) := by ring
  have : 2000 * m * W ^ 16 * A ^ 2 = 2000 * (m * W ^ 16 * A ^ 2) := by ring
  omega

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma decideSec3_cost (I : IntInstance) (m : ℕ) (hm : 1 ≤ m) :
    (decideSec3 I m).cost ≤ (chiC I.R m).cost +
      2000 * m * ((chiC I.R m).val.length + 1) ^ 16 * (I.Pv.card + 1) ^ 2 := by
  rw [decideSec3_cost_eq]
  set P := (chiC I.R m).val with hP
  set n := I.Pv.card with hn
  have hvl : (voterList I).length = n := voterList_length I
  set D := spec3 I m with hD
  set Bc := 7 + (6 * n + 4) + 3 * (100 * (n + 1) ^ 2)
  have hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ Bc := by
    intro l s r mu md
    have := cellC1_cost (util3C (voterList I)) (bestU3C (voterList I) (I.R : ℝ)) (6 * n + 4)
      (100 * (n + 1) ^ 2) (fun l z r => by rw [← hvl]; exact util3C_cost _ l z r)
      (fun p q => by rw [← hvl]; exact bestU3C_cost _ _ p q) l s r mu md
    exact this
  have hpos : D.pos = P := rfl
  have hvalsl : D.vals.length ≤ (tripleDom P).length + (P.length + 1) * (P.length + 1) := by
    simp only [D, spec3, List.length_append]
    have h1 := valsC_length P (util3C (voterList I))
    have h2 : (mapL (pairs3 P) (fun lr => bestU3C (voterList I) (I.R : ℝ) lr.1 lr.2)).val.length ≤
        (P.length + 1) * (P.length + 1) := by
      rw [mapL_length]; exact pairs3_length P
    exact Nat.add_le_add h1 h2
  have hF := finalTest_cost D m hm Bc hcell
  have hTc := cellDom_length D.pos D.vals
  have hS0 := startDom_length D
  rw [hpos] at hTc hS0 hF
  have hF' : (finalTest D m).cost ≤ m * ((P.length + 1) * (P.length * ((P.length + 1) *
      (D.vals.length * D.vals.length))) * (Bc + 1 + (P.length + 1) * (D.vals.length *
      (D.vals.length * 5)))) + (startDom D).length := by
    refine le_trans hF ?_
    gcongr
  have hCv := valsC_cost P (util3C (voterList I)) (6 * n + 4)
    (fun l z r => by rw [← hvl]; exact util3C_cost _ l z r)
  have hCb : (mapL (pairs3 P) (fun lr => bestU3C (voterList I) (I.R : ℝ) lr.1 lr.2)).cost ≤
      (P.length + 1) * (P.length + 1) * (100 * (n + 1) ^ 2) := by
    refine le_trans (mapL_cost _ _ (100 * (n + 1) ^ 2) (fun lr _ => by
      rw [← hvl]; exact bestU3C_cost _ _ _ _)) ?_
    exact Nat.mul_le_mul_right _ (pairs3_length P)
  have := sec3_cost_bound P.length n m (tripleDom P).length D.vals.length _ _ _ _ Bc hm
    (tripleDom_length P) hvalsl hCv hCb le_rfl hF' hS0
  omega

lemma sec3_final (m N n L R cost cc : ℕ) (hm : 1 ≤ m) (hR : 1 ≤ R) (hn1 : 1 ≤ n)
    (h2N : R * (2 * m + 1) ≤ 2 * N) (hLc : L ≤ (R + 1) * (2 * m + 1) * 2)
    (hcc : cc ≤ m + (R + 1) * (2 * m + 1) * 7)
    (hdc : cost ≤ cc + 2000 * m * (L + 1) ^ 16 * (n + 1) ^ 2) :
    cost ≤ (29 + 8000 * 9 ^ 16) * (m * N ^ 16 * n ^ 2) := by
  set X := R * (2 * m + 1) with hX
  set Y := (R + 1) * (2 * m + 1) with hY
  have hRm : Y ≤ 2 * X := by
    have : (R + 1) * (2 * m + 1) ≤ (2 * R) * (2 * m + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [hY, hX]; rw [mul_assoc] at this; exact this
  have hX1 : 1 ≤ X := Nat.mul_pos (by omega) (by omega)
  have hN1 : 1 ≤ N := by omega
  have hL1 : L + 1 ≤ 9 * N := by omega
  have hpowL : (L + 1) ^ 16 ≤ 9 ^ 16 * N ^ 16 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hL1 16
  have hnn : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
    have : (n + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [mul_pow] at this; norm_num at this; exact this
  have hmain : 2000 * m * (L + 1) ^ 16 * (n + 1) ^ 2 ≤ 8000 * 9 ^ 16 * (m * N ^ 16 * n ^ 2) := by
    calc 2000 * m * (L + 1) ^ 16 * (n + 1) ^ 2 ≤ 2000 * m * (9 ^ 16 * N ^ 16) * (4 * n ^ 2) := by
          gcongr
      _ = 8000 * 9 ^ 16 * (m * N ^ 16 * n ^ 2) := by ring
  have hbase : 1 ≤ N ^ 16 * n ^ 2 := Nat.mul_pos (Nat.pow_pos hN1) (Nat.pow_pos hn1)
  have hm1 : m ≤ m * N ^ 16 * n ^ 2 := by
    calc m = m * 1 := by ring
      _ ≤ m * (N ^ 16 * n ^ 2) := Nat.mul_le_mul_left _ hbase
      _ = m * N ^ 16 * n ^ 2 := by ring
  have hN16 : N ≤ m * N ^ 16 * n ^ 2 := by
    have h1 : N ≤ N ^ 16 := Nat.le_self_pow (by norm_num) N
    have h2 : N ^ 16 ≤ N ^ 16 * (m * n ^ 2) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.pow_pos hn1))
    calc N ≤ N ^ 16 * (m * n ^ 2) := h1.trans h2
      _ = m * N ^ 16 * n ^ 2 := by ring
  have hchi : cc ≤ 29 * (m * N ^ 16 * n ^ 2) := by omega
  generalize m * N ^ 16 * n ^ 2 = Z at *
  generalize (9 : ℕ) ^ 16 = K at *
  rw [add_mul]
  omega

theorem theorem_5' : ∃ C C' : ℝ,
    (∀ (I : IntInstance) (m : ℕ), 1 ≤ m →
      ((decideSec3 I m).val = true ↔ ∃ S : Finset ℝ, IsProfile I.Pc m S ∧ IsPNE I.μ I.Pc S) ∧
      ((decideSec3 I m).cost : ℝ) ≤
        C * (m : ℝ) * ((chi I.R m).ncard : ℝ) ^ 16 * (I.Pv.card : ℝ) ^ 2) ∧
    ∀ R m : ℕ, 1 ≤ R → 1 ≤ m → ((chi R m).ncard : ℝ) ≤ C' * (m : ℝ) * (R : ℝ) := by
  refine ⟨((29 + 8000 * 9 ^ 16 : ℕ) : ℝ), 12, fun I m hm => ⟨decideSec3_val I m hm, ?_⟩, ?_⟩
  · have htot := sec3_final m (chi I.R m).ncard I.Pv.card (chiC I.R m).val.length I.R
      (decideSec3 I m).cost (chiC I.R m).cost hm I.R_pos (Finset.card_pos.2 I.Pv_nonempty)
      (chi_ncard_ge' I.R m) (chiC_length I.R m) (chiC_cost I.R m) (decideSec3_cost I m hm)
    have : ((decideSec3 I m).cost : ℝ) ≤
        (((29 + 8000 * 9 ^ 16) * (m * (chi I.R m).ncard ^ 16 * I.Pv.card ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast htot
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  · intro R m hR hm
    have h1 := chi_ncard_le R m
    have h2 := chiC_length R m
    have h3 : (chi R m).ncard ≤ 12 * m * R := by nlinarith
    have : ((chi R m).ncard : ℝ) ≤ ((12 * m * R : ℕ) : ℝ) := by exact_mod_cast h3
    calc ((chi R m).ncard : ℝ) ≤ _ := this
      _ = 12 * (m : ℝ) * (R : ℝ) := by push_cast; ring

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

lemma μ_apply (A : Set ℝ) (hA : MeasurableSet A) :
    I.μ A = ∫⁻ x in A ∩ Set.Icc 0 I.R, ENNReal.ofReal (I.f x) := by
  rw [DensityInstance.μ, withDensity_apply _ hA, Measure.restrict_restrict hA]

lemma μ_univ : I.μ Set.univ = 1 := by
  rw [μ_apply _ _ MeasurableSet.univ, Set.univ_inter, I.mass_one]

instance : IsFiniteMeasure I.μ := ⟨by rw [μ_univ]; exact ENNReal.one_lt_top⟩

lemma μ_le (A : Set ℝ) (hA : MeasurableSet A) :
    I.μ A ≤ ENNReal.ofReal I.M * volume (A ∩ Set.Icc 0 I.R) := by
  rw [μ_apply _ _ hA]
  calc ∫⁻ x in A ∩ Set.Icc 0 I.R, ENNReal.ofReal (I.f x)
      ≤ ∫⁻ x in A ∩ Set.Icc 0 I.R, ENNReal.ofReal I.M :=
        setLIntegral_mono measurable_const (fun x hx => ENNReal.ofReal_le_ofReal (I.le_M x hx.2))
    _ = ENNReal.ofReal I.M * volume (A ∩ Set.Icc 0 I.R) := setLIntegral_const _ _

lemma μ_singleton (x : ℝ) : I.μ {x} = 0 := by
  refine le_antisymm (le_trans (I.μ_le {x} (measurableSet_singleton x)) ?_) bot_le
  have : volume ({x} ∩ Set.Icc 0 I.R) = 0 :=
    measure_mono_null Set.inter_subset_left (Real.volume_singleton)
  rw [this, mul_zero]

lemma μ_compl : I.μ (Set.Icc 0 I.R)ᶜ = 0 := by
  rw [μ_apply _ _ measurableSet_Icc.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- The instance as a voter measure on `[0, R]`. -/
def toVM : VoterMeasure I.R := ⟨I.μ, inferInstance, I.μ_compl, I.R_pos⟩

@[simp] lemma toVM_μ : I.toVM.μ = I.μ := rfl

lemma mass_Icc_le {a b : ℝ} (hab : a ≤ b) : massOf I.μ (Set.Icc a b) ≤ I.M * (b - a) := by
  unfold massOf
  have h1 := I.μ_le (Set.Icc a b) measurableSet_Icc
  have h2 : volume (Set.Icc a b ∩ Set.Icc 0 I.R) ≤ ENNReal.ofReal (b - a) := by
    calc volume (Set.Icc a b ∩ Set.Icc 0 I.R) ≤ volume (Set.Icc a b) := measure_mono Set.inter_subset_left
      _ = ENNReal.ofReal (b - a) := Real.volume_Icc
  have h3 : I.μ (Set.Icc a b) ≤ ENNReal.ofReal (I.M * (b - a)) := by
    rw [ENNReal.ofReal_mul I.M_pos.le]
    exact le_trans h1 (by gcongr)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  rwa [ENNReal.toReal_ofReal (mul_nonneg I.M_pos.le (by linarith))] at this

/-- The cumulative voter mass `G(x) = μ((−∞, x])`. -/
def G (x : ℝ) : ℝ := massOf I.μ (Set.Iic x)

lemma cdf_eq_G (x : ℝ) : I.cdf x = I.G x := by
  unfold cdf G massOf
  congr 1
  refine I.toVM.measure_congr _ _ ?_
  ext y
  simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
  constructor
  · rintro ⟨⟨h0, hx⟩, h0', hR⟩; exact ⟨hx, h0', hR⟩
  · rintro ⟨hx, h0, hR⟩; exact ⟨⟨h0, hx⟩, h0, hR⟩

lemma massOf_add {A B : Set ℝ} (hB : MeasurableSet B) (hd : Disjoint A B) :
    massOf I.μ (A ∪ B) = massOf I.μ A + massOf I.μ B := by
  unfold massOf
  rw [measure_union hd hB, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma mass_Ioc_eq_Icc (a b : ℝ) : massOf I.μ (Set.Ioc a b) = massOf I.μ (Set.Icc a b) := by
  unfold massOf
  congr 1
  apply le_antisymm (measure_mono Set.Ioc_subset_Icc_self)
  calc I.μ (Set.Icc a b) ≤ I.μ ({a} ∪ Set.Ioc a b) := measure_mono (by
        intro y hy; rcases eq_or_lt_of_le hy.1 with h | h
        · left; exact h.symm
        · right; exact ⟨h, hy.2⟩)
    _ ≤ I.μ {a} + I.μ (Set.Ioc a b) := measure_union_le _ _
    _ = I.μ (Set.Ioc a b) := by rw [μ_singleton, zero_add]

lemma G_add {a b : ℝ} (hab : a ≤ b) : I.G b = I.G a + massOf I.μ (Set.Icc a b) := by
  unfold G
  rw [← mass_Ioc_eq_Icc, ← massOf_add _ measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl),
    Set.Iic_union_Ioc_eq_Iic hab]

lemma G_mono {a b : ℝ} (hab : a ≤ b) : I.G a ≤ I.G b := by
  rw [I.G_add hab]
  have : 0 ≤ massOf I.μ (Set.Icc a b) := ENNReal.toReal_nonneg
  linarith

lemma G_lip {a b : ℝ} (hab : a ≤ b) : I.G b - I.G a ≤ I.M * (b - a) := by
  rw [I.G_add hab]; have := I.mass_Icc_le hab; linarith

lemma G_neg {x : ℝ} (hx : x ≤ 0) : I.G x = 0 := by
  unfold G massOf
  have h0 : I.μ ({0} ∪ (Set.Icc 0 I.R)ᶜ) = 0 := by
    refine le_antisymm (le_trans (measure_union_le _ _) ?_) bot_le
    rw [μ_singleton, μ_compl, add_zero]
  have : I.μ (Set.Iic x) = 0 := by
    refine le_antisymm (le_trans (measure_mono ?_) (le_of_eq h0)) bot_le
    intro y hy
    by_cases h : y = 0
    · exact Or.inl h
    · right; intro hy'; exact h (le_antisymm (le_trans hy hx) hy'.1)
  rw [this]; rfl

lemma G_top {x : ℝ} (hx : I.R ≤ x) : I.G x = 1 := by
  unfold G massOf
  have h1 : I.μ (Set.Iic x) = I.μ Set.univ := by
    refine I.toVM.measure_congr _ _ ?_
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_univ, true_and, Set.mem_Icc]
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨le_trans h.2 hx, h⟩
  show (I.μ (Set.Iic x)).toReal = 1
  rw [h1, μ_univ]; rfl

lemma G_nonneg (x : ℝ) : 0 ≤ I.G x := ENNReal.toReal_nonneg

lemma G_le_one (x : ℝ) : I.G x ≤ 1 := by
  rw [← I.G_top (le_max_right x I.R)]
  exact I.G_mono (le_max_left x I.R)

lemma mass_Iic (b : ℝ) : massOf I.μ (Set.Iic b) = I.G b := rfl

lemma mass_Ici (a : ℝ) : massOf I.μ (Set.Ici a) = 1 - I.G a := by
  have h := I.massOf_add (A := Set.Iic a) (B := Set.Ioi a) measurableSet_Ioi
    (Set.disjoint_left.2 fun y h1 h2 => lt_irrefl a (lt_of_lt_of_le (Set.mem_Ioi.1 h2) (Set.mem_Iic.1 h1)))
  rw [Set.Iic_union_Ioi] at h
  have hu : massOf I.μ Set.univ = 1 := by unfold massOf; rw [μ_univ]; rfl
  have hi : massOf I.μ (Set.Ici a) = massOf I.μ (Set.Ioi a) := by
    unfold massOf; congr 1
    apply le_antisymm _ (measure_mono Set.Ioi_subset_Ici_self)
    calc I.μ (Set.Ici a) ≤ I.μ ({a} ∪ Set.Ioi a) := measure_mono (by
          intro y hy; rcases eq_or_lt_of_le (Set.mem_Ici.1 hy) with h | h
          · left; exact h.symm
          · right; exact h)
      _ ≤ I.μ {a} + I.μ (Set.Ioi a) := measure_union_le _ _
      _ = I.μ (Set.Ioi a) := by rw [μ_singleton, zero_add]
  rw [hi]; unfold G; linarith

lemma mass_singleton (x : ℝ) : massOf I.μ {x} = 0 := by
  unfold massOf; rw [μ_singleton]; rfl

/-- `G` at a possibly-dummy left end (`G(−∞) = 0`). -/
def Gb (l : WithBot ℝ) : ℝ := botElim l 0 I.G
/-- `G` at a possibly-dummy right end (`G(+∞) = 1`). -/
def Gt (r : WithTop ℝ) : ℝ := topElim r 1 I.G

lemma util_G (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) (hl : l < (z : WithBot ℝ))
    (hr : (z : WithTop ℝ) < r) :
    utilTriple I.μ l z r = I.Gt (upperBd z r) - I.Gb (lowerBd l z) := by
  unfold utilTriple
  have hb : ∀ x : WithBot ℝ, atomBot I.μ x = 0 := by
    intro x; cases x using WithBot.recBotCoe with
    | bot => rfl
    | coe a => exact I.mass_singleton a
  have ht : ∀ x : WithTop ℝ, atomTop I.μ x = 0 := by
    intro x; cases x using WithTop.recTopCoe with
    | top => rfl
    | coe a => exact I.mass_singleton a
  rw [hb, ht, zero_div, sub_zero, sub_zero]
  cases l using WithBot.recBotCoe with
  | bot =>
    cases r using WithTop.recTopCoe with
    | top =>
      have : region (lowerBd ⊥ z) (upperBd z ⊤) = Set.univ := by
        ext y; simp [region, lowerBd, upperBd]
      rw [this]; unfold massOf; rw [μ_univ]
      show (1 : ENNReal).toReal = topElim (⊤ : WithTop ℝ) 1 I.G - botElim (⊥ : WithBot ℝ) 0 I.G
      simp
    | coe b =>
      have : region (lowerBd ⊥ z) (upperBd z b) = Set.Iic (mid z b) := by
        ext y; simp [region, lowerBd, upperBd]
      rw [this, mass_Iic]; simp [Gt, Gb, upperBd, lowerBd]
  | coe a =>
    cases r using WithTop.recTopCoe with
    | top =>
      have : region (lowerBd a z) (upperBd z ⊤) = Set.Ici (mid a z) := by
        ext y; simp [region, lowerBd, upperBd]
      rw [this, mass_Ici]; simp [Gt, Gb, upperBd, lowerBd]
    | coe b =>
      have haz : a < z := WithBot.coe_lt_coe.1 hl
      have hzb : z < b := WithTop.coe_lt_coe.1 hr
      have : region (lowerBd a z) (upperBd z b) = Set.Icc (mid a z) (mid z b) := by
        ext y; simp [region, lowerBd, upperBd]
      rw [this]
      have := I.G_add (show mid a z ≤ mid z b by unfold mid; linarith)
      simp only [Gt, Gb, upperBd, lowerBd, botElim_coe', topElim_coe']
      linarith

lemma utilC4_val (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (utilC (queryCdf I.cdf) I.R l z r).val = I.Gt (upperBd z r) - I.Gb (lowerBd l z) := by
  have h0 : I.G 0 = 0 := I.G_neg le_rfl
  have hR : I.G I.R = 1 := I.G_top le_rfl
  cases l using WithBot.recBotCoe <;> cases r using WithTop.recTopCoe <;>
    simp [utilC, queryCdf, query, bind_val', pure_val', add, div, sub, Gt, Gb, upperBd, lowerBd,
      mid, h0, hR, cdf_eq_G]

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

/-- The utility of `x` in `S` through `G`. -/
def U (S : Finset ℝ) (x : ℝ) : ℝ :=
  I.Gt (upperBd x (rightNbr S x)) - I.Gb (lowerBd (leftNbr S x) x)

lemma utilSet_eq_U (S : Finset ℝ) (x : ℝ) : utilSet I.μ S x = I.U S x :=
  I.util_G _ _ _ (leftNbr_lt S x) (lt_rightNbr S x)

lemma sum_U (S : Finset ℝ) : S.Nonempty → ∑ x ∈ S, I.U S x = 1 := by
  induction S using Finset.induction_on_max with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a s ha ih =>
    intro _
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have h1 : leftNbr {a} a = ⊥ := by
        apply leftNbr_eq_of
        · intro b hb hba; rw [Finset.mem_singleton] at hb; subst hb; exact absurd hba (lt_irrefl _)
        · intro c hc; exact absurd hc WithBot.bot_ne_coe
      have h2 : rightNbr {a} a = ⊤ := (rightNbr_top_iff _ _).2 (fun b hb => by
        rw [Finset.mem_singleton] at hb; rw [hb])
      simp only [insert_empty_eq, Finset.sum_singleton, U, h1, h2]
      simp [Gt, Gb, upperBd, lowerBd]
    · set p := s.max' hs with hpdef
      have hp : p ∈ s := s.max'_mem hs
      have hpa : p < a := ha p hp
      rw [Finset.sum_insert has]
      have hla : leftNbr (insert a s) a = (p : WithBot ℝ) := by
        apply leftNbr_eq_of
        · intro b hb hba
          rcases Finset.mem_insert.1 hb with rfl | hb
          · exact absurd hba (lt_irrefl _)
          · exact WithBot.coe_le_coe.2 (s.le_max' b hb)
        · intro c hc
          have := WithBot.coe_injective hc; subst this
          exact ⟨Finset.mem_insert_of_mem hp, hpa⟩
      have hra : rightNbr (insert a s) a = ⊤ := (rightNbr_top_iff _ _).2 (fun b hb => by
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact le_rfl
        · exact (ha b hb).le)
      have hleft : ∀ x ∈ s, leftNbr (insert a s) x = leftNbr s x := by
        intro x hx
        unfold leftNbr; congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hy, hyx⟩
          · exact absurd (lt_trans hyx (ha x hx)) (lt_irrefl _)
          · exact ⟨hy, hyx⟩
        · rintro ⟨hy, hyx⟩; exact ⟨Or.inr hy, hyx⟩
      have hright : ∀ x ∈ s, x ≠ p → rightNbr (insert a s) x = rightNbr s x := by
        intro x hx hxp
        have hxp' : x < p := lt_of_le_of_ne (s.le_max' x hx) hxp
        obtain ⟨b, hb⟩ : ∃ b : ℝ, rightNbr s x = (b : WithTop ℝ) := by
          cases h : rightNbr s x using WithTop.recTopCoe with
          | top => exact absurd ((rightNbr_top_iff _ _).1 h p hp) (not_le.2 hxp')
          | coe b => exact ⟨b, rfl⟩
        obtain ⟨hbs, hxb, hbmin⟩ := (rightNbr_coe_iff _ _ _).1 hb
        rw [hb, rightNbr_coe_iff]
        refine ⟨Finset.mem_insert_of_mem hbs, hxb, ?_⟩
        intro c hc hxc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact le_trans (s.le_max' b hbs) hpa.le
        · exact hbmin c hc hxc
      have hrp : rightNbr (insert a s) p = (a : WithTop ℝ) := by
        rw [rightNbr_coe_iff]
        refine ⟨Finset.mem_insert_self _ _, hpa, ?_⟩
        intro c hc hpc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact le_rfl
        · exact absurd (s.le_max' c hc) (not_le.2 hpc)
      have hrp' : rightNbr s p = ⊤ := (rightNbr_top_iff _ _).2 (fun b hb => s.le_max' b hb)
      have hsum : ∑ x ∈ s, I.U (insert a s) x = ∑ x ∈ s, I.U s x + (I.G (mid p a) - 1) := by
        rw [← Finset.sum_erase_add s (I.U (insert a s)) hp, ← Finset.sum_erase_add s (I.U s) hp]
        have : ∑ x ∈ s.erase p, I.U (insert a s) x = ∑ x ∈ s.erase p, I.U s x :=
          Finset.sum_congr rfl (fun x hx => by
            obtain ⟨hxp, hx⟩ := Finset.mem_erase.1 hx
            unfold U; rw [hleft x hx, hright x hx hxp])
        rw [this]
        unfold U; rw [hleft p hp, hrp, hrp']
        simp only [upperBd, Gt, topElim_coe', topElim_top']
        ring
      rw [hsum, ih hs]
      unfold U; rw [hla, hra]
      simp only [upperBd, lowerBd, Gt, Gb, topElim_top', botElim_coe']
      ring

lemma sum_util (S : Finset ℝ) (hS : S.Nonempty) : ∑ x ∈ S, utilSet I.μ S x = 1 := by
  rw [← I.sum_U S hS]
  exact Finset.sum_congr rfl (fun x _ => I.utilSet_eq_U S x)

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

lemma dev_right (T : Finset ℝ) (j : ℝ) (hj : j ∈ T) (hTP : (↑T : Set ℝ) ⊆ Set.Icc 0 I.R)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : I.M * δ < c)
    (hRp : c ≤ I.Gt (upperBd j (rightNbr T j)) - I.G j) :
    ∃ x, x ∈ Set.Icc 0 I.R ∧ x ∉ T ∧ (∀ t ∈ T, δ ≤ |x - t|) ∧
      c - I.M * δ / 2 ≤ utilSet I.μ (insert x T) x := by
  have hj0 : 0 ≤ j := (hTP hj).1
  have hjR : j ≤ I.R := (hTP hj).2
  set x := j + δ with hx
  -- the right neighbour is far enough
  have key : (x : WithTop ℝ) < rightNbr T j ∧ x ≤ I.R ∧
      (∀ t ∈ T, t ≤ j ∨ (x + δ ≤ t ∧ (rightNbr T j) ≤ (t : WithTop ℝ))) := by
    cases hr : rightNbr T j using WithTop.recTopCoe with
    | top =>
      rw [hr] at hRp
      simp only [upperBd, Gt, topElim_top'] at hRp
      refine ⟨WithTop.coe_lt_top _, ?_, fun t ht => Or.inl ((rightNbr_top_iff _ _).1 hr t ht)⟩
      by_contra hxR
      push Not at hxR
      have := I.G_lip hjR
      rw [I.G_top le_rfl] at this
      nlinarith [I.M_pos]
    | coe b =>
      rw [hr] at hRp
      obtain ⟨hbT, hjb, hbmin⟩ := (rightNbr_coe_iff _ _ _).1 hr
      simp only [upperBd, Gt, topElim_coe'] at hRp
      have hlip := I.G_lip (show j ≤ mid j b by unfold mid; linarith)
      have hb2 : j + 2 * δ ≤ b := by
        by_contra hh; push Not at hh
        unfold mid at hlip hRp
        nlinarith [I.M_pos]
      refine ⟨WithTop.coe_lt_coe.2 (by linarith), by linarith [(hTP hbT).2], ?_⟩
      intro t ht
      rcases le_or_gt t j with h | h
      · exact Or.inl h
      · right
        have := hbmin t ht h
        exact ⟨by linarith, WithTop.coe_le_coe.2 this⟩
  obtain ⟨hxr, hxR, hsplit⟩ := key
  have hsep : ∀ t ∈ T, δ ≤ |x - t| := by
    intro t ht
    rcases hsplit t ht with h | ⟨h, -⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hxT : x ∉ T := fun h => by have := hsep x h; simp at this; linarith
  refine ⟨x, ⟨by linarith, hxR⟩, hxT, hsep, ?_⟩
  have hl : leftNbr T x = (j : WithBot ℝ) := by
    apply leftNbr_eq_of
    · intro t ht htx
      rcases hsplit t ht with h | ⟨h, -⟩
      · exact WithBot.coe_le_coe.2 h
      · linarith
    · intro c hc; have := WithBot.coe_injective hc; subst this; exact ⟨hj, by linarith⟩
  have hr : rightNbr T x = rightNbr T j := by
    apply rightNbr_eq_of
    · intro t ht hxt
      rcases hsplit t ht with h | ⟨-, h⟩
      · linarith
      · exact h
    · intro c hc
      obtain ⟨hcT, hjc⟩ := rightNbr_mem hc
      refine ⟨hcT, ?_⟩
      rw [hc] at hxr; exact WithTop.coe_lt_coe.1 hxr
  rw [utilSet_insert_self, hl, hr, I.util_G _ _ _ (WithBot.coe_lt_coe.2 (by linarith))
    (by rw [← hr]; exact lt_rightNbr T x)]
  have h1 : I.Gt (upperBd j (rightNbr T j)) ≤ I.Gt (upperBd x (rightNbr T j)) := by
    cases rightNbr T j using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe b =>
      simp only [upperBd, Gt, topElim_coe']
      exact I.G_mono (by unfold mid; linarith)
  have h2 : I.G (mid j x) - I.G j ≤ I.M * δ / 2 := by
    have := I.G_lip (show j ≤ mid j x by unfold mid; linarith)
    unfold mid at this ⊢; rw [hx] at this ⊢; nlinarith
  simp only [lowerBd, Gb, botElim_coe']
  linarith

lemma dev_left (T : Finset ℝ) (j : ℝ) (hj : j ∈ T) (hTP : (↑T : Set ℝ) ⊆ Set.Icc 0 I.R)
    (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (hc : I.M * δ < c)
    (hLp : c ≤ I.G j - I.Gb (lowerBd (leftNbr T j) j)) :
    ∃ x, x ∈ Set.Icc 0 I.R ∧ x ∉ T ∧ (∀ t ∈ T, δ ≤ |x - t|) ∧
      c - I.M * δ / 2 ≤ utilSet I.μ (insert x T) x := by
  have hj0 : 0 ≤ j := (hTP hj).1
  have hjR : j ≤ I.R := (hTP hj).2
  set x := j - δ with hx
  have key : leftNbr T j < (x : WithBot ℝ) ∧ 0 ≤ x ∧
      (∀ t ∈ T, j ≤ t ∨ (t ≤ x - δ ∧ (t : WithBot ℝ) ≤ leftNbr T j)) := by
    cases hl : leftNbr T j using WithBot.recBotCoe with
    | bot =>
      rw [hl] at hLp
      simp only [lowerBd, Gb, botElim_bot'] at hLp
      refine ⟨WithBot.bot_lt_coe _, ?_, fun t ht => Or.inl ?_⟩
      · by_contra hx0
        push Not at hx0
        have := I.G_lip hj0
        rw [I.G_neg le_rfl] at this
        nlinarith [I.M_pos]
      · by_contra h; push Not at h
        have := leftNbr_le T j ht h
        rw [hl] at this; exact absurd this (by simp)
    | coe a =>
      rw [hl] at hLp
      obtain ⟨haT, haj⟩ := leftNbr_mem hl
      simp only [lowerBd, Gb, botElim_coe'] at hLp
      have hlip := I.G_lip (show mid a j ≤ j by unfold mid; linarith)
      have ha2 : a + 2 * δ ≤ j := by
        by_contra hh; push Not at hh
        unfold mid at hlip hLp
        nlinarith [I.M_pos]
      refine ⟨WithBot.coe_lt_coe.2 (by linarith), by linarith [(hTP haT).1], ?_⟩
      intro t ht
      rcases le_or_gt j t with h | h
      · exact Or.inl h
      · right
        have := leftNbr_le T j ht h
        rw [hl] at this
        exact ⟨by linarith [WithBot.coe_le_coe.1 this], this⟩
  obtain ⟨hxl, hx0, hsplit⟩ := key
  have hsep : ∀ t ∈ T, δ ≤ |x - t| := by
    intro t ht
    rcases hsplit t ht with h | ⟨h, -⟩
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hxT : x ∉ T := fun h => by have := hsep x h; simp at this; linarith
  refine ⟨x, ⟨hx0, by linarith⟩, hxT, hsep, ?_⟩
  have hr : rightNbr T x = (j : WithTop ℝ) := by
    apply rightNbr_eq_of
    · intro t ht hxt
      rcases hsplit t ht with h | ⟨h, -⟩
      · exact WithTop.coe_le_coe.2 h
      · linarith
    · intro c hc; have := WithTop.coe_injective hc; subst this; exact ⟨hj, by linarith⟩
  have hl : leftNbr T x = leftNbr T j := by
    apply leftNbr_eq_of
    · intro t ht htx
      rcases hsplit t ht with h | ⟨-, h⟩
      · linarith
      · exact h
    · intro c hc
      obtain ⟨hcT, hcj⟩ := leftNbr_mem hc
      refine ⟨hcT, ?_⟩
      rw [hc] at hxl; exact WithBot.coe_lt_coe.1 hxl
  rw [utilSet_insert_self, hl, hr, I.util_G _ _ _ (by rw [← hl]; exact leftNbr_lt T x)
    (WithTop.coe_lt_coe.2 (by linarith))]
  have h1 : I.Gb (lowerBd (leftNbr T j) x) ≤ I.Gb (lowerBd (leftNbr T j) j) := by
    cases leftNbr T j using WithBot.recBotCoe with
    | bot => exact le_rfl
    | coe a =>
      simp only [lowerBd, Gb, botElim_coe']
      exact I.G_mono (by unfold mid; linarith)
  have h2 : I.G j - I.G (mid x j) ≤ I.M * δ / 2 := by
    have := I.G_lip (show mid x j ≤ j by unfold mid; linarith)
    unfold mid at this ⊢; rw [hx] at this ⊢; nlinarith
  simp only [upperBd, Gt, topElim_coe']
  linarith

theorem util_lower (S : Finset ℝ) (hSP : (↑S : Set ℝ) ⊆ Set.Icc 0 I.R) (m : ℕ)
    (hcard : S.card = m) (hm : 1 ≤ m) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hMδ : I.M * δ < 1 / (2 * m)) (heq : IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) :
    ∀ s ∈ S, 1 / (2 * m) - ε - I.M * δ ≤ utilSet I.μ S s := by
  intro s hs
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMδ0 : 0 < I.M * δ := mul_pos I.M_pos hδ
  set T := S.erase s with hTdef
  have hTP : (↑T : Set ℝ) ⊆ Set.Icc 0 I.R := fun x hx => hSP (Finset.mem_of_mem_erase hx)
  rcases T.eq_empty_or_nonempty with hT | hT
  · have hS : S = {s} := by
      rcases (Finset.erase_eq_empty_iff S s).1 hT with h | h
      · rw [h] at hs; simp at hs
      · exact h
    have h1 := I.sum_util S ⟨s, hs⟩
    rw [hS, Finset.sum_singleton] at h1
    rw [hS, h1]
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · have hsum := I.sum_util T hT
    have hcardT : T.card = m - 1 := by rw [Finset.card_erase_of_mem hs, hcard]
    obtain ⟨j, hjT, hj⟩ : ∃ j ∈ T, 1 / (m : ℝ) ≤ utilSet I.μ T j := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ x ∈ T, utilSet I.μ T x < ∑ x ∈ T, 1 / (m : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hT hcon
      rw [Finset.sum_const, nsmul_eq_mul, hcardT, hsum] at h1
      have h2 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      have h3 : ((m - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith)]; exact h2
      linarith
    rw [I.utilSet_eq_U] at hj
    unfold U at hj
    have hhalf : 1 / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp; ring
    have hMδ' : I.M * δ < 1 / (2 * (m : ℝ)) := hMδ
    by_cases hR : 1 / (2 * (m : ℝ)) ≤ I.Gt (upperBd j (rightNbr T j)) - I.G j
    · obtain ⟨x, hxP, hxT, hxsep, hxu⟩ := I.dev_right T j hjT hTP δ hδ _ hMδ' hR
      by_cases hxS : x ∈ S
      · have : x = s := by
          by_contra h; exact hxT (Finset.mem_erase.2 ⟨h, hxS⟩)
        subst this
        rw [hTdef, Finset.insert_erase hs] at hxu
        linarith
      · have := heq s hs x hxP hxS (fun t ht hts => hxsep t (Finset.mem_erase.2 ⟨hts, ht⟩))
        linarith
    · have hL : 1 / (2 * (m : ℝ)) ≤ I.G j - I.Gb (lowerBd (leftNbr T j) j) := by linarith
      obtain ⟨x, hxP, hxT, hxsep, hxu⟩ := I.dev_left T j hjT hTP δ hδ _ hMδ' hL
      by_cases hxS : x ∈ S
      · have : x = s := by
          by_contra h; exact hxT (Finset.mem_erase.2 ⟨h, hxS⟩)
        subst this
        rw [hTdef, Finset.insert_erase hs] at hxu
        linarith
      · have := heq s hs x hxP hxS (fun t ht hts => hxsep t (Finset.mem_erase.2 ⟨hts, ht⟩))
        linarith

lemma util_cluster (S : Finset ℝ) {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (hxy : x < y)
    (hyz : y < z) : utilSet I.μ S y ≤ I.M * (z - x) / 2 := by
  rw [utilSet_eq_U]; unfold U
  have hl : (x : WithBot ℝ) ≤ leftNbr S y := leftNbr_le S y hx hxy
  have hr : rightNbr S y ≤ (z : WithTop ℝ) := rightNbr_le S y hz hyz
  obtain ⟨a, ha⟩ : ∃ a : ℝ, leftNbr S y = (a : WithBot ℝ) := by
    cases h : leftNbr S y using WithBot.recBotCoe with
    | bot => rw [h] at hl; exact absurd hl (by simp)
    | coe a => exact ⟨a, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, rightNbr S y = (b : WithTop ℝ) := by
    cases h : rightNbr S y using WithTop.recTopCoe with
    | top => rw [h] at hr; exact absurd hr (by simp)
    | coe b => exact ⟨b, rfl⟩
  rw [ha] at hl ⊢; rw [hb] at hr ⊢
  have hxa := WithBot.coe_le_coe.1 hl
  have hbz := WithTop.coe_le_coe.1 hr
  have hay := (leftNbr_mem ha).2
  have hyb := (rightNbr_mem hb).2
  simp only [upperBd, lowerBd, Gt, Gb, topElim_coe', botElim_coe']
  have := I.G_lip (show mid a y ≤ mid y b by unfold mid; linarith)
  unfold mid at this ⊢
  nlinarith [I.M_pos]

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

/-- No three candidates of an `ϵ`-equilibrium (`ϵ ≤ 1/(4m)`) lie in a window of voter-width
`3ϵ/4`. -/
theorem no_cluster (S : Finset ℝ) (hSP : (↑S : Set ℝ) ⊆ Set.Icc 0 I.R) (m : ℕ)
    (hcard : S.card = m) (hm : 1 ≤ m) (ε δ : ℝ) (hε : 0 < ε) (hεm : ε ≤ 1 / (4 * m)) (hδ : 0 < δ)
    (hMδ : I.M * δ ≤ 1 / (8 * m)) (heq : IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S)
    {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (hspan : I.M * (z - x) ≤ 3 * ε / 4) : False := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMδ' : I.M * δ < 1 / (2 * m) := by
    calc I.M * δ ≤ 1 / (8 * m) := hMδ
      _ < 1 / (2 * m) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have h1 := I.util_lower S hSP m hcard hm ε δ hε.le hδ hMδ' heq y hy
  have h2 := I.util_cluster S hx hz hxy hyz
  have e1 : 1 / (2 * (m : ℝ)) = 16 * (1 / (32 * m)) := by field_simp; ring
  have e2 : 1 / (4 * (m : ℝ)) = 8 * (1 / (32 * m)) := by field_simp; ring
  have e3 : 1 / (8 * (m : ℝ)) = 4 * (1 / (32 * m)) := by field_simp; ring
  have hpos : 0 < 1 / (32 * (m : ℝ)) := by positivity
  rw [e2] at hεm; rw [e3] at hMδ; rw [e1] at h1
  nlinarith

lemma three_of_card (F : Finset ℝ) (h : 3 ≤ F.card) :
    ∃ x ∈ F, ∃ y ∈ F, ∃ z ∈ F, x < y ∧ y < z := by
  have hne : F.Nonempty := Finset.card_pos.1 (by omega)
  set x := F.min' hne
  set z := F.max' hne
  have h2 : 1 ≤ ((F.erase x).erase z).card := by
    have a1 := Finset.card_erase_le (s := F) (a := x)
    have a2 := Finset.pred_card_le_card_erase (s := F.erase x) (a := z)
    have a3 := Finset.pred_card_le_card_erase (s := F) (a := x)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.1 h2
  have hyz : y ≠ z := (Finset.mem_erase.1 hy).1
  have hy' := Finset.mem_erase.1 (Finset.mem_erase.1 hy).2
  refine ⟨x, F.min'_mem hne, y, hy'.2, z, F.max'_mem hne,
    lt_of_le_of_ne (F.min'_le y hy'.2) (Ne.symm hy'.1),
    lt_of_le_of_ne (F.le_max' y hy'.2) hyz⟩

end DensityInstance

/-- The `δ₀` used for Claim 2 and Theorem 7. -/
def delta0 (m : ℕ) (M R ε : ℝ) : ℝ :=
  1 / (2000 * (|M| + 1) * ((m : ℝ) + 1) * (|M| / |ε| + 1 / |R| + 1))

lemma delta0_pos (m : ℕ) (M R ε : ℝ) : 0 < delta0 m M R ε := by
  unfold delta0; positivity

lemma delta0_M (m : ℕ) (M R ε : ℝ) : M * delta0 m M R ε < 1 / 1000 := by
  have hpos := delta0_pos m M R ε
  set X := ((m : ℝ) + 1) * (|M| / |ε| + 1 / |R| + 1) with hXdef
  have hX : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    have : (1 : ℝ) ≤ |M| / |ε| + 1 / |R| + 1 := by
      have : 0 ≤ |M| / |ε| := by positivity
      have : 0 ≤ 1 / |R| := by positivity
      linarith
    rw [hXdef]; nlinarith
  have hd : delta0 m M R ε = 1 / (2000 * (|M| + 1) * X) := by
    unfold delta0; rw [hXdef]; ring_nf
  have hM : M * delta0 m M R ε ≤ |M| * delta0 m M R ε :=
    mul_le_mul_of_nonneg_right (le_abs_self M) hpos.le
  have h2 : |M| * delta0 m M R ε < 1 / 1000 := by
    rw [hd, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have := abs_nonneg M
    nlinarith
  linarith

lemma delta0_M_m (m : ℕ) (M R ε : ℝ) (hM : 0 < M) (hm : 1 ≤ m) :
    M * delta0 m M R ε ≤ 1 / (8 * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set A := |M| / |ε| + 1 / |R| + 1 with hAdef
  have hA : (1 : ℝ) ≤ A := by
    have : 0 ≤ |M| / |ε| := by positivity
    have : 0 ≤ 1 / |R| := by positivity
    rw [hAdef]; linarith
  have hd : delta0 m M R ε = 1 / (2000 * (M + 1) * ((m : ℝ) + 1) * A) := by
    unfold delta0; rw [hAdef, abs_of_pos hM]
  rw [hd, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 2000 * (M + 1) * ((m : ℝ) + 1) ≤ 2000 * (M + 1) * ((m : ℝ) + 1) * A := by
    have : 0 ≤ 2000 * (M + 1) * ((m : ℝ) + 1) := by positivity
    nlinarith
  nlinarith

end HotellingEq

namespace HotellingEq

open MeasureTheory Classical

lemma two_of_card (F : Finset ℝ) (h : F.card = 2) : ∃ x ∈ F, ∃ y ∈ F, x < y := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, by simp, b, by simp, h⟩
  · exact ⟨b, by simp, a, by simp, h⟩

theorem claim_2' : ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ, (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (4 * (m : ℝ)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
    ∀ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S → IsSeparated δ S →
      IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S →
    ∀ k : ℕ, ((↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard ≤ 2 ∧
      (((↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) k).ncard = 2 →
        (1 ≤ k → (↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k - 1) = ∅) ∧
        (↑S : Set ℝ) ∩ alphaInt (alphaOf I.M ε) (k + 1) = ∅) := by
  refine ⟨delta0, fun m M R ε => ⟨delta0_pos m M R ε, delta0_M m M R ε⟩, ?_⟩
  intro I m hm ε hε hεm δ hδ hδ0 S ⟨hSP, hcard⟩ _ heq k
  set α := alphaOf I.M ε with hαdef
  have hM := I.M_pos
  have hMα : I.M * α = ε / 4 := by rw [hαdef, alphaOf]; field_simp
  have hα : 0 < α := by rw [hαdef, alphaOf]; positivity
  have hMδ : I.M * δ ≤ 1 / (8 * m) :=
    le_trans (mul_le_mul_of_nonneg_left hδ0 hM.le) (delta0_M_m m I.M I.R ε hM hm)
  have NC := fun {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z)
    (hspan : I.M * (z - x) ≤ 3 * ε / 4) =>
    I.no_cluster S hSP m hcard hm ε δ hε hεm hδ hMδ heq hx hy hz hxy hyz hspan
  have hset : ∀ j : ℕ, (↑S : Set ℝ) ∩ alphaInt α j = ↑(S.filter (· ∈ alphaInt α j)) := by
    intro j; ext x; simp
  have hspan : ∀ x z : ℝ, z - x < 2 * α → I.M * (z - x) ≤ 3 * ε / 4 := by
    intro x z h
    have : I.M * (z - x) ≤ I.M * (2 * α) := mul_le_mul_of_nonneg_left h.le hM.le
    linarith
  have hmemF : ∀ j : ℕ, ∀ x, x ∈ S.filter (· ∈ alphaInt α j) →
      x ∈ S ∧ (j : ℝ) * α < x ∧ x ≤ ((j : ℝ) + 1) * α := by
    intro j x hx
    rw [Finset.mem_filter] at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  constructor
  · rw [hset, Set.ncard_coe_finset]
    by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz⟩ := DensityInstance.three_of_card (S.filter (· ∈ alphaInt α k)) (by omega)
    have hx' := hmemF k x hx; have hy' := hmemF k y hy; have hz' := hmemF k z hz
    exact NC hx'.1 hy'.1 hz'.1 hxy hyz (hspan x z (by nlinarith))
  · intro h2
    rw [hset, Set.ncard_coe_finset] at h2
    obtain ⟨x, hx, y, hy, hxy⟩ := two_of_card _ h2
    have hx' := hmemF k x hx; have hy' := hmemF k y hy
    constructor
    · intro hk
      rw [hset, Finset.coe_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hw' := hmemF (k - 1) w hw
      rw [Nat.cast_sub hk, Nat.cast_one] at hw'
      have hwx : w < x := by nlinarith
      exact NC hw'.1 hx'.1 hy'.1 hwx hxy (hspan w y (by nlinarith))
    · rw [hset, Finset.coe_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hw' := hmemF (k + 1) w hw
      push_cast at hw'
      have hyw : y < w := by nlinarith
      exact NC hx'.1 hy'.1 hw'.1 hxy hyw (hspan x w (by nlinarith))

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Classical

lemma alphaIdx_spec {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (alphaIdx α x : ℝ) * α < x ∧ x ≤ ((alphaIdx α x : ℝ) + 1) * α := by
  unfold alphaIdx
  have hpos : 0 < x / α := div_pos hx hα
  have hn : 1 ≤ ⌈x / α⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hpos))
  rw [Nat.cast_sub hn, Nat.cast_one]
  have h1 : x / α ≤ ⌈x / α⌉₊ := Nat.le_ceil _
  have h2 : (⌈x / α⌉₊ : ℝ) < x / α + 1 := Nat.ceil_lt_add_one hpos.le
  constructor
  · have : ((⌈x / α⌉₊ : ℝ) - 1) < x / α := by linarith
    calc ((⌈x / α⌉₊ : ℝ) - 1) * α < x / α * α := mul_lt_mul_of_pos_right this hα
      _ = x := by field_simp
  · calc x = x / α * α := by field_simp
      _ ≤ ((⌈x / α⌉₊ : ℝ) - 1 + 1) * α := by
          apply mul_le_mul_of_nonneg_right _ hα.le; linarith

lemma alphaIdx_eq {α x : ℝ} (hα : 0 < α) (k : ℕ) (h1 : (k : ℝ) * α < x)
    (h2 : x ≤ ((k : ℝ) + 1) * α) : alphaIdx α x = k := by
  have hx : 0 < x := lt_of_le_of_lt (by positivity) h1
  obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
  have e1 : (alphaIdx α x : ℝ) < (k : ℝ) + 1 := by
    by_contra h; push Not at h
    have : ((k : ℝ) + 1) * α ≤ (alphaIdx α x : ℝ) * α := mul_le_mul_of_nonneg_right h hα.le
    linarith
  have e2 : (k : ℝ) < (alphaIdx α x : ℝ) + 1 := by
    by_contra h; push Not at h
    have : ((alphaIdx α x : ℝ) + 1) * α ≤ (k : ℝ) * α := mul_le_mul_of_nonneg_right h hα.le
    linarith
  have e1' : alphaIdx α x < k + 1 := by exact_mod_cast e1
  have e2' : k < alphaIdx α x + 1 := by exact_mod_cast e2
  omega

lemma alphaIdx_mono {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hxy : x ≤ y) :
    alphaIdx α x ≤ alphaIdx α y := by
  unfold alphaIdx
  have : ⌈x / α⌉₊ ≤ ⌈y / α⌉₊ := Nat.ceil_mono (div_le_div_of_nonneg_right hxy hα.le)
  omega

/-- The group of candidates of `S` sharing the `α`-interval of `x`. -/
def grp (α : ℝ) (S : Finset ℝ) (x : ℝ) : Finset ℝ := S.filter (· ∈ alphaInt α (alphaIdx α x))

lemma mem_grp {α : ℝ} (hα : 0 < α) {S : Finset ℝ} {x y : ℝ} (hx : 0 < x) :
    y ∈ grp α S x ↔ y ∈ S ∧ 0 < y ∧ alphaIdx α y = alphaIdx α x := by
  unfold grp
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hy, h1, h2⟩
    have hy0 : 0 < y := lt_of_le_of_lt (by positivity) h1
    exact ⟨hy, hy0, alphaIdx_eq hα _ h1 h2⟩
  · rintro ⟨hy, hy0, he⟩
    obtain ⟨a1, a2⟩ := alphaIdx_spec hα hy0
    rw [he] at a1 a2
    exact ⟨hy, a1, a2⟩

/-- Hypothesis: no three candidates within a window of length `< 2α`. -/
def NoCluster (α : ℝ) (S : Finset ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → 2 * α ≤ z - x

section rounding

variable {α : ℝ} (hα : 0 < α) {S : Finset ℝ} (hNC : NoCluster α S)
include hα

lemma roundPt_pos_cases {x : ℝ} (hx : 0 < x) :
    roundPt α S x = (alphaIdx α x : ℝ) * α ∨ roundPt α S x = ((alphaIdx α x : ℝ) + 1) * α := by
  unfold roundPt
  rw [if_neg (not_le.2 hx)]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma roundPt_close {x : ℝ} (hx : 0 ≤ x) : |roundPt α S x - x| ≤ α := by
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
    rcases roundPt_pos_cases hα (S := S) hx with h | h <;> rw [h] <;>
      rw [abs_le] <;> constructor <;> nlinarith
  · unfold roundPt; simp; exact hα.le

lemma roundPt_grid {R : ℝ} {N : ℕ} (hR : R = (N : ℝ) * α) {x : ℝ} (hx : 0 ≤ x) (hxR : x ≤ R) :
    ∃ j : ℕ, j ≤ N ∧ roundPt α S x = (j : ℝ) * α := by
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
    have hk : alphaIdx α x < N := by
      have : (alphaIdx α x : ℝ) * α < (N : ℝ) * α := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this hα.le
    rcases roundPt_pos_cases hα (S := S) hx with h | h
    · exact ⟨alphaIdx α x, hk.le, h⟩
    · exact ⟨alphaIdx α x + 1, hk, by rw [h]; push_cast; ring⟩
  · exact ⟨0, Nat.zero_le _, by unfold roundPt; simp⟩

include hNC

/-- If `x` rounds to the left end of its interval, another candidate shares the interval to its
right. -/
lemma roundPt_left {x : ℝ} (hx : 0 < x) (hl : roundPt α S x = (alphaIdx α x : ℝ) * α) :
    ∃ y ∈ S, x < y ∧ alphaIdx α y = alphaIdx α x := by
  obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
  unfold roundPt at hl
  rw [if_neg (not_le.2 hx)] at hl
  split_ifs at hl with hc
  · obtain ⟨hcard, hmin⟩ := hc
    change 2 ≤ (grp α S x).card at hcard
    change (grp α S x).min = (x : WithTop ℝ) at hmin
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by omega : 1 < (grp α S x).card) x
    have hy' := (mem_grp hα hx).1 hy
    have hxy : x ≤ y := Finset.min_le_of_eq hy hmin
    exact ⟨y, hy'.1, lt_of_le_of_ne hxy (Ne.symm hyx), hy'.2.2⟩
  · exfalso; nlinarith

lemma roundPt_ge_or_left {x : ℝ} (hx : 0 ≤ x) :
    x ≤ roundPt α S x ∨ (0 < x ∧ roundPt α S x = (alphaIdx α x : ℝ) * α ∧
      ∃ y ∈ S, x < y ∧ alphaIdx α y = alphaIdx α x) := by
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
    rcases roundPt_pos_cases hα (S := S) hx with h | h
    · exact Or.inr ⟨hx, h, roundPt_left hα hNC hx h⟩
    · left; rw [h]; exact a2
  · left; unfold roundPt; simp

lemma roundPt_le_of_right {x : ℝ} (hx : 0 ≤ x) :
    roundPt α S x ≤ x ∨ (0 < x ∧ roundPt α S x = ((alphaIdx α x : ℝ) + 1) * α) := by
  rcases hx.lt_or_eq with hx | rfl
  · obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx
    rcases roundPt_pos_cases hα (S := S) hx with h | h
    · left; rw [h]; exact a1.le
    · exact Or.inr ⟨hx, h⟩
  · left; unfold roundPt; simp

lemma roundPt_right_of_lt {x w : ℝ} (hx : 0 < x) (hw : w ∈ S) (hw0 : 0 < w) (hwx : w < x)
    (hidx : alphaIdx α w = alphaIdx α x) : roundPt α S x = ((alphaIdx α x : ℝ) + 1) * α := by
  unfold roundPt
  rw [if_neg (not_le.2 hx)]
  rw [if_neg]
  rintro ⟨-, hmin⟩
  change (grp α S x).min = (x : WithTop ℝ) at hmin
  have hwg : w ∈ grp α S x := (mem_grp hα hx).2 ⟨hw, hw0, hidx⟩
  have := Finset.min_le_of_eq hwg hmin
  linarith

lemma roundPt_zero : roundPt α S 0 = 0 := by unfold roundPt; simp

/-- Rounding is strictly monotone on a profile without clusters. -/
lemma roundPt_strictMono (hS0 : ∀ x ∈ S, 0 ≤ x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x < y) : roundPt α S x < roundPt α S y := by
  have hy0 : 0 < y := lt_of_le_of_lt (hS0 x hx) hxy
  obtain ⟨b1, b2⟩ := alphaIdx_spec hα hy0
  rcases (hS0 x hx).lt_or_eq with hx0 | hx0
  · obtain ⟨a1, a2⟩ := alphaIdx_spec hα hx0
    have hk : alphaIdx α x ≤ alphaIdx α y := alphaIdx_mono hα hx0 hxy.le
    rcases hk.lt_or_eq with hk | hk
    · -- different intervals
      have hk' : ((alphaIdx α x : ℝ) + 1) ≤ (alphaIdx α y : ℝ) := by exact_mod_cast hk
      have hrx : roundPt α S x ≤ ((alphaIdx α x : ℝ) + 1) * α := by
        rcases roundPt_pos_cases hα (S := S) hx0 with h | h <;> rw [h] <;> nlinarith
      rcases roundPt_pos_cases hα (S := S) hy0 with h | h
      · obtain ⟨z, hz, hyz, hzi⟩ := roundPt_left hα hNC hy0 h
        have hz0 : 0 < z := by linarith
        obtain ⟨c1, c2⟩ := alphaIdx_spec hα hz0
        rw [hzi] at c1 c2
        rcases roundPt_pos_cases hα (S := S) hx0 with h' | h'
        · rw [h, h']; nlinarith
        · rw [h, h']
          rcases (lt_or_eq_of_le hk') with hk2 | hk2
          · have : ((alphaIdx α x : ℝ) + 1) * α < (alphaIdx α y : ℝ) * α :=
              mul_lt_mul_of_pos_right hk2 hα
            linarith
          · exfalso
            have := hNC x hx y hy z hz hxy hyz
            rw [← hk2] at c2
            nlinarith
      · rw [h]; nlinarith
    · -- same interval: `y` is not the minimum of the group
      have hry : roundPt α S y = ((alphaIdx α y : ℝ) + 1) * α :=
        roundPt_right_of_lt hα hNC hy0 hx hx0 hxy hk
      rcases roundPt_pos_cases hα (S := S) hx0 with h | h
      · rw [h, hry, hk]; nlinarith
      · exfalso
        obtain ⟨w, hw, hw0, hwx, hwi⟩ : ∃ w ∈ S, 0 < w ∧ w < x ∧ alphaIdx α w = alphaIdx α x := by
          unfold roundPt at h
          rw [if_neg (not_le.2 hx0)] at h
          split_ifs at h with hc
          · nlinarith
          · -- `x` is not the minimum of a group of size at least two
            have hxg : x ∈ grp α S x := (mem_grp hα hx0).2 ⟨hx, hx0, rfl⟩
            have hyg : y ∈ grp α S x := (mem_grp hα hx0).2 ⟨hy, hy0, hk.symm⟩
            have hcard : 2 ≤ (grp α S x).card := by
              have : ({x, y} : Finset ℝ) ⊆ grp α S x := by
                intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
              have := Finset.card_le_card this
              rw [Finset.card_pair hxy.ne] at this; exact this
            have hne : (grp α S x).Nonempty := ⟨x, hxg⟩
            obtain ⟨w, hwg, hwmin⟩ := Finset.exists_min_image (grp α S x) id hne
            have hwx : w ≠ x := by
              intro hwx; apply hc
              refine ⟨hcard, ?_⟩
              change (grp α S x).min = (x : WithTop ℝ)
              have hm : (grp α S x).min = (w : WithTop ℝ) :=
                le_antisymm (Finset.min_le hwg) (Finset.le_min fun b hb => WithTop.coe_le_coe.2 (hwmin b hb))
              rw [hm, hwx]
            have hw' := (mem_grp hα hx0).1 hwg
            exact ⟨w, hw'.1, hw'.2.1, lt_of_le_of_ne (hwmin x hxg) hwx, hw'.2.2⟩
        obtain ⟨d1, d2⟩ := alphaIdx_spec hα hw0
        rw [hwi] at d1 d2
        have := hNC w hw x hx y hy hwx hxy
        rw [hk] at d1
        nlinarith
  · -- `x = 0`
    subst hx0
    rw [roundPt_zero hα hNC]
    rcases roundPt_pos_cases hα (S := S) hy0 with h | h
    · obtain ⟨z, hz, hyz, hzi⟩ := roundPt_left hα hNC hy0 h
      have hz0 : 0 < z := by linarith
      obtain ⟨c1, c2⟩ := alphaIdx_spec hα hz0
      rw [hzi] at c1 c2
      rw [h]
      rcases Nat.eq_zero_or_pos (alphaIdx α y) with h0 | h0
      · exfalso
        have := hNC 0 hx y hy z hz hxy hyz
        rw [h0] at c2; simp at c2; linarith
      · have : (0 : ℝ) < alphaIdx α y := by exact_mod_cast h0
        positivity
    · rw [h]; positivity

end rounding

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-! ## Neighbours under a strictly monotone map -/

section image

variable {S : Finset ℝ} {f : ℝ → ℝ} (hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y)
include hf

lemma smono_le {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) : f x ≤ f y := by
  rcases hxy.lt_or_eq with h | rfl
  · exact (hf x hx y hy h).le
  · exact le_rfl

lemma smono_lt_iff {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x < f y ↔ x < y := by
  constructor
  · intro h; by_contra h'; push Not at h'
    exact absurd (smono_le hf hy hx h') (not_le.2 h)
  · exact hf x hx y hy

lemma smono_inj {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (h : f x = f y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (hf x hx y hy h').ne
  · exact h'
  · exact absurd h (hf y hy x hx h').ne'

lemma leftNbr_image {s : ℝ} (hs : s ∈ S) :
    leftNbr (S.image f) (f s) = (leftNbr S s).map f := by
  apply leftNbr_eq_of
  · intro b hb hbs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    have hts : t < s := (smono_lt_iff hf ht hs).1 hbs
    have hle := leftNbr_le S s ht hts
    cases h : leftNbr S s using WithBot.recBotCoe with
    | bot => rw [h] at hle; exact absurd hle (by simp)
    | coe p =>
      rw [h] at hle
      have hp := (leftNbr_mem h).1
      simp only [WithBot.map_coe, WithBot.coe_le_coe]
      exact smono_le hf ht hp (WithBot.coe_le_coe.1 hle)
  · intro a ha
    cases h : leftNbr S s using WithBot.recBotCoe with
    | bot => rw [h] at ha; simp at ha
    | coe p =>
      rw [h, WithBot.map_coe] at ha
      have ha' : f p = a := WithBot.coe_injective ha
      obtain ⟨hp, hps⟩ := leftNbr_mem h
      exact ⟨Finset.mem_image.2 ⟨p, hp, ha'⟩, ha' ▸ hf p hp s hs hps⟩

lemma rightNbr_image {s : ℝ} (hs : s ∈ S) :
    rightNbr (S.image f) (f s) = (rightNbr S s).map f := by
  apply rightNbr_eq_of
  · intro b hb hbs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    have hts : s < t := (smono_lt_iff hf hs ht).1 hbs
    have hle := rightNbr_le S s ht hts
    cases h : rightNbr S s using WithTop.recTopCoe with
    | top => rw [h] at hle; exact absurd hle (by simp)
    | coe p =>
      rw [h] at hle
      have hp := (rightNbr_mem h).1
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact smono_le hf hp ht (WithTop.coe_le_coe.1 hle)
  · intro a ha
    cases h : rightNbr S s using WithTop.recTopCoe with
    | top => rw [h] at ha; simp at ha
    | coe p =>
      rw [h, WithTop.map_coe] at ha
      have ha' : f p = a := WithTop.coe_injective ha
      obtain ⟨hp, hps⟩ := rightNbr_mem h
      exact ⟨Finset.mem_image.2 ⟨p, hp, ha'⟩, ha' ▸ hf s hs p hp hps⟩

lemma image_erase {s : ℝ} (hs : s ∈ S) : (S.image f).erase (f s) = (S.erase s).image f := by
  ext y
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, t, ht, rfl⟩
    exact ⟨t, ⟨fun e => hne (e ▸ rfl), ht⟩, rfl⟩
  · rintro ⟨t, ⟨hts, ht⟩, rfl⟩
    exact ⟨fun e => hts (smono_inj hf ht hs e), t, ht, rfl⟩

lemma card_image_smono : (S.image f).card = S.card :=
  Finset.card_image_of_injOn (fun x hx y hy h => smono_inj hf hx hy h)

/-- The neighbours of a new point in the image come from consecutive points of `S`. -/
lemma pull_nbrs {s' : ℝ} (hs' : s' ∉ S.image f) :
    ∃ a0 : WithBot ℝ, ∃ b0 : WithTop ℝ,
      leftNbr (S.image f) s' = a0.map f ∧ rightNbr (S.image f) s' = b0.map f ∧
      (∀ p : ℝ, a0 = p → p ∈ S) ∧ (∀ q : ℝ, b0 = q → q ∈ S) ∧
      (∀ t ∈ S, a0 < (t : WithBot ℝ) → (t : WithTop ℝ) < b0 → False) := by
  obtain ⟨a0, ha0, ha0S⟩ : ∃ a0 : WithBot ℝ, leftNbr (S.image f) s' = a0.map f ∧
      ∀ p : ℝ, a0 = p → p ∈ S := by
    cases h : leftNbr (S.image f) s' using WithBot.recBotCoe with
    | bot => exact ⟨⊥, rfl, fun p hp => absurd hp (by simp)⟩
    | coe a =>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (leftNbr_mem h).1
      exact ⟨p, rfl, fun q hq => (WithBot.coe_injective hq) ▸ hp⟩
  obtain ⟨b0, hb0, hb0S⟩ : ∃ b0 : WithTop ℝ, rightNbr (S.image f) s' = b0.map f ∧
      ∀ q : ℝ, b0 = q → q ∈ S := by
    cases h : rightNbr (S.image f) s' using WithTop.recTopCoe with
    | top => exact ⟨⊤, rfl, fun p hp => absurd hp (by simp)⟩
    | coe a =>
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (rightNbr_mem h).1
      exact ⟨p, rfl, fun q hq => (WithTop.coe_injective hq) ▸ hp⟩
  refine ⟨a0, b0, ha0, hb0, ha0S, hb0S, ?_⟩
  intro t ht h1 h2
  have hft : f t ∈ S.image f := Finset.mem_image.2 ⟨t, ht, rfl⟩
  have hne : f t ≠ s' := fun e => hs' (e ▸ hft)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := leftNbr_le _ s' hft hlt
    rw [ha0] at hle
    cases a0 using WithBot.recBotCoe with
    | bot => exact absurd hle (by simp)
    | coe p =>
      rw [WithBot.map_coe, WithBot.coe_le_coe] at hle
      have hpt : p < t := WithBot.coe_lt_coe.1 h1
      exact absurd hle (not_le.2 (hf p (ha0S p rfl) t ht hpt))
  · have hle := rightNbr_le _ s' hft hgt
    rw [hb0] at hle
    cases b0 using WithTop.recTopCoe with
    | top => exact absurd hle (by simp)
    | coe q =>
      rw [WithTop.map_coe, WithTop.coe_le_coe] at hle
      have htq : t < q := WithTop.coe_lt_coe.1 h2
      exact absurd hle (not_le.2 (hf t ht q (hb0S q rfl) htq))

end image

namespace DensityInstance

variable (I : DensityInstance)

lemma G_le_lip (u v : ℝ) : I.G v - I.G u ≤ I.M * max 0 (v - u) := by
  rcases le_total u v with h | h
  · have := I.G_lip h
    have : v - u ≤ max 0 (v - u) := le_max_right _ _
    nlinarith [I.M_pos]
  · have := I.G_mono h
    have : 0 ≤ I.M * max 0 (v - u) := mul_nonneg I.M_pos.le (le_max_left _ _)
    linarith

/-- Real stand-ins for possibly-dummy neighbours. -/
def eA (a : WithBot ℝ) : ℝ := botElim a (-I.R - 1) id
def eB (b : WithTop ℝ) : ℝ := topElim b (2 * I.R + 1) id

lemma Gb_lowerBd (a : WithBot ℝ) {x : ℝ} (hx : x ≤ I.R) :
    I.Gb (lowerBd a x) = I.G (mid (I.eA a) x) := by
  cases a using WithBot.recBotCoe with
  | bot =>
    simp only [lowerBd, Gb, eA, botElim_bot']
    rw [I.G_neg]; unfold mid; linarith [I.R_pos]
  | coe p => simp [lowerBd, Gb, eA]

lemma Gt_upperBd (b : WithTop ℝ) {x : ℝ} (hx : 0 ≤ x) :
    I.Gt (upperBd x b) = I.G (mid x (I.eB b)) := by
  cases b using WithTop.recTopCoe with
  | top =>
    simp only [upperBd, Gt, eB, topElim_top']
    rw [I.G_top]; unfold mid; linarith [I.R_pos]
  | coe p => simp [upperBd, Gt, eB]

lemma utilTriple_eA (a : WithBot ℝ) (x : ℝ) (b : WithTop ℝ) (hx0 : 0 ≤ x) (hxR : x ≤ I.R)
    (ha : a < (x : WithBot ℝ)) (hb : (x : WithTop ℝ) < b) :
    utilTriple I.μ a x b = I.G (mid x (I.eB b)) - I.G (mid (I.eA a) x) := by
  rw [I.util_G a x b ha hb, I.Gt_upperBd b hx0, I.Gb_lowerBd a hxR]

lemma eA_lt (a : WithBot ℝ) {x : ℝ} (hx : 0 ≤ x) (ha : a < (x : WithBot ℝ)) : I.eA a < x := by
  cases a using WithBot.recBotCoe with
  | bot => simp only [eA, botElim_bot']; linarith [I.R_pos]
  | coe p => exact WithBot.coe_lt_coe.1 ha

lemma lt_eB (b : WithTop ℝ) {x : ℝ} (hx : x ≤ I.R) (hb : (x : WithTop ℝ) < b) : x < I.eB b := by
  cases b using WithTop.recTopCoe with
  | top => simp only [eB, topElim_top']; linarith [I.R_pos]
  | coe p => exact WithTop.coe_lt_coe.1 hb

lemma eA_map {f : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) (a : WithBot ℝ)
    (hf : ∀ p : ℝ, a = p → |f p - p| ≤ α) : |I.eA (a.map f) - I.eA a| ≤ α := by
  cases a using WithBot.recBotCoe with
  | bot => simp [eA]; exact hα
  | coe p => simpa [eA] using hf p rfl

lemma eB_map {f : ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) (b : WithTop ℝ)
    (hf : ∀ p : ℝ, b = p → |f p - p| ≤ α) : |I.eB (b.map f) - I.eB b| ≤ α := by
  cases b using WithTop.recTopCoe with
  | top => simp [eB]; exact hα
  | coe p => simpa [eB] using hf p rfl

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

lemma G_mid_diff (u v u' v' : ℝ) :
    I.G (mid u' v') - I.G (mid u v) ≤ I.M * max 0 ((u' - u + (v' - v)) / 2) := by
  have := I.G_le_lip (mid u v) (mid u' v')
  have e : mid u' v' - mid u v = (u' - u + (v' - v)) / 2 := by unfold mid; ring
  rwa [e] at this

lemma M_max_le {a b : ℝ} (h : a ≤ b) : I.M * max 0 a ≤ I.M * max 0 b :=
  mul_le_mul_of_nonneg_left (max_le_max le_rfl h) I.M_pos.le

lemma M_max_nonneg_le {b : ℝ} (hb : 0 ≤ b) {a : ℝ} (h : a ≤ b) : I.M * max 0 a ≤ I.M * b := by
  apply mul_le_mul_of_nonneg_left _ I.M_pos.le
  exact max_le hb h

/-- The deviation estimate in a gap whose ends move by at most `α`. -/
lemma gap_dev (A A' B B' s' x α δ : ℝ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hA : |A' - A| ≤ α)
    (hB : |B' - B| ≤ α) (hd1 : s' < x → x - s' ≤ α + δ) (hd2 : x < s' → s' - x ≤ α + δ) :
    (I.G (mid s' B') - I.G (mid A' s')) - (I.G (mid x B) - I.G (mid A x)) ≤
      I.M * (2 * α + δ) / 2 := by
  have h1 := I.G_mid_diff x B s' B'
  have h2 := I.G_mid_diff A' s' A x
  rw [abs_le] at hA hB
  have hM := I.M_pos
  -- bound the two maxima
  have key : max 0 ((s' - x + (B' - B)) / 2) + max 0 ((A - A' + (x - s')) / 2) ≤ (2 * α + δ) / 2 := by
    rcases lt_trichotomy x s' with h | h | h
    · have := hd2 h
      have e1 : max 0 ((s' - x + (B' - B)) / 2) ≤ (s' - x + α) / 2 :=
        max_le (by linarith) (by linarith)
      have e2 : max 0 ((A - A' + (x - s')) / 2) ≤ max 0 ((α + (x - s')) / 2) :=
        max_le_max le_rfl (by linarith)
      rcases le_total 0 ((α + (x - s')) / 2) with h3 | h3
      · rw [max_eq_right h3] at e2; linarith
      · rw [max_eq_left h3] at e2; linarith
    · subst h
      have e1 : max 0 ((x - x + (B' - B)) / 2) ≤ α / 2 := max_le (by linarith) (by linarith)
      have e2 : max 0 ((A - A' + (x - x)) / 2) ≤ α / 2 := max_le (by linarith) (by linarith)
      linarith
    · have := hd1 h
      have e2 : max 0 ((A - A' + (x - s')) / 2) ≤ (x - s' + α) / 2 :=
        max_le (by linarith) (by linarith)
      have e1 : max 0 ((s' - x + (B' - B)) / 2) ≤ max 0 ((s' - x + α) / 2) :=
        max_le_max le_rfl (by linarith)
      rcases le_total 0 ((s' - x + α) / 2) with h3 | h3
      · rw [max_eq_right h3] at e1; linarith
      · rw [max_eq_left h3] at e1; linarith
  have : I.M * max 0 ((s' - x + (B' - B)) / 2) + I.M * max 0 ((A - A' + (x - s')) / 2) ≤
      I.M * ((2 * α + δ) / 2) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left key hM.le
  have e : I.M * ((2 * α + δ) / 2) = I.M * (2 * α + δ) / 2 := by ring
  linarith

/-- In a narrow gap a newcomer gets little. -/
lemma narrow_dev (A A' B B' s' α δ : ℝ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hA : |A' - A| ≤ α) (hB : |B' - B| ≤ α)
    (hs1 : A' < s') (hs2 : s' < B') (hs0 : 0 ≤ s') (hsR : s' ≤ I.R)
    (hn : min I.R (B - δ) < max 0 (A + δ)) :
    I.G (mid s' B') - I.G (mid A' s') ≤ I.M * (2 * δ + 2 * α) := by
  rw [abs_le] at hA hB
  have hM := I.M_pos
  have hup : I.G (mid s' B') ≤ I.G (min B' I.R) := by
    rcases le_total B' I.R with h | h
    · rw [min_eq_left h]; apply I.G_mono; unfold mid; linarith
    · rw [min_eq_right h, I.G_top le_rfl]; exact I.G_le_one _
  have hlo : I.G (max A' 0) ≤ I.G (mid A' s') := by
    rcases le_total A' 0 with h | h
    · rw [max_eq_right h, I.G_neg le_rfl]; exact I.G_nonneg _
    · rw [max_eq_left h]; apply I.G_mono; unfold mid; linarith
  have hl := I.G_le_lip (max A' 0) (min B' I.R)
  have hw : min B' I.R - max A' 0 ≤ 2 * δ + 2 * α := by
    have c1 : min B' I.R ≤ min I.R B + α := by
      rcases le_total B I.R with h | h
      · rw [min_eq_right h]; exact le_trans (min_le_left _ _) (by linarith)
      · rw [min_eq_left h]; exact le_trans (min_le_right _ _) (by linarith)
    have c2 : max 0 A - α ≤ max A' 0 := by
      rcases le_total A 0 with h | h
      · rw [max_eq_left h]; linarith [le_max_right A' 0]
      · rw [max_eq_right h]; linarith [le_max_left A' 0]
    have c3 : min I.R B - δ ≤ min I.R (B - δ) := by
      rcases le_total I.R (B - δ) with h | h
      · rw [min_eq_left h]; linarith [min_le_left I.R B]
      · rw [min_eq_right h]; linarith [min_le_right I.R B]
    have c4 : max 0 (A + δ) ≤ max 0 A + δ := by
      apply max_le
      · linarith [le_max_left 0 A]
      · linarith [le_max_right 0 A]
    linarith
  have hδα : 0 ≤ 2 * δ + 2 * α := by linarith
  have := I.M_max_nonneg_le hδα hw
  linarith

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

lemma grid_sep {α : ℝ} (hα : 0 < α) {j k : ℕ} (h : (j : ℝ) * α ≠ (k : ℝ) * α) :
    α ≤ |(j : ℝ) * α - (k : ℝ) * α| := by
  have hjk : j ≠ k := fun e => h (by rw [e])
  rw [← sub_mul, abs_mul, abs_of_pos hα]
  have : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hjk with h1 | h1
    · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h1
      rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h1
      rw [abs_of_pos (by linarith)]; linarith
  nlinarith

/-- The utility in a set, written through `G` and the real stand-ins of the neighbours. -/
lemma utilSet_eA (S : Finset ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ I.R) :
    utilSet I.μ S x = I.G (mid x (I.eB (rightNbr S x))) - I.G (mid (I.eA (leftNbr S x)) x) :=
  I.utilTriple_eA _ x _ hx0 hxR (leftNbr_lt S x) (lt_rightNbr S x)

/-- **Claim 3, general form**: rounding an `ϵ`-equilibrium to an `α`-grid with `Mα ≤ ϵ/4`
gives a `2ϵ`-equilibrium on the grid. -/
theorem claim3_gen (S : Finset ℝ) (hSP : (↑S : Set ℝ) ⊆ Set.Icc 0 I.R) (m : ℕ)
    (hcard : S.card = m) (hm : 1 ≤ m) (ε δ α : ℝ) (hε : 0 < ε) (hεm : ε ≤ 1 / (4 * m))
    (hδ : 0 < δ) (hα : 0 < α) (hMα : I.M * α ≤ ε / 4) (hδα : δ ≤ α) (hMδ : I.M * δ ≤ ε / 4)
    (hMδm : I.M * δ ≤ 1 / (8 * m)) (N : ℕ) (hRN : I.R = (N : ℝ) * α)
    (heq : IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) :
    (↑(roundSec4 α S) : Set ℝ) ⊆ alphaGrid I.R α ∧
    IsProfile (Set.Icc 0 I.R) m (roundSec4 α S) ∧ IsSeparated δ (roundSec4 α S) ∧
    IsEpsEq I.μ (Set.Icc 0 I.R) δ (2 * ε) (roundSec4 α S) := by
  have hM := I.M_pos
  have hS0 : ∀ x ∈ S, 0 ≤ x := fun x hx => (hSP hx).1
  have hSR : ∀ x ∈ S, x ≤ I.R := fun x hx => (hSP hx).2
  have hNC : NoCluster α S := by
    intro x hx y hy z hz hxy hyz
    by_contra h; push Not at h
    apply I.no_cluster S hSP m hcard hm ε δ hε hεm hδ hMδm heq hx hy hz hxy hyz
    nlinarith
  set f := roundPt α S with hfdef
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y :=
    fun x hx y hy hxy => roundPt_strictMono hα hNC hS0 hx hy hxy
  have hclose : ∀ x ∈ S, |f x - x| ≤ α := fun x hx => roundPt_close hα (hS0 x hx)
  have hgrid : ∀ x ∈ S, ∃ j : ℕ, j ≤ N ∧ f x = (j : ℝ) * α :=
    fun x hx => roundPt_grid hα hRN (hS0 x hx) (hSR x hx)
  have hS' : roundSec4 α S = S.image f := rfl
  have hfR : ∀ x ∈ S, 0 ≤ f x ∧ f x ≤ I.R := by
    intro x hx
    obtain ⟨j, hj, e⟩ := hgrid x hx
    rw [e]
    refine ⟨by positivity, ?_⟩
    rw [hRN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [hS', Finset.coe_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨j, hj, e⟩ := hgrid x hx
    exact ⟨j, e, (hfR x hx).2⟩
  · intro y hy
    rw [hS', Finset.coe_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hfR x hx
  · rw [hS', card_image_smono hf, hcard]
  · intro x hx y hy hxy
    rw [hS', Finset.mem_image] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := hx
    obtain ⟨y0, hy0, rfl⟩ := hy
    obtain ⟨j, -, ej⟩ := hgrid x0 hx0
    obtain ⟨k, -, ek⟩ := hgrid y0 hy0
    rw [ej, ek] at hxy ⊢
    exact le_trans hδα (grid_sep hα hxy)
  · -- the deviation estimate
    intro s'' hs'' s' hs'R hs'n hsep
    rw [hS', Finset.mem_image] at hs''
    obtain ⟨s, hs, rfl⟩ := hs''
    rw [hS'] at hs'n ⊢
    rw [image_erase hf hs]
    set T := S.erase s with hTdef
    have hTS : T ⊆ S := Finset.erase_subset s S
    have hfT : ∀ x ∈ T, ∀ y ∈ T, x < y → f x < f y :=
      fun x hx y hy hxy => hf x (hTS hx) y (hTS hy) hxy
    have hs'nT : s' ∉ T.image f := fun h => hs'n (Finset.image_subset_image hTS h)
    obtain ⟨a0, b0, ha0, hb0, ha0T, hb0T, hbtw⟩ := pull_nbrs hfT hs'nT
    obtain ⟨hs'0, hs'R'⟩ := hs'R
    -- the new utility of `s'`
    have hL1 : utilSet I.μ (insert s' (T.image f)) s' =
        I.G (mid s' (I.eB (b0.map f))) - I.G (mid (I.eA (a0.map f)) s') := by
      rw [utilSet_insert_self, ← ha0, ← hb0]
      exact I.utilTriple_eA _ s' _ hs'0 hs'R' (leftNbr_lt _ s') (lt_rightNbr _ s')
    -- the old and new utilities of the moving candidate
    have hu' : utilSet I.μ (S.image f) (f s) =
        I.G (mid (f s) (I.eB ((rightNbr S s).map f))) -
          I.G (mid (I.eA ((leftNbr S s).map f)) (f s)) := by
      rw [I.utilSet_eA _ (hfR s hs).1 (hfR s hs).2, leftNbr_image hf hs, rightNbr_image hf hs]
    have hu : utilSet I.μ S s =
        I.G (mid s (I.eB (rightNbr S s))) - I.G (mid (I.eA (leftNbr S s)) s) :=
      I.utilSet_eA _ (hS0 s hs) (hSR s hs)
    have hdrop : utilSet I.μ S s - utilSet I.μ (S.image f) (f s) ≤ 2 * (I.M * α) := by
      rw [hu, hu']
      have hA := I.eA_map hα.le (leftNbr S s) (f := f)
        (fun p hp => hclose p (leftNbr_mem hp).1)
      have hB := I.eB_map hα.le (rightNbr S s) (f := f)
        (fun p hp => hclose p (rightNbr_mem hp).1)
      have hfs := hclose s hs
      have e1 := I.G_mid_diff (f s) (I.eB ((rightNbr S s).map f)) s (I.eB (rightNbr S s))
      have e2 := I.G_mid_diff (I.eA (leftNbr S s)) s (I.eA ((leftNbr S s).map f)) (f s)
      rw [abs_le] at hA hB hfs
      have b1 := I.M_max_nonneg_le hα.le (a := (s - f s + (I.eB (rightNbr S s) -
        I.eB ((rightNbr S s).map f))) / 2) (by linarith)
      have b2 := I.M_max_nonneg_le hα.le (a := (I.eA ((leftNbr S s).map f) - I.eA (leftNbr S s) +
        (f s - s)) / 2) (by linarith)
      linarith
    have hu'0 : 0 ≤ utilSet I.μ (S.image f) (f s) := utilSet_nonneg I.toVM _ _
    -- real stand-ins
    set A := I.eA a0
    set B := I.eB b0
    set A' := I.eA (a0.map f)
    set B' := I.eB (b0.map f)
    have hA : |A' - A| ≤ α := I.eA_map hα.le a0 (fun p hp => hclose p (hTS (ha0T p hp)))
    have hB : |B' - B| ≤ α := I.eB_map hα.le b0 (fun p hp => hclose p (hTS (hb0T p hp)))
    have hA's : A' < s' := by
      have := leftNbr_lt (T.image f) s'; rw [ha0] at this; exact I.eA_lt _ hs'0 this
    have hsB' : s' < B' := by
      have := lt_rightNbr (T.image f) s'; rw [hb0] at this; exact I.lt_eB _ hs'R' this
    rw [hL1]
    by_cases hn : min I.R (B - δ) < max 0 (A + δ)
    · have := I.narrow_dev A A' B B' s' α δ hα.le hδ.le hA hB hA's hsB' hs'0 hs'R' hn
      nlinarith
    · push Not at hn
      set lo := max 0 (A + δ)
      set hi := min I.R (B - δ)
      set x := max lo (min hi s') with hxdef
      have hxlo : lo ≤ x := le_max_left _ _
      have hxhi : x ≤ hi := max_le hn (min_le_left _ _)
      have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hxlo
      have hxR : x ≤ I.R := le_trans hxhi (min_le_left _ _)
      have hAx : A + δ ≤ x := le_trans (le_max_right _ _) hxlo
      have hxB : x ≤ B - δ := le_trans hxhi (min_le_right _ _)
      have hd1 : s' < x → x - s' ≤ α + δ := by
        intro h
        have hx : x = lo := by
          rcases le_total lo (min hi s') with h' | h'
          · rw [hxdef, max_eq_right h'] at h; exact absurd (min_le_right hi s') (not_le.2 h)
          · rw [hxdef, max_eq_left h']
        have hlo : lo = A + δ := by
          rcases le_total 0 (A + δ) with h' | h'
          · exact max_eq_right h'
          · exfalso; have : lo = 0 := max_eq_left h'; linarith
        rw [abs_le] at hA; linarith
      have hd2 : x < s' → s' - x ≤ α + δ := by
        intro h
        have hx : hi ≤ x := by
          rcases le_total hi s' with h' | h'
          · rw [hxdef, min_eq_left h']; exact le_max_right _ _
          · exfalso; rw [hxdef, min_eq_right h'] at h; exact absurd (le_max_right lo s') (not_le.2 h)
        have hhi : hi = B - δ := by
          rcases le_total I.R (B - δ) with h' | h'
          · exfalso; have : hi = I.R := min_eq_left h'; linarith
          · exact min_eq_right h'
        rw [abs_le] at hB; linarith
      have hgap := I.gap_dev A A' B B' s' x α δ hα.le hδ.le hA hB hd1 hd2
      -- `x` lies strictly inside the gap `(a0, b0)` of `T`
      have ha0x : a0 < (x : WithBot ℝ) := by
        cases a0 using WithBot.recBotCoe with
        | bot => exact WithBot.bot_lt_coe x
        | coe p => exact WithBot.coe_lt_coe.2 (by simp only [A, eA, botElim_coe', id] at hAx; linarith)
      have hxb0 : (x : WithTop ℝ) < b0 := by
        cases b0 using WithTop.recTopCoe with
        | top => exact WithTop.coe_lt_top x
        | coe q => exact WithTop.coe_lt_coe.2 (by simp only [B, eB, topElim_coe', id] at hxB; linarith)
      have hxT : x ∉ T := fun h => hbtw x h ha0x hxb0
      have hlT : leftNbr T x = a0 := by
        apply leftNbr_eq_of
        · intro b hb hbx
          by_contra hc; push Not at hc
          exact hbtw b hb hc (lt_trans (WithTop.coe_lt_coe.2 hbx) hxb0)
        · intro p hp; exact ⟨ha0T p hp, WithBot.coe_lt_coe.1 (hp ▸ ha0x)⟩
      have hrT : rightNbr T x = b0 := by
        apply rightNbr_eq_of
        · intro b hb hbx
          by_contra hc; push Not at hc
          exact hbtw b hb (lt_trans ha0x (WithBot.coe_lt_coe.2 hbx)) hc
        · intro p hp; exact ⟨hb0T p hp, WithTop.coe_lt_coe.1 (hp ▸ hxb0)⟩
      have hux : utilSet I.μ (insert x T) x = I.G (mid x B) - I.G (mid A x) := by
        rw [utilSet_insert_self, hlT, hrT]
        exact I.utilTriple_eA _ x _ hx0 hxR ha0x hxb0
      have hgain : utilSet I.μ (insert x T) x - utilSet I.μ S s ≤ ε := by
        by_cases hxS : x ∈ S
        · have hxs : x = s := by
            by_contra hne; exact hxT (Finset.mem_erase.2 ⟨hne, hxS⟩)
          rw [hxs, hTdef, Finset.insert_erase hs]; linarith
        · apply heq s hs x ⟨hx0, hxR⟩ hxS
          intro t ht hts
          have htT : t ∈ T := Finset.mem_erase.2 ⟨hts, ht⟩
          by_cases h1 : a0 < (t : WithBot ℝ)
          · have h2 : ¬ (t : WithTop ℝ) < b0 := fun h2 => hbtw t htT h1 h2
            cases b0 using WithTop.recTopCoe with
            | top => exact absurd (WithTop.coe_lt_top t) h2
            | coe q =>
              have hqt : q ≤ t := by simpa using h2
              simp only [B, eB, topElim_coe', id] at hxB
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · cases a0 using WithBot.recBotCoe with
            | bot => exact absurd (WithBot.bot_lt_coe t) h1
            | coe p =>
              have hpt : t ≤ p := by simpa using h1
              simp only [A, eA, botElim_coe', id] at hAx
              rw [abs_of_nonneg (by linarith)]; linarith
      rw [hux] at hgain
      nlinarith

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma delta0_eq (m : ℕ) (M R ε : ℝ) (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε) :
    delta0 m M R ε = 1 / (2000 * (M + 1) * ((m : ℝ) + 1) * (M / ε + 1 / R + 1)) := by
  unfold delta0; rw [abs_of_pos hM, abs_of_pos hR, abs_of_pos hε]

lemma delta0_Meps (m : ℕ) (M R ε : ℝ) (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε) :
    M * delta0 m M R ε ≤ ε / 2000 := by
  rw [delta0_eq m M R ε hM hR hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have h2 : M / ε ≤ M / ε + 1 / R + 1 := by have : 0 ≤ 1 / R := by positivity
                                            linarith
  have h3 : M = ε * (M / ε) := by field_simp
  have hMe : 0 ≤ M / ε := by positivity
  have h4 : M / ε ≤ (M + 1) * ((m : ℝ) + 1) * (M / ε + 1 / R + 1) := by
    have : 1 ≤ (M + 1) * ((m : ℝ) + 1) := by nlinarith
    nlinarith
  calc M * 2000 = 2000 * ε * (M / ε) := by rw [h3]; field_simp
    _ ≤ 2000 * ε * ((M + 1) * ((m : ℝ) + 1) * (M / ε + 1 / R + 1)) := by gcongr
    _ = ε * (2000 * (M + 1) * ((m : ℝ) + 1) * (M / ε + 1 / R + 1)) := by ring

lemma delta0_inv (m : ℕ) (M R ε : ℝ) (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε) :
    delta0 m M R ε * (4 * M / ε + 1 / R) ≤ 1 / 100 := by
  rw [delta0_eq m M R ε hM hR hε, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hX : 0 ≤ M / ε + 1 / R := by positivity
  have h4 : 4 * M / ε + 1 / R ≤ 4 * (M / ε + 1 / R + 1) := by
    have : 4 * M / ε = 4 * (M / ε) := by ring
    have : 0 ≤ 1 / R := by positivity
    linarith
  have h5 : 1 ≤ (M + 1) * ((m : ℝ) + 1) := by nlinarith
  have h6 : 0 ≤ M / ε + 1 / R + 1 := by linarith
  nlinarith

lemma delta0_qsep (m : ℕ) (M R ε : ℝ) (hM : 0 < M) (hR : 0 < R) (hε : 0 < ε) :
    delta0 m M R ε * (((m : ℝ) + 1) * M) ≤ 1 / 2000 := by
  rw [delta0_eq m M R ε hM hR hε, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
  have h2 : 1 ≤ M / ε + 1 / R + 1 := by
    have : 0 ≤ M / ε := by positivity
    have : 0 ≤ 1 / R := by positivity
    linarith
  have h3 : 0 ≤ ((m : ℝ) + 1) * M := by positivity
  nlinarith

/-- Claim 3 as stated on the platform. -/
theorem claim_3' : ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ, (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / (4 * (m : ℝ)) →
    (∃ N : ℕ, 1 / alphaOf I.M ε = (N : ℝ)) → (∃ N : ℕ, I.R / alphaOf I.M ε = (N : ℝ)) →
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
    ∀ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S → IsSeparated δ S →
      IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S →
      (↑(roundSec4 (alphaOf I.M ε) S) : Set ℝ) ⊆ alphaGrid I.R (alphaOf I.M ε) ∧
      IsProfile (Set.Icc 0 I.R) m (roundSec4 (alphaOf I.M ε) S) ∧
      IsSeparated δ (roundSec4 (alphaOf I.M ε) S) ∧
      IsEpsEq I.μ (Set.Icc 0 I.R) δ (2 * ε) (roundSec4 (alphaOf I.M ε) S) := by
  refine ⟨delta0, fun m M R ε => ⟨delta0_pos m M R ε, delta0_M m M R ε⟩, ?_⟩
  intro I m hm ε hε hεm _ ⟨N, hN⟩ δ hδ hδ0 S ⟨hSP, hcard⟩ _ heq
  have hM := I.M_pos
  have hR := I.R_pos
  set α := alphaOf I.M ε with hαdef
  have hα : 0 < α := by rw [hαdef, alphaOf]; positivity
  have hMα : I.M * α = ε / 4 := by rw [hαdef, alphaOf]; field_simp
  have hMδ0 := delta0_Meps m I.M I.R ε hM hR hε
  have hMδ : I.M * δ ≤ ε / 2000 := le_trans (mul_le_mul_of_nonneg_left hδ0 hM.le) hMδ0
  have hδα : δ ≤ α := by
    have : I.M * δ ≤ I.M * α := by rw [hMα]; linarith
    exact le_of_mul_le_mul_left this hM
  have hRN : I.R = (N : ℝ) * α := by rw [← hN]; field_simp
  exact I.claim3_gen S hSP m hcard hm ε δ α hε hεm hδ hα hMα.le hδα (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hδ0 hM.le) (delta0_M_m m I.M I.R ε hM hm)) N hRN heq

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- The witness part of `RHSPred` for an explicit set `T`. -/
def TP (μ : Measure ℝ) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) (T : Finset ℝ) : Prop :=
  (↑T : Set ℝ) ⊆ P ∧ T.card = k + 1 ∧ T.min = (s : WithTop ℝ) ∧
    rightNbr T s = r ∧
    (∀ t ∈ T, BestUBound μ Q (leftNbr (T ∪ botSet l) t) (rightNbr (T ∪ botSet l) t)
      (utilSet μ (T ∪ botSet l) t + ε)) ∧
    (∀ t ∈ T, mu ≤ utilSet μ (T ∪ botSet l) t) ∧
    (∀ z ∈ Q, l ≤ (z : WithBot ℝ) → z ∉ T ∪ botSet l → utilSet μ (insert z (T ∪ botSet l)) z ≤ md)

lemma TP_base (μ : Measure ℝ) (P Q : Set ℝ) (ε : ℝ) (l : WithBot ℝ) (s : ℝ) (mu md : ℝ)
    (hs : s ∈ P) (hls : l < (s : WithBot ℝ)) (hc : CellSem μ Q ε l s ⊤ mu md) :
    TP μ Q P ε 0 l s ⊤ mu md {s} := by
  obtain ⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩ := hc
  have hT : ({s} : Finset ℝ).min = (s : WithTop ℝ) := Finset.min_singleton
  have hr : rightNbr {s} s = ⊤ := (rightNbr_top_iff _ _).2 (by simp)
  refine ⟨by simpa using hs, by simp, hT, hr, ?_, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    obtain ⟨e1, e2⟩ := nbrs_min {t} l t ⊤ hT hr hls
    rw [e1, e2, utilSet_min μ {t} l t ⊤ hT hr hls]
    exact hbu
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    rw [utilSet_min μ {t} l t ⊤ hT hr hls]; exact hmuu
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

lemma TP_step {R : ℝ} (V : VoterMeasure R) (P Q : Set ℝ) (ε : ℝ) (k : ℕ) (l : WithBot ℝ)
    (s r' : ℝ) (u : WithTop ℝ) (mu md mu' md' : ℝ) (hs : s ∈ P) (hls : l < (s : WithBot ℝ))
    (hc : CellSem V.μ Q ε l s (r' : WithTop ℝ) mu md) (hl1 : mu ≤ mu') (hl3 : md' ≤ md)
    (T' : Finset ℝ) (hT'P : TP V.μ Q P ε k (s : WithBot ℝ) r' u mu' md' T') :
    TP V.μ Q P ε (k + 1) l s (r' : WithTop ℝ) mu md (insert s T') := by
  obtain ⟨-, hsr, h1, hbu, hmuu, hbl, hbr⟩ := hc
  obtain ⟨hT'P, hcard', hT', hr', ha', hb', hc'⟩ := hT'P
  have hsr' : s < r' := WithTop.coe_lt_coe.1 hsr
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
  refine ⟨?_, ?_, hT, hr, ?_, ?_, ?_⟩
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

/-- A witness with explicit set is an `ϵ`-equilibrium. -/
theorem eps_of_TP {R : ℝ} (V : VoterMeasure R) (Q P : Set ℝ) (ε : ℝ) (k : ℕ) (s : ℝ)
    (r : WithTop ℝ) (mu md : ℝ) (T : Finset ℝ) (h1 : md - ε ≤ mu)
    (h : TP V.μ Q P ε k ⊥ s r mu md T) :
    IsProfile P (k + 1) T ∧ IsEpsEq V.μ Q 0 ε T := by
  have := eps_of_RHS V Q P ε k s r mu md ⟨h1, T, h⟩
  obtain ⟨hTP, hcard, -, -, ha, hb, hc⟩ := h
  simp only [botSet_bot, Finset.union_empty] at ha hb hc
  refine ⟨⟨hTP, hcard⟩, ?_⟩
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

end HotellingEq


set_option autoImplicit false
noncomputable section
namespace HotellingEq
open MeasureTheory Counted

/-- The candidate list of one traceback step. -/
def tbCands (D : DPSpec) (m i : ℕ) : List (WithTop ℝ × ℝ × ℝ) :=
  (nextDom D (decide (i + 1 = m))).flatMap fun t => D.vals.flatMap fun mu' => D.vals.map fun md' => (t, mu', md')

/-- The test of one traceback step. -/
def tbPred (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) (i : ℕ) (s r' mu md : ℝ) (c : WithTop ℝ × ℝ × ℝ) :
    Counted Bool := do
  let g ← ltTop r' c.1
  charge 3
  let v ← lookupLayer (tb (m - (i + 1))) (s : WithBot ℝ) r' c.1 c.2.1 c.2.2
  pure (g && D.link mu md c.2.1 c.2.2 && v)

lemma traceback_succ (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) (fuel i : ℕ) (s r' mu md : ℝ)
    (h : ¬ m ≤ i) (c : WithTop ℝ × ℝ × ℝ)
    (hc : (findL (tbCands D m i) (tbPred D m tb i s r' mu md)).val = some c) :
    (traceback D m tb (fuel + 1) i s (r' : WithTop ℝ) mu md).val =
      s :: (traceback D m tb fuel (i + 1) r' c.1 c.2.1 c.2.2).val := by
  simp only [traceback, if_neg h, topElim_coe', bind_val']
  unfold tbCands tbPred at hc
  rw [hc]
  simp [bind_val', pure_val']

end HotellingEq

namespace HotellingEq
open MeasureTheory Counted

lemma traceback_stop (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) (fuel i : ℕ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) (h : m ≤ i) : (traceback D m tb (fuel + 1) i s r mu md).val = [s] := by
  simp [traceback, h, pure_val']

lemma mem_tbCands (D : DPSpec) (m i : ℕ) (c : WithTop ℝ × ℝ × ℝ) :
    c ∈ tbCands D m i ↔ c.1 ∈ nextDom D (decide (i + 1 = m)) ∧ c.2.1 ∈ D.vals ∧ c.2.2 ∈ D.vals := by
  obtain ⟨t, a, b⟩ := c
  simp [tbCands]

lemma tbPred_val (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) (i : ℕ) (s r' mu md : ℝ)
    (c : WithTop ℝ × ℝ × ℝ) :
    (tbPred D m tb i s r' mu md c).val = true ↔ (r' : WithTop ℝ) < c.1 ∧
      D.link mu md c.2.1 c.2.2 = true ∧ tb (m - (i + 1)) (s : WithBot ℝ) r' c.1 c.2.1 c.2.2 = true := by
  simp [tbPred, bind_val', pure_val', ltTop, lookupLayer, charge, and_assoc]

/-- **Traceback correctness**: following the table from a cell with value `1` produces an explicit
witness set. -/
theorem traceback_spec {R : ℝ} (V : VoterMeasure R) (D : DPSpec) (P Q : Set ℝ) (ε : ℝ)
    (hpos : ∀ x, x ∈ D.pos ↔ x ∈ P)
    (hvals : ∀ x ∈ D.vals, 0 ≤ x)
    (hcell : ∀ l s r mu md, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) → s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem V.μ Q ε l s r mu md))
    (hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md))
    (m : ℕ) (tb : ℕ → Layer) (htb : ∀ t, t + 1 ≤ m → tb t = Lsem D t) :
    ∀ k fuel i (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ), i + k = m → k + 1 ≤ fuel →
      (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) → s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → l < (s : WithBot ℝ) → mu ∈ D.vals → md ∈ D.vals →
      Lsem D k l s r mu md = true →
      md - ε ≤ mu ∧ TP V.μ Q P ε k l s r mu md (traceback D m tb fuel i s r mu md).val.toFinset := by
  intro k
  induction k with
  | zero =>
    intro fuel i l s r mu md hik hf hlP hs hrP hls hmu hmd hL
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [traceback_stop D m tb f i s r mu md (by omega)]
    rw [Lsem_zero, hcell _ _ _ _ _ hlP hs hrP (hvals md hmd)] at hL
    obtain ⟨hc, rfl⟩ := hL
    refine ⟨hc.2.2.1, ?_⟩
    simpa using TP_base V.μ P Q ε l s mu md hs hls hc
  | succ t ih =>
    intro fuel i l s r mu md hik hf hlP hs hrP hls hmu hmd hL
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [Lsem_succ, hcell _ _ _ _ _ hlP hs hrP (hvals md hmd)] at hL
    obtain ⟨hc, r', rfl, u, hu, mu', hmu', md', hmd', hru, hl, hnext⟩ := hL
    have hdec : decide (i + 1 = m) = decide (t = 0) := by
      by_cases ht : t = 0 <;> simp [ht] <;> omega
    have hmi : m - (i + 1) = t := by omega
    have htbt : tb (m - (i + 1)) = Lsem D t := by rw [hmi]; exact htb t (by omega)
    -- the search finds a witness
    obtain ⟨c, hcf⟩ : ∃ c, (findL (tbCands D m i) (tbPred D m tb i s r' mu md)).val = some c := by
      cases hfo : (findL (tbCands D m i) (tbPred D m tb i s r' mu md)).val with
      | some c => exact ⟨c, rfl⟩
      | none =>
        exfalso
        have := ((findL_val _ _).1.1 hfo) (u, mu', md')
          ((mem_tbCands D m i _).2 ⟨by rw [hdec]; exact hu, hmu', hmd'⟩)
        have h2 : (tbPred D m tb i s r' mu md (u, mu', md')).val = true :=
          (tbPred_val D m tb i s r' mu md _).2 ⟨hru, hl, by rw [htbt]; exact hnext⟩
        rw [this] at h2; exact absurd h2 (by simp)
    obtain ⟨hcm, hcp⟩ := (findL_val _ _).2 c hcf
    rw [mem_tbCands, hdec] at hcm
    rw [tbPred_val, htbt] at hcp
    obtain ⟨hcu, hcmu, hcmd⟩ := hcm
    obtain ⟨hrc, hlc, hLc⟩ := hcp
    rw [traceback_succ D m tb f i s r' mu md (by omega) c hcf, List.toFinset_cons]
    have hcP : ∀ a : ℝ, c.1 = (a : WithTop ℝ) → a ∈ P := by
      intro a ha
      rcases (mem_nextDom D _ c.1).1 hcu with ⟨-, hu'⟩ | ⟨-, b, hb, hb'⟩
      · rw [hu'] at ha; exact absurd ha (by simp)
      · rw [hb'] at ha; have := WithTop.coe_injective ha; subst this; exact (hpos _).1 hb
    have hsr' : s < r' := WithTop.coe_lt_coe.1 hc.2.1
    obtain ⟨-, hTP⟩ := ih f (i + 1) (s : WithBot ℝ) r' c.1 c.2.1 c.2.2 (by omega) (by omega)
      (fun a ha => (WithBot.coe_injective ha) ▸ hs) (hrP r' rfl) hcP (WithBot.coe_lt_coe.2 hsr')
      hcmu hcmd hLc
    rw [hlink] at hlc
    exact ⟨hc.2.2.1, TP_step V P Q ε t l s r' c.1 mu md c.2.1 c.2.2 hs hls hc hlc.1 hlc.2.2 _ hTP⟩

end HotellingEq

namespace HotellingEq
open MeasureTheory Counted

lemma mem_startDom (D : DPSpec) (c : ℝ × WithTop ℝ × ℝ × ℝ) :
    c ∈ startDom D ↔ c.1 ∈ D.pos ∧ c.2.1 ∈ rightDom D.pos ∧ c.2.2.1 ∈ D.vals ∧ c.2.2.2 ∈ D.vals := by
  obtain ⟨a, b, c, d⟩ := c
  simp [startDom]

/-- **`solveDP` finds and outputs an `ϵ`-equilibrium** whenever the final test has a witness. -/
theorem solveDP_spec {R : ℝ} (V : VoterMeasure R) (D : DPSpec) (P Q : Set ℝ) (ε : ℝ)
    (hpos : ∀ x, x ∈ D.pos ↔ x ∈ P)
    (hvals : ∀ x ∈ D.vals, 0 ≤ x)
    (hcell : ∀ l s r mu md, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ P) → s ∈ P →
      (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ P) → 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem V.μ Q ε l s r mu md))
    (hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔ (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' ≤ md))
    (m : ℕ) (hm : 1 ≤ m)
    (hex : ∃ s1 ∈ D.pos, ∃ s2 ∈ rightDom D.pos, ∃ mu ∈ D.vals, ∃ md ∈ D.vals,
      Lsem D (m - 1) ⊥ s1 s2 mu md = true) :
    ∃ L, (solveDP D m).val = some L ∧ IsProfile P m L.toFinset ∧ IsEpsEq V.μ Q 0 ε L.toFinset := by
  set tb := (tables D m (m - 1)).val with htbdef
  have htb : ∀ t, t + 1 ≤ m → tb t = Lsem D t := fun t ht => tables_val D m (m - 1) t (by omega)
  set p : ℝ × WithTop ℝ × ℝ × ℝ → Counted Bool :=
    fun c => lookupLayer (tb (m - 1)) ⊥ c.1 c.2.1 c.2.2.1 c.2.2.2 with hpdef
  obtain ⟨s1, hs1, s2, hs2, mu, hmu, md, hmd, hL⟩ := hex
  obtain ⟨c, hcf⟩ : ∃ c, (findL (startDom D) p).val = some c := by
    cases hfo : (findL (startDom D) p).val with
    | some c => exact ⟨c, rfl⟩
    | none =>
      exfalso
      have := ((findL_val _ _).1.1 hfo) (s1, s2, mu, md) ((mem_startDom D _).2 ⟨hs1, hs2, hmu, hmd⟩)
      have h2 : (p (s1, s2, mu, md)).val = true := by
        simp only [hpdef, lookupLayer]; rw [htb (m - 1) (by omega)]; exact hL
      rw [this] at h2; exact absurd h2 (by simp)
  obtain ⟨hcm, hcp⟩ := (findL_val _ _).2 c hcf
  rw [mem_startDom] at hcm
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hcm
  have hLc : Lsem D (m - 1) ⊥ c.1 c.2.1 c.2.2.1 c.2.2.2 = true := by
    simp only [hpdef, lookupLayer] at hcp; rwa [htb (m - 1) (by omega)] at hcp
  have hc2P : ∀ a : ℝ, c.2.1 = (a : WithTop ℝ) → a ∈ P := by
    intro a ha; exact (hpos a).1 ((mem_rightDom _ _).1 hc2 a ha)
  obtain ⟨h1, hTP⟩ := traceback_spec V D P Q ε hpos hvals hcell hlink m tb htb (m - 1) m 1 ⊥
    c.1 c.2.1 c.2.2.1 c.2.2.2 (by omega) (by omega) (fun a ha => absurd ha (WithBot.bot_ne_coe))
    ((hpos _).1 hc1) hc2P (WithBot.bot_lt_coe _) hc3 hc4 hLc
  obtain ⟨hP, hE⟩ := eps_of_TP V Q P ε (m - 1) _ _ _ _ _ h1 hTP
  rw [Nat.sub_add_cancel hm] at hP
  refine ⟨_, ?_, hP, hE⟩
  simp only [solveDP, bind_val']
  rw [← htbdef]
  change (match (findL (startDom D) p).val with
    | none => pure none
    | some c => do
        let L ← traceback D m tb m 1 c.1 c.2.1 c.2.2.1 c.2.2.2
        pure (some L) : Counted (Option (List ℝ))).val = _
  rw [hcf]
  simp [bind_val', pure_val']

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

/-- A point strictly between the neighbours of `s'` has the same neighbours. -/
lemma nbrs_between (X : Finset ℝ) {s' y : ℝ} (hs' : s' ∉ X)
    (h1 : leftNbr X s' < (y : WithBot ℝ)) (h2 : (y : WithTop ℝ) < rightNbr X s') :
    leftNbr X y = leftNbr X s' ∧ rightNbr X y = rightNbr X s' := by
  constructor
  · apply leftNbr_eq_of
    · intro b hb hby
      have hbs : b ≠ s' := fun e => hs' (e ▸ hb)
      rcases lt_or_gt_of_ne hbs with h | h
      · exact leftNbr_le X s' hb h
      · exfalso
        have := rightNbr_le X s' hb h
        exact absurd (lt_of_lt_of_le h2 this) (not_lt.2 (WithTop.coe_le_coe.2 hby.le))
    · intro a ha
      exact ⟨(leftNbr_mem ha).1, WithBot.coe_lt_coe.1 (ha ▸ h1)⟩
  · apply rightNbr_eq_of
    · intro b hb hby
      have hbs : b ≠ s' := fun e => hs' (e ▸ hb)
      rcases lt_or_gt_of_ne hbs with h | h
      · exfalso
        have := leftNbr_le X s' hb h
        exact absurd (lt_of_le_of_lt this h1) (not_lt.2 (WithBot.coe_le_coe.2 hby.le))
      · exact rightNbr_le X s' hb h
    · intro a ha
      exact ⟨(rightNbr_mem ha).1, WithTop.coe_lt_coe.1 (ha ▸ h2)⟩

namespace DensityInstance

variable (I : DensityInstance)

lemma W_lip (A B x y : ℝ) :
    (I.G (mid x B) - I.G (mid A x)) - (I.G (mid y B) - I.G (mid A y)) ≤ I.M * |x - y| := by
  have h1 := I.G_mid_diff y B x B
  have h2 := I.G_mid_diff A x A y
  have hM := I.M_pos
  have k3 : max 0 ((x - y + (B - B)) / 2) + max 0 ((A - A + (y - x)) / 2) ≤ |x - y| := by
    rcases le_total y x with h | h
    · rw [max_eq_left (b := (A - A + (y - x)) / 2) (by linarith), abs_of_nonneg (by linarith)]
      have : max 0 ((x - y + (B - B)) / 2) = (x - y) / 2 := by rw [max_eq_right] <;> linarith
      linarith
    · rw [max_eq_left (b := (x - y + (B - B)) / 2) (by linarith), abs_of_nonpos (by linarith)]
      have : max 0 ((A - A + (y - x)) / 2) = (y - x) / 2 := by rw [max_eq_right] <;> linarith
      linarith
  have := mul_le_mul_of_nonneg_left k3 hM.le
  rw [mul_add] at this
  linarith

/-- A grid `ϵ'`-equilibrium is a continuum `(ϵ' + Mα)`-equilibrium. -/
theorem grid_to_cont (T : Finset ℝ) (α : ℝ) (hα : 0 < α) (N : ℕ) (hRN : I.R = (N : ℝ) * α)
    (hT : ∀ t ∈ T, ∃ j : ℕ, j ≤ N ∧ t = (j : ℝ) * α) (ε' : ℝ) (hε' : 0 ≤ ε')
    (heq : IsEpsEq I.μ {y | ∃ j : ℕ, j ≤ N ∧ y = (j : ℝ) * α} 0 ε' T) (δ : ℝ) :
    IsEpsEq I.μ (Set.Icc 0 I.R) δ (ε' + I.M * α) T := by
  have hM := I.M_pos
  have hMα : 0 < I.M * α := mul_pos hM hα
  have hT0 : ∀ t ∈ T, 0 ≤ t ∧ t ≤ I.R := by
    intro t ht; obtain ⟨j, hj, rfl⟩ := hT t ht
    refine ⟨by positivity, ?_⟩
    rw [hRN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le
  intro s hs s' ⟨hs'0, hs'R⟩ hs'T _
  have hs0 := hT0 s hs
  set X := T.erase s with hXdef
  have hs'X : s' ∉ X := fun h => hs'T (Finset.mem_of_mem_erase h)
  set A := leftNbr X s'
  set B := rightNbr X s'
  have hAs' : A < (s' : WithBot ℝ) := leftNbr_lt X s'
  have hs'B : (s' : WithTop ℝ) < B := lt_rightNbr X s'
  have hu' : utilSet I.μ (insert s' X) s' = I.G (mid s' (I.eB B)) - I.G (mid (I.eA A) s') := by
    rw [utilSet_insert_self]; exact I.utilTriple_eA _ s' _ hs'0 hs'R hAs' hs'B
  have hus : 0 ≤ utilSet I.μ T s := utilSet_nonneg I.toVM _ _
  -- grid points around `s'`
  set j := ⌊s' / α⌋₊ with hjdef
  have hj1 : (j : ℝ) * α ≤ s' := by
    have := Nat.floor_le (div_nonneg hs'0 hα.le)
    calc (j : ℝ) * α ≤ s' / α * α := mul_le_mul_of_nonneg_right this hα.le
      _ = s' := by field_simp
  have hj2 : s' < ((j : ℝ) + 1) * α := by
    have := Nat.lt_floor_add_one (s' / α)
    calc s' = s' / α * α := by field_simp
      _ < ((j : ℝ) + 1) * α := mul_lt_mul_of_pos_right this hα
  have hjN : j ≤ N := by
    have : (j : ℝ) * α ≤ (N : ℝ) * α := by linarith
    exact_mod_cast le_of_mul_le_mul_right this hα
  by_cases hgrid : s' = (j : ℝ) * α
  · have := heq s hs s' ⟨j, hjN, hgrid⟩ hs'T (fun t _ _ => abs_nonneg _)
    change utilSet I.μ (insert s' X) s' - _ ≤ ε' at this
    linarith
  have hj1' : (j : ℝ) * α < s' := lt_of_le_of_ne hj1 (Ne.symm hgrid)
  have hjN' : j + 1 ≤ N := by
    have : (j : ℝ) * α < (N : ℝ) * α := by linarith
    have : j < N := by exact_mod_cast lt_of_mul_lt_mul_right this hα.le
    omega
  -- neighbours are grid points outside `(jα, (j+1)α)`
  have hAle : I.eA A ≤ (j : ℝ) * α := by
    cases hA : A using WithBot.recBotCoe with
    | bot => simp only [eA, botElim_bot']; have : (0 : ℝ) ≤ (j : ℝ) * α := by positivity
             linarith [I.R_pos]
    | coe p =>
      simp only [eA, botElim_coe', id]
      obtain ⟨hpX, hps⟩ := leftNbr_mem hA
      obtain ⟨k, -, rfl⟩ := hT p (Finset.mem_of_mem_erase hpX)
      have : (k : ℝ) < (j : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_trans hps hj2) hα.le
      have : k ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hα.le
  have hBge : ((j : ℝ) + 1) * α ≤ I.eB B := by
    cases hB : B using WithTop.recTopCoe with
    | top => simp only [eB, topElim_top']
             have : ((j : ℝ) + 1) * α ≤ I.R := by
               rw [hRN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjN') hα.le
             linarith [I.R_pos]
    | coe q =>
      simp only [eB, topElim_coe', id]
      obtain ⟨hqX, hsq⟩ := rightNbr_mem hB
      obtain ⟨k, -, rfl⟩ := hT q (Finset.mem_of_mem_erase hqX)
      have : (j : ℝ) < k := lt_of_mul_lt_mul_right (lt_trans hj1' hsq) hα.le
      have : j + 1 ≤ k := by exact_mod_cast this
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hα.le
  -- either the gap is the single interval, or there is a grid point `h` inside it
  by_cases hnar : I.eA A = (j : ℝ) * α ∧ I.eB B = ((j : ℝ) + 1) * α
  · rw [hu']
    have h1 : I.G (mid s' (I.eB B)) ≤ I.G (I.eB B) := I.G_mono (by unfold mid; linarith)
    have h2 : I.G (I.eA A) ≤ I.G (mid (I.eA A) s') := I.G_mono (by unfold mid; linarith)
    have h3 := I.G_lip (show I.eA A ≤ I.eB B by linarith)
    have h4 : I.eB B - I.eA A = α := by rw [hnar.1, hnar.2]; ring
    rw [h4] at h3
    linarith
  obtain ⟨h, k, hk, hhk, hAh, hhB, hhs'⟩ : ∃ h : ℝ, ∃ k : ℕ, k ≤ N ∧ h = (k : ℝ) * α ∧
      I.eA A < h ∧ h < I.eB B ∧ |s' - h| ≤ α := by
    by_cases hA' : I.eA A < (j : ℝ) * α
    · refine ⟨(j : ℝ) * α, j, hjN, rfl, hA', by linarith, ?_⟩
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hAeq : I.eA A = (j : ℝ) * α := le_antisymm hAle (not_lt.1 hA')
      have hB' : ((j : ℝ) + 1) * α < I.eB B :=
        lt_of_le_of_ne hBge (fun e => hnar ⟨hAeq, e.symm⟩)
      refine ⟨((j : ℝ) + 1) * α, j + 1, hjN', by push_cast; ring, by linarith, hB', ?_⟩
      rw [abs_of_nonpos (by linarith)]; linarith
  have hh0 : 0 ≤ h := by rw [hhk]; positivity
  have hhR : h ≤ I.R := by rw [hhk, hRN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hα.le
  have hAh' : A < (h : WithBot ℝ) := by
    cases hA : A using WithBot.recBotCoe with
    | bot => exact WithBot.bot_lt_coe h
    | coe p => rw [hA] at hAh; exact WithBot.coe_lt_coe.2 (by simpa [eA] using hAh)
  have hhB' : (h : WithTop ℝ) < B := by
    cases hB : B using WithTop.recTopCoe with
    | top => exact WithTop.coe_lt_top h
    | coe q => rw [hB] at hhB; exact WithTop.coe_lt_coe.2 (by simpa [eB] using hhB)
  obtain ⟨e1, e2⟩ := nbrs_between X hs'X hAh' hhB'
  have hhX : h ∉ X := by
    intro hhX
    rcases lt_trichotomy h s' with c | c | c
    · have := leftNbr_le X s' hhX c
      exact absurd (lt_of_lt_of_le hAh' this) (lt_irrefl _)
    · exact hs'X (c ▸ hhX)
    · have := rightNbr_le X s' hhX c
      exact absurd (lt_of_le_of_lt this hhB') (lt_irrefl _)
  have hWlip := I.W_lip (I.eA A) (I.eB B) s' h
  have hMh : I.M * |s' - h| ≤ I.M * α := mul_le_mul_of_nonneg_left hhs' hM.le
  by_cases hhT : h ∈ T
  · -- `h = s`: compare with staying put
    have hhs : h = s := by
      by_contra hne; exact hhX (Finset.mem_erase.2 ⟨hne, hhT⟩)
    subst hhs
    have hl : leftNbr T h = A := by
      have : leftNbr T h = leftNbr X h := by
        rw [hXdef, ← leftNbr_insert_self (T.erase h) h, Finset.insert_erase hs]
      exact this.trans e1
    have hr : rightNbr T h = B := by
      have : rightNbr T h = rightNbr X h := by
        rw [hXdef, ← rightNbr_insert_self (T.erase h) h, Finset.insert_erase hs]
      exact this.trans e2
    have huh : utilSet I.μ T h = I.G (mid h (I.eB B)) - I.G (mid (I.eA A) h) := by
      rw [I.utilSet_eA T hh0 hhR, hl, hr]
    rw [hu', huh]; linarith
  · have hg := heq s hs h ⟨k, hk, hhk⟩ hhT (fun t _ _ => abs_nonneg _)
    have huh : utilSet I.μ (insert h X) h = I.G (mid h (I.eB B)) - I.G (mid (I.eA A) h) := by
      rw [utilSet_insert_self, e1, e2]; exact I.utilTriple_eA _ h _ hh0 hhR hAh' hhB'
    rw [huh] at hg
    rw [hu']; linarith

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma quantilesC_val (m : ℕ) (Cut : ℝ → ℝ → ℝ) :
    (quantilesC m Cut).val = (List.range' 1 m).map (fun i : ℕ => Cut 0 ((i : ℝ) / ((m : ℝ) + 1))) := by
  simp [quantilesC, bind_val', mapL_val, add, div, query]

namespace DensityInstance

variable (I : DensityInstance)

lemma G_abs_lip (x y : ℝ) : |I.G x - I.G y| ≤ I.M * |x - y| := by
  rcases le_total x y with h | h
  · have := I.G_lip h; have := I.G_mono h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have := I.G_lip h; have := I.G_mono h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma G_continuous : Continuous I.G := by
  have hM := I.M_pos
  apply Metric.continuous_iff.2
  intro x e he
  refine ⟨e / I.M, div_pos he hM, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |I.G y - I.G x| ≤ I.M * |y - x| := I.G_abs_lip y x
    _ < I.M * (e / I.M) := mul_lt_mul_of_pos_left hy hM
    _ = e := by field_simp

lemma G_surj {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) : ∃ y ∈ Set.Icc 0 I.R, I.G y = v := by
  have h := intermediate_value_Icc I.R_pos.le I.G_continuous.continuousOn
  rw [I.G_neg le_rfl, I.G_top le_rfl] at h
  exact h hv

/-- The quantile `Cut(0, v)` for `0 < v < 1`. -/
lemma cut_spec (Cut : ℝ → ℝ → ℝ) (hCut : I.CutSpec Cut) {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    0 ≤ Cut 0 v ∧ Cut 0 v < I.R ∧ I.G (Cut 0 v) = v := by
  have h0 : I.G 0 = 0 := I.G_neg le_rfl
  obtain ⟨y, hy, hGy⟩ := I.G_surj ⟨hv0.le, hv1.le⟩
  have := (hCut 0 ⟨le_rfl, I.R_pos.le⟩ v ⟨hv0.le, hv1.le⟩).1
    ⟨y, hy.1, by rw [cdf_eq_G, cdf_eq_G, h0, hGy, sub_zero]⟩
  rw [cdf_eq_G, cdf_eq_G, h0, sub_zero] at this
  refine ⟨this.1, ?_, this.2⟩
  by_contra h; push Not at h
  have := I.G_top h
  linarith

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

/-- Between two points whose `G`-values are multiples of `w`, with no quantile strictly between,
the mass is at most `w`. -/
lemma gap_w (Q : Finset ℝ) (m : ℕ) (w : ℝ) (hw : 0 < w)
    (hall : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ x ∈ Q, I.G x = (k : ℝ) * w)
    (a b : ℝ) (ka kb : ℕ) (hka : I.G a = (ka : ℝ) * w) (hkb : I.G b = (kb : ℝ) * w)
    (hkb' : kb ≤ m + 1) (hnone : ∀ x ∈ Q, ¬ (a < x ∧ x < b)) : I.G b - I.G a ≤ w := by
  by_contra hc; push Not at hc
  rw [hka, hkb] at hc
  have h1 : (ka : ℝ) + 1 < kb := by
    by_contra h; push Not at h
    have : ((kb : ℝ) - ka) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) hw.le
    linarith
  have h1' : ka + 1 < kb := by exact_mod_cast h1
  obtain ⟨x, hx, hGx⟩ := hall (ka + 1) (by omega) (by omega)
  apply hnone x hx
  constructor
  · by_contra h; push Not at h
    have := I.G_mono h
    rw [hGx, hka] at this; push_cast at this; nlinarith
  · by_contra h; push Not at h
    have := I.G_mono h
    rw [hGx, hkb] at this; push_cast at this
    have : ((kb : ℝ)) * w < ((ka : ℝ) + 1) * w := mul_lt_mul_of_pos_right (by
      have : (kb : ℝ) ≤ ka + 1 := by
        by_contra h2; push Not at h2
        exact absurd h1 (by linarith)
      exact absurd h1 (by linarith)) hw
    linarith

/-- **The quantile profile** (PDF p. 15): a `1/(m+1)`-equilibrium, separated by `1/((m+1)M)`. -/
theorem quantile_eq (m : ℕ) (hm : 1 ≤ m) (Cut : ℝ → ℝ → ℝ) (hCut : I.CutSpec Cut) :
    IsProfile (Set.Icc 0 I.R) m (quantilesC m Cut).val.toFinset ∧
    (∀ x ∈ (quantilesC m Cut).val.toFinset, ∀ y ∈ (quantilesC m Cut).val.toFinset, x ≠ y →
      1 / (((m : ℝ) + 1) * I.M) ≤ |x - y|) ∧
    IsEpsEq I.μ (Set.Icc 0 I.R) 0 (1 / ((m : ℝ) + 1)) (quantilesC m Cut).val.toFinset := by
  have hM := I.M_pos
  set w : ℝ := 1 / ((m : ℝ) + 1) with hwdef
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hw : 0 < w := by positivity
  set q : ℕ → ℝ := fun i => Cut 0 ((i : ℝ) / ((m : ℝ) + 1)) with hqdef
  have hq : ∀ i : ℕ, 1 ≤ i → i ≤ m → 0 ≤ q i ∧ q i < I.R ∧ I.G (q i) = (i : ℝ) * w := by
    intro i hi1 hi2
    have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hi2' : (i : ℝ) ≤ m := by exact_mod_cast hi2
    have h0 : 0 < (i : ℝ) / ((m : ℝ) + 1) := by positivity
    have h1 : (i : ℝ) / ((m : ℝ) + 1) < 1 := by rw [div_lt_one hm1]; linarith
    obtain ⟨a, b, c⟩ := I.cut_spec Cut hCut h0 h1
    refine ⟨a, b, ?_⟩
    rw [c, hwdef]; field_simp
  rw [quantilesC_val]
  set L := (List.range' 1 m).map q with hLdef
  have hmemL : ∀ x, x ∈ L.toFinset ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ q i = x := by
    intro x
    simp only [List.mem_toFinset, hLdef, List.mem_map, List.mem_range']
    constructor
    · rintro ⟨i, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨1 + j, by omega, by omega, by simp⟩
    · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, ⟨i - 1, by omega, by omega⟩, rfl⟩
  set Q := L.toFinset with hQdef
  have hGQ : ∀ x ∈ Q, ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ I.G x = (k : ℝ) * w := by
    intro x hx
    obtain ⟨i, h1, h2, rfl⟩ := (hmemL x).1 hx
    exact ⟨i, h1, h2, (hq i h1 h2).2.2⟩
  have hall : ∀ k : ℕ, 1 ≤ k → k ≤ m → ∃ x ∈ Q, I.G x = (k : ℝ) * w :=
    fun k h1 h2 => ⟨q k, (hmemL _).2 ⟨k, h1, h2, rfl⟩, (hq k h1 h2).2.2⟩
  have hQ0 : ∀ x ∈ Q, 0 ≤ x ∧ x ≤ I.R := by
    intro x hx
    obtain ⟨i, h1, h2, rfl⟩ := (hmemL x).1 hx
    exact ⟨(hq i h1 h2).1, (hq i h1 h2).2.1.le⟩
  have hqinj : ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m → q i = q j → i = j := by
    intro i j h1 h2 h3 h4 h
    have := (hq i h1 h2).2.2; rw [h, (hq j h3 h4).2.2] at this
    have : (j : ℝ) = i := mul_right_cancel₀ hw.ne' this
    exact_mod_cast this.symm
  refine ⟨⟨fun x hx => hQ0 x hx, ?_⟩, ?_, ?_⟩
  · -- `m` distinct quantiles
    rw [hQdef, List.toFinset_card_of_nodup, hLdef, List.length_map, List.length_range']
    rw [hLdef]
    apply List.Nodup.map_on _ (List.nodup_range' (step := 1) (by omega))
    intro i hi j hj h
    rw [List.mem_range'] at hi hj
    obtain ⟨i', hi', rfl⟩ := hi
    obtain ⟨j', hj', rfl⟩ := hj
    exact hqinj _ _ (by omega) (by omega) (by omega) (by omega) h
  · -- separation
    intro x hx y hy hxy
    obtain ⟨i, h1, h2, rfl⟩ := (hmemL x).1 hx
    obtain ⟨j, h3, h4, rfl⟩ := (hmemL y).1 hy
    have hij : i ≠ j := fun e => hxy (by rw [e])
    have hG := I.G_abs_lip (q i) (q j)
    rw [(hq i h1 h2).2.2, (hq j h3 h4).2.2, ← sub_mul, abs_mul, abs_of_pos hw] at hG
    have h1' : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have : w ≤ I.M * |q i - q j| := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    rw [hwdef, div_le_iff₀ hm1] at this
    nlinarith
  · -- the deviation gain is at most `w`
    intro s hs s' ⟨hs'0, hs'R⟩ hs'Q _
    have hs0 := hQ0 s hs
    set X := Q.erase s with hXdef
    have hs'X : s' ∉ X := fun h => hs'Q (Finset.mem_of_mem_erase h)
    set A := leftNbr X s'
    set B := rightNbr X s'
    have hAs' : A < (s' : WithBot ℝ) := leftNbr_lt X s'
    have hs'B : (s' : WithTop ℝ) < B := lt_rightNbr X s'
    set a := I.eA A
    set b := I.eB B
    have hu' : utilSet I.μ (insert s' X) s' = I.G (mid s' b) - I.G (mid a s') := by
      rw [utilSet_insert_self]; exact I.utilTriple_eA _ s' _ hs'0 hs'R hAs' hs'B
    change utilSet I.μ (insert s' X) s' - _ ≤ w
    rw [hu']
    have has' : a < s' := I.eA_lt _ hs'0 hAs'
    have hs'b : s' < b := I.lt_eB _ hs'R hs'B
    have hX : ∀ x ∈ X, x ≤ a ∨ b ≤ x := by
      intro x hx
      have hxs : x ≠ s' := fun e => hs'X (e ▸ hx)
      rcases lt_or_gt_of_ne hxs with h | h
      · left
        have : (x : WithBot ℝ) ≤ A := leftNbr_le X s' hx h
        cases hA : A using WithBot.recBotCoe with
        | bot => rw [hA] at this; exact absurd this (by simp)
        | coe p => rw [hA] at this; simpa [a, hA, eA] using this
      · right
        have : B ≤ (x : WithTop ℝ) := rightNbr_le X s' hx h
        cases hB : B using WithTop.recTopCoe with
        | top => rw [hB] at this; exact absurd this (by simp)
        | coe p => rw [hB] at this; simpa [b, hB, eB] using this
    obtain ⟨ka, hka⟩ : ∃ ka : ℕ, I.G a = (ka : ℝ) * w := by
      cases hA : A using WithBot.recBotCoe with
      | bot => refine ⟨0, ?_⟩; simp only [a, hA, eA, botElim_bot']
               rw [I.G_neg (by linarith [I.R_pos])]; simp
      | coe p =>
        obtain ⟨k, -, -, hk⟩ := hGQ p (Finset.mem_of_mem_erase (leftNbr_mem hA).1)
        exact ⟨k, by simpa [a, hA, eA] using hk⟩
    obtain ⟨kb, hkb, hkb'⟩ : ∃ kb : ℕ, I.G b = (kb : ℝ) * w ∧ kb ≤ m + 1 := by
      cases hB : B using WithTop.recTopCoe with
      | top =>
        refine ⟨m + 1, ?_, le_rfl⟩
        simp only [b, hB, eB, topElim_top']
        rw [I.G_top (by linarith [I.R_pos]), hwdef]; push_cast; field_simp
      | coe p =>
        obtain ⟨k, -, hk2, hk⟩ := hGQ p (Finset.mem_of_mem_erase (rightNbr_mem hB).1)
        exact ⟨k, by simpa [b, hB, eB] using hk, by omega⟩
    have hus : 0 ≤ utilSet I.μ Q s := utilSet_nonneg I.toVM _ _
    by_cases hbtw : a < s ∧ s < b
    · obtain ⟨k, -, hk2, hk⟩ := hGQ s hs
      have hAs : A < (s : WithBot ℝ) := by
        cases hA : A using WithBot.recBotCoe with
        | bot => exact WithBot.bot_lt_coe s
        | coe p => exact WithBot.coe_lt_coe.2 (by have := hbtw.1; simpa [a, hA, eA] using this)
      have hsB : (s : WithTop ℝ) < B := by
        cases hB : B using WithTop.recTopCoe with
        | top => exact WithTop.coe_lt_top s
        | coe p => exact WithTop.coe_lt_coe.2 (by have := hbtw.2; simpa [b, hB, eB] using this)
      obtain ⟨e1, e2⟩ := nbrs_between X hs'X hAs hsB
      have hQX : Q = insert s X := (Finset.insert_erase hs).symm
      have hl : leftNbr Q s = A := by rw [hQX, leftNbr_insert_self]; exact e1
      have hr : rightNbr Q s = B := by rw [hQX, rightNbr_insert_self]; exact e2
      have hus' : utilSet I.μ Q s = I.G (mid s b) - I.G (mid a s) := by
        rw [I.utilSet_eA Q hs0.1 hs0.2, hl, hr]
      have g1 : I.G s - I.G a ≤ w := by
        apply I.gap_w Q m w hw hall a s ka k hka hk (by omega)
        intro x hx ⟨h1, h2⟩
        by_cases hxs : x = s
        · exact lt_irrefl _ (hxs ▸ h2)
        · rcases hX x (Finset.mem_erase.2 ⟨hxs, hx⟩) with h | h <;> linarith [hbtw.2]
      have g2 : I.G b - I.G s ≤ w := by
        apply I.gap_w Q m w hw hall s b k kb hk hkb hkb'
        intro x hx ⟨h1, h2⟩
        by_cases hxs : x = s
        · exact lt_irrefl _ (hxs ▸ h1)
        · rcases hX x (Finset.mem_erase.2 ⟨hxs, hx⟩) with h | h <;> linarith [hbtw.1]
      rw [hus']
      rcases le_total s' s with h | h
      · have c1 : I.G (mid s' b) ≤ I.G (mid s b) := I.G_mono (by unfold mid; linarith)
        have c2 : I.G a ≤ I.G (mid a s') := I.G_mono (by unfold mid; linarith)
        have c3 : I.G (mid a s) ≤ I.G s := I.G_mono (by unfold mid; linarith [hbtw.1])
        linarith
      · have c1 : I.G (mid s' b) ≤ I.G b := I.G_mono (by unfold mid; linarith)
        have c2 : I.G (mid a s) ≤ I.G (mid a s') := I.G_mono (by unfold mid; linarith)
        have c3 : I.G s ≤ I.G (mid s b) := I.G_mono (by unfold mid; linarith [hbtw.2])
        linarith
    · have g : I.G b - I.G a ≤ w := by
        apply I.gap_w Q m w hw hall a b ka kb hka hkb hkb'
        intro x hx ⟨h1, h2⟩
        by_cases hxs : x = s
        · exact hbtw (hxs ▸ ⟨h1, h2⟩)
        · rcases hX x (Finset.mem_erase.2 ⟨hxs, hx⟩) with h | h <;> linarith
      have c1 : I.G (mid s' b) ≤ I.G b := I.G_mono (by unfold mid; linarith)
      have c2 : I.G a ≤ I.G (mid a s') := I.G_mono (by unfold mid; linarith)
      linarith

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma countUp_spec (test : ℕ → Counted Bool) : ∀ fuel n,
    n ≤ (countUp test fuel n).val ∧ (countUp test fuel n).val ≤ n + fuel ∧
    (∀ k, n ≤ k → k < (countUp test fuel n).val → (test k).val = false) ∧
    ((test (countUp test fuel n).val).val = true ∨ (countUp test fuel n).val = n + fuel) := by
  intro fuel
  induction fuel with
  | zero => intro n; simp [countUp, pure_val']; intro k h1 h2; omega
  | succ f ih =>
    intro n
    by_cases h : (test n).val = true
    · have e : (countUp test (f + 1) n).val = n := by simp [countUp, bind_val', h, pure_val']
      rw [e]; refine ⟨le_rfl, by omega, fun k h1 h2 => by omega, Or.inl h⟩
    · have e : (countUp test (f + 1) n).val = (countUp test f (n + 1)).val := by
        simp [countUp, bind_val', h]
      rw [e]
      obtain ⟨a, b, c, d⟩ := ih (n + 1)
      refine ⟨by omega, by omega, ?_, ?_⟩
      · intro k h1 h2
        rcases h1.lt_or_eq with h1 | rfl
        · exact c k (by omega) h2
        · simpa using h
      · rcases d with d | d
        · exact Or.inl d
        · right; omega

/-- The number of grid steps chosen by `gridC`. -/
def gridN (R M ε : ℝ) : ℕ :=
  (countUp (fun n => do
    let a ← mul (n : ℝ) ε
    le (4 * M * R) a) (⌈4 * M * R / ε⌉₊ + 1) 1).val

lemma gridN_test (M R ε : ℝ) (n : ℕ) :
    ((fun n : ℕ => (do
      let a ← mul (n : ℝ) ε
      le (4 * M * R) a : Counted Bool)) n).val = decide (4 * M * R ≤ (n : ℝ) * ε) := by
  simp [bind_val', mul, le]

lemma gridN_spec (R M ε : ℝ) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε) :
    1 ≤ gridN R M ε ∧ 4 * M * R ≤ (gridN R M ε : ℝ) * ε ∧
      (gridN R M ε = 1 ∨ ((gridN R M ε : ℝ) - 1) * ε < 4 * M * R) := by
  obtain ⟨a, b, c, d⟩ := countUp_spec (fun n : ℕ => (do
      let a ← mul (n : ℝ) ε
      le (4 * M * R) a : Counted Bool)) (⌈4 * M * R / ε⌉₊ + 1) 1
  simp only [gridN_test, decide_eq_true_eq, decide_eq_false_iff_not] at c d
  set N := gridN R M ε with hNdef
  change 1 ≤ N at a
  change N ≤ _ at b
  change ∀ k, 1 ≤ k → k < N → ¬ 4 * M * R ≤ (k : ℝ) * ε at c
  change 4 * M * R ≤ (N : ℝ) * ε ∨ N = 1 + (⌈4 * M * R / ε⌉₊ + 1) at d
  set K := max 1 ⌈4 * M * R / ε⌉₊
  have hK : 4 * M * R ≤ (K : ℝ) * ε := by
    have h1 : 4 * M * R / ε ≤ ⌈4 * M * R / ε⌉₊ := Nat.le_ceil _
    have h2 : (⌈4 * M * R / ε⌉₊ : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    have h3 : 4 * M * R = 4 * M * R / ε * ε := by field_simp
    rw [h3]; exact mul_le_mul_of_nonneg_right (h1.trans h2) hε.le
  have htest : 4 * M * R ≤ (N : ℝ) * ε := by
    rcases d with d | d
    · exact d
    · exfalso
      exact c K (le_max_left _ _) (by rw [d]; have := max_le_iff.2 ⟨(by omega : 1 ≤ ⌈4 * M * R / ε⌉₊ + 1),
          (by omega : ⌈4 * M * R / ε⌉₊ ≤ ⌈4 * M * R / ε⌉₊ + 1)⟩; omega) hK
  refine ⟨a, htest, ?_⟩
  rcases a.lt_or_eq with h | h
  · right
    have := c (N - 1) (by omega) (by omega)
    push Not at this
    have e : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rwa [e] at this
  · left; exact h.symm

lemma gridC_val (R M ε : ℝ) :
    (gridC R M ε).val = (List.range (gridN R M ε + 1)).map
      (fun j : ℕ => (j : ℝ) * (R / (gridN R M ε : ℝ))) := by
  simp only [gridC, bind_val', mapL_val, mul, div, gridN]

/-- The DP specification run by `approxSec4` in the grid branch. -/
def spec7 (R M ε : ℝ) (cdf : ℝ → ℝ) : DPSpec where
  pos := (gridC R M ε).val
  vals := (valsC (gridC R M ε).val (utilC (queryCdf cdf) R)).val
  cell := cellC1' (2 * ε) (utilC (queryCdf cdf) R) (bestUC (gridC R M ε).val (utilC (queryCdf cdf) R))
  link := linkC2' (2 * ε)

lemma approxSec4_big (R M ε : ℝ) (m : ℕ) (cdf : ℝ → ℝ) (Cut : ℝ → ℝ → ℝ)
    (h : 1 / (4 * (m : ℝ)) ≤ ε) : (approxSec4 R M ε m cdf Cut).val = (quantilesC m Cut).val := by
  simp only [approxSec4, bind_val', mul, div, le, decide_eq_true_eq]
  rw [if_pos h]

lemma approxSec4_grid (R M ε : ℝ) (m : ℕ) (cdf : ℝ → ℝ) (Cut : ℝ → ℝ → ℝ)
    (h : ¬ 1 / (4 * (m : ℝ)) ≤ ε) (L : List ℝ) (hL : (solveDP (spec7 R M ε cdf) m).val = some L) :
    (approxSec4 R M ε m cdf Cut).val = L := by
  simp only [approxSec4, bind_val', mul, div, le, decide_eq_true_eq]
  rw [if_neg h]
  simp only [bind_val']
  simp only [spec7] at hL
  rw [hL]
  rfl

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

namespace DensityInstance

variable (I : DensityInstance)

lemma util7_val (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) (hl : l < (z : WithBot ℝ))
    (hr : (z : WithTop ℝ) < r) : (utilC (queryCdf I.cdf) I.R l z r).val = utilTriple I.μ l z r := by
  rw [I.utilC4_val, I.util_G l z r hl hr]

lemma bestUC7_le (P : List ℝ) (p : WithBot ℝ) (q : WithTop ℝ) (v : ℝ) (hv : 0 ≤ v) :
    (bestUC P (utilC (queryCdf I.cdf) I.R) p q).val ≤ v ↔
      BestUBound I.μ {x | x ∈ P} p q v := by
  rw [bestUC_le]
  simp only [hv, true_and]
  constructor
  · intro h z hz ⟨h1, h2⟩; rw [← I.util7_val p z q h1 h2]; exact h z hz h1 h2
  · intro h z hz h1 h2; rw [I.util7_val p z q h1 h2]; exact h z hz ⟨h1, h2⟩

lemma spec7_cell (M ε : ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) (hmd : 0 ≤ md) :
    ((spec7 I.R M ε I.cdf).cell l s r mu md).val = true ↔
      CellSem I.μ {x | x ∈ (gridC I.R M ε).val} (2 * ε) l s r mu md := by
  simp only [spec7]
  rw [cellC1'_val]
  unfold CellSem
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [I.util7_val l s r h1 h2] at h4 h5
    have hu := utilTriple_nonneg I.toVM h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (I.bestUC7_le _ _ _ md hmd).1 h6, (I.bestUC7_le _ _ _ md hmd).1 h7⟩
    exact (I.bestUC7_le _ _ _ _ (by linarith)).1 (by linarith)
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    rw [I.util7_val l s r h1 h2]
    have hu := utilTriple_nonneg I.toVM h1 h2
    refine ⟨h1, h2, h3, ?_, h5, (I.bestUC7_le _ _ _ md hmd).2 h6, (I.bestUC7_le _ _ _ md hmd).2 h7⟩
    have := (I.bestUC7_le _ l r _ (by linarith)).2 h4
    linarith

lemma spec7_vals (M ε x : ℝ) :
    x ∈ (spec7 I.R M ε I.cdf).vals ↔ x ∈ Vset I.μ {y | y ∈ (gridC I.R M ε).val} := by
  simp only [spec7]
  rw [mem_valsC, Vset_iff]
  simp only [mem_leftDom, mem_rightDom, Set.mem_setOf_eq]
  constructor
  · rintro ⟨l, z, r, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨l, z, r, h1, h2, h3, h4, h5, I.util7_val l z r h4 h5⟩
  · rintro ⟨l, z, r, h1, h2, h3, h4, h5, rfl⟩
    exact ⟨l, z, r, h1, h2, h3, h4, h5, (I.util7_val l z r h4 h5).symm⟩

lemma spec7_vals_nonneg (M ε : ℝ) : ∀ x ∈ (spec7 I.R M ε I.cdf).vals, 0 ≤ x := by
  intro x hx
  rw [spec7_vals, Vset_iff] at hx
  obtain ⟨l, z, r, -, -, -, hlz, hzr, rfl⟩ := hx
  exact utilTriple_nonneg I.toVM hlz hzr

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma isEpsEq_mono {μ : Measure ℝ} {P : Set ℝ} {δ δ' ε ε' : ℝ} {S : Finset ℝ}
    (h : IsEpsEq μ P δ ε S) (hδ : δ ≤ δ') (hε : ε ≤ ε') : IsEpsEq μ P δ' ε' S := by
  intro s hs s' hs' hs'S hsep
  have := h s hs s' hs' hs'S (fun t ht hts => le_trans hδ (hsep t ht hts))
  linarith

namespace DensityInstance

variable (I : DensityInstance)

lemma mem_gridC (M ε x : ℝ) :
    x ∈ (gridC I.R M ε).val ↔ ∃ j : ℕ, j ≤ gridN I.R M ε ∧
      x = (j : ℝ) * (I.R / (gridN I.R M ε : ℝ)) := by
  rw [gridC_val, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, by rw [List.mem_range] at hj; omega, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.2 (by omega), rfl⟩

/-- **Correctness of the grid branch of Theorem 7.** -/
theorem grid_branch (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (hsmall : ε < 1 / (4 * (m : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδ0 : δ ≤ delta0 m I.M I.R ε)
    (hex : ∃ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S ∧ IsSeparated δ S ∧
      IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) :
    ∃ L, (solveDP (spec7 I.R I.M ε I.cdf) m).val = some L ∧
      IsProfile (Set.Icc 0 I.R) m L.toFinset ∧ IsSeparated δ L.toFinset ∧
      IsEpsEq I.μ (Set.Icc 0 I.R) δ (4 * ε) L.toFinset := by
  have hM := I.M_pos
  have hR := I.R_pos
  obtain ⟨S, ⟨hSP, hcard⟩, -, heq⟩ := hex
  -- the grid
  set N := gridN I.R I.M ε with hNdef
  obtain ⟨hN1, hNε, hNmin⟩ := gridN_spec I.R I.M ε hR hM hε
  rw [← hNdef] at hN1 hNε hNmin
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set α := I.R / (N : ℝ) with hαdef
  have hα : 0 < α := div_pos hR hNpos
  have hRN : I.R = (N : ℝ) * α := by rw [hαdef]; field_simp
  have hMα : I.M * α ≤ ε / 4 := by
    rw [hαdef, mul_div_assoc', div_le_div_iff₀ hNpos (by norm_num)]; linarith
  have hMδ0 := delta0_Meps m I.M I.R ε hM hR hε
  have hMδ : I.M * δ ≤ ε / 2000 := le_trans (mul_le_mul_of_nonneg_left hδ0 hM.le) hMδ0
  have hinv := delta0_inv m I.M I.R ε hM hR hε
  have hδα : δ ≤ α := by
    have hδinv : δ * (4 * I.M / ε + 1 / I.R) ≤ 1 / 100 :=
      le_trans (mul_le_mul_of_nonneg_right hδ0 (by positivity)) hinv
    rw [hαdef, le_div_iff₀ hNpos]
    have hNle : (N : ℝ) ≤ 4 * I.M * I.R / ε + 1 := by
      rcases hNmin with h | h
      · rw [h]; push_cast; have : 0 ≤ 4 * I.M * I.R / ε := by positivity
        linarith
      · have : (N : ℝ) - 1 < 4 * I.M * I.R / ε := by rw [lt_div_iff₀ hε]; linarith
        linarith
    have e : δ * (4 * I.M * I.R / ε + 1) = I.R * (δ * (4 * I.M / ε + 1 / I.R)) := by
      field_simp
    calc δ * N ≤ δ * (4 * I.M * I.R / ε + 1) := mul_le_mul_of_nonneg_left hNle hδ.le
      _ = I.R * (δ * (4 * I.M / ε + 1 / I.R)) := e
      _ ≤ I.R * (1 / 100) := mul_le_mul_of_nonneg_left hδinv hR.le
      _ ≤ I.R := by linarith
  have hεm : ε ≤ 1 / (4 * (m : ℝ)) := hsmall.le
  have hMδm : I.M * δ ≤ 1 / (8 * (m : ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left hδ0 hM.le) (delta0_M_m m I.M I.R ε hM hm)
  -- Claim 3
  obtain ⟨hS'grid, ⟨hS'P, hS'card⟩, hS'sep, hS'eq⟩ :=
    I.claim3_gen S hSP m hcard hm ε δ α hε hεm hδ hα hMα hδα (by linarith) hMδm N hRN heq
  set S' := roundSec4 α S
  set Pf := (gridC I.R I.M ε).val.toFinset with hPfdef
  have hmemPf : ∀ x, x ∈ Pf ↔ ∃ j : ℕ, j ≤ N ∧ x = (j : ℝ) * α := by
    intro x; rw [hPfdef, List.mem_toFinset, mem_gridC]
  have hS'Pf : (↑S' : Set ℝ) ⊆ ↑Pf := by
    intro x hx
    obtain ⟨j, rfl, hjR⟩ := hS'grid hx
    rw [Finset.mem_coe, hmemPf]
    refine ⟨j, ?_, rfl⟩
    rw [hRN] at hjR
    exact_mod_cast le_of_mul_le_mul_right hjR hα
  have hne : S'.Nonempty := by rw [← Finset.card_pos, hS'card]; omega
  -- `S'` is a grid `2ϵ`-equilibrium
  have hgridsep : ∀ x ∈ Pf, ∀ y ∈ Pf, x ≠ y → α ≤ |x - y| := by
    intro x hx y hy hxy
    obtain ⟨j, -, rfl⟩ := (hmemPf x).1 hx
    obtain ⟨k, -, rfl⟩ := (hmemPf y).1 hy
    exact grid_sep hα hxy
  have hPfR : ∀ x ∈ Pf, 0 ≤ x ∧ x ≤ I.R := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (hmemPf x).1 hx
    refine ⟨by positivity, ?_⟩
    rw [hRN]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hα.le
  have heq0 : IsEpsEq I.toVM.μ ↑Pf 0 (2 * ε) S' := by
    intro s hs g hg hgS _
    apply hS'eq s hs g (hPfR g hg) hgS
    intro t ht _
    have hne' : g ≠ t := fun e => hgS (e ▸ ht)
    exact le_trans hδα (hgridsep g hg t (hS'Pf ht) hne')
  obtain ⟨mu, md, hmuV, hmdV, hRHS⟩ := RHS_of_eps I.toVM Pf (2 * ε) (by linarith) S' hS'Pf hne heq0
  rw [hS'card] at hRHS
  -- the DP
  set D := spec7 I.R I.M ε I.cdf with hDdef
  have hcoe : (↑Pf : Set ℝ) = {x | x ∈ (gridC I.R I.M ε).val} := by
    rw [hPfdef, List.coe_toFinset]
  have hpos : ∀ x, x ∈ D.pos ↔ x ∈ (↑Pf : Set ℝ) := by
    intro x; rw [hcoe]; rfl
  have hcell : ∀ l s r mu md, (∀ a : ℝ, l = (a : WithBot ℝ) → a ∈ (↑Pf : Set ℝ)) →
      s ∈ (↑Pf : Set ℝ) → (∀ a : ℝ, r = (a : WithTop ℝ) → a ∈ (↑Pf : Set ℝ)) → 0 ≤ md →
      ((D.cell l s r mu md).val = true ↔ CellSem I.toVM.μ ↑Pf (2 * ε) l s r mu md) := by
    intro l s r mu md _ _ _ hmd
    rw [hcoe]; exact I.spec7_cell I.M ε l s r mu md hmd
  have hlink : ∀ mu md mu' md', D.link mu md mu' md' = true ↔
      (mu ≤ mu' ∧ md - 2 * ε ≤ mu ∧ md' ≤ md) := fun mu md mu' md' => linkC2'_iff _ mu md mu' md'
  have hvals : ∀ x ∈ D.vals, 0 ≤ x := I.spec7_vals_nonneg I.M ε
  have hcore := core_LsemP I.toVM D ↑Pf ↑Pf (2 * ε) hpos hvals hcell hlink
  have hmuD : mu ∈ D.vals := by rw [hDdef, spec7_vals, ← hcoe]; exact hmuV
  have hmdD : md ∈ D.vals := by rw [hDdef, spec7_vals, ← hcoe]; exact hmdV
  have hmin : S'.min' hne ∈ (↑Pf : Set ℝ) := hS'Pf (S'.min'_mem hne)
  have hr : ∀ a : ℝ, rightNbr S' (S'.min' hne) = (a : WithTop ℝ) → a ∈ (↑Pf : Set ℝ) :=
    fun a ha => hS'Pf (rightNbr_mem ha).1
  have hL := (hcore (m - 1) ⊥ _ _ mu md (fun a ha => absurd ha WithBot.bot_ne_coe) hmin hr
    (WithBot.bot_lt_coe _) hmuD hmdD).2 hRHS
  obtain ⟨L, hsol, hLP, hLeq⟩ := solveDP_spec I.toVM D ↑Pf ↑Pf (2 * ε) hpos hvals hcell hlink m hm
    ⟨_, (hpos _).2 hmin, _, (mem_rightDom _ _).2 (fun a ha => (hpos a).2 (hr a ha)), mu, hmuD, md,
      hmdD, hL⟩
  refine ⟨L, hsol, ⟨fun x hx => hPfR x (hLP.1 hx), hLP.2⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact le_trans hδα (hgridsep x (hLP.1 hx) y (hLP.1 hy) hxy)
  · have hT : ∀ t ∈ L.toFinset, ∃ j : ℕ, j ≤ N ∧ t = (j : ℝ) * α :=
      fun t ht => (hmemPf t).1 (hLP.1 ht)
    have hset : (↑Pf : Set ℝ) = {y | ∃ j : ℕ, j ≤ N ∧ y = (j : ℝ) * α} := by
      ext y; rw [Finset.mem_coe, hmemPf]; rfl
    rw [hset] at hLeq
    have := I.grid_to_cont L.toFinset α hα N hRN hT (2 * ε) (by linarith) hLeq δ
    exact isEpsEq_mono this le_rfl (by linarith)

end DensityInstance

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma countUp_cost (test : ℕ → Counted Bool) (B : ℕ) (h : ∀ n, (test n).cost ≤ B) :
    ∀ fuel n, (countUp test fuel n).cost ≤ fuel * B := by
  intro fuel
  induction fuel with
  | zero => intro n; simp [countUp, pure_cost']
  | succ f ih =>
    intro n
    have h1 := h n
    have h2 := ih (n + 1)
    by_cases hb : (test n).val = true
    · simp [countUp, bind_cost', hb, pure_cost']; nlinarith
    · simp [countUp, bind_cost', hb]; nlinarith

lemma mapL_cost_one {α β : Type} (l : List α) (g : α → β) :
    (mapL l (fun a => (⟨g a, 1⟩ : Counted β))).cost = l.length := by
  induction l with
  | nil => simp [mapL]
  | cons a l ih => simp [mapL, bind_cost', pure_cost', ih]; omega

lemma gridC_cost (R M ε : ℝ) :
    (gridC R M ε).cost ≤ 3 + 2 * (⌈4 * M * R / ε⌉₊ + 1) + (gridN R M ε + 1) := by
  simp only [gridC, bind_cost', bind_val', mul, div]
  have h1 := countUp_cost (fun n : ℕ => (do
      let a ← mul (n : ℝ) ε
      le (4 * M * R) a : Counted Bool)) 2 (by intro n; simp [bind_cost', mul, le])
    (⌈4 * M * R / ε⌉₊ + 1) 1
  simp only [mul] at h1 ⊢
  rw [mapL_cost_one, List.length_range]
  unfold gridN
  simp only [mul]
  omega

lemma gridC_length (R M ε : ℝ) : (gridC R M ε).val.length = gridN R M ε + 1 := by
  rw [gridC_val]; simp

lemma ceil_le_gridN (R M ε : ℝ) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε) :
    ⌈4 * M * R / ε⌉₊ ≤ gridN R M ε := by
  obtain ⟨-, h, -⟩ := gridN_spec R M ε hR hM hε
  apply Nat.ceil_le.2
  rw [div_le_iff₀ hε]; exact h

lemma quantilesC_cost (m : ℕ) (Cut : ℝ → ℝ → ℝ) : (quantilesC m Cut).cost ≤ 1 + 2 * m := by
  simp only [quantilesC, bind_cost', add]
  have := mapL_cost (List.range' 1 m) (fun i : ℕ => (do
    let v ← div (i : ℝ) ((m : ℝ) + 1)
    query (fun p : ℝ × ℝ => Cut p.1 p.2) (0, v) : Counted ℝ)) 2 (by intro i _; simp [bind_cost', div, query])
  simp only [List.length_range'] at this
  omega

lemma tbCands_length (D : DPSpec) (m i : ℕ) :
    (tbCands D m i).length ≤ (D.pos.length + 1) * (D.vals.length * D.vals.length) := by
  unfold tbCands
  refine le_trans (length_flatMap_le _ _ (D.vals.length * D.vals.length) ?_)
    (Nat.mul_le_mul_right _ (nextDom_length D _))
  intro t _
  refine length_flatMap_le _ _ _ ?_
  intro mu _
  simp

lemma traceback_cost (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) : ∀ fuel i s r mu md,
    (traceback D m tb fuel i s r mu md).cost ≤
      fuel * ((D.pos.length + 1) * (D.vals.length * D.vals.length) * 5) := by
  intro fuel
  induction fuel with
  | zero => intro i s r mu md; simp [traceback, pure_cost']
  | succ f ih =>
    intro i s r mu md
    by_cases h : m ≤ i
    · simp [traceback, h, pure_cost']
    · cases r using WithTop.recTopCoe with
      | top => simp [traceback, h, pure_cost']
      | coe r' =>
        have hf := findL_cost (tbCands D m i) (tbPred D m tb i s r' mu md) 5
          (by intro c _; simp [tbPred, bind_cost', ltTop, charge, lookupLayer, pure_cost'])
        have hl := tbCands_length D m i
        simp only [traceback, if_neg h, topElim_coe', bind_cost']
        unfold tbCands tbPred at hf
        unfold tbCands at hl
        cases ho : (findL _ _).val with
        | none =>
          simp only [pure_cost']
          have : (D.pos.length + 1) * (D.vals.length * D.vals.length) * 5 ≤
              (f + 1) * ((D.pos.length + 1) * (D.vals.length * D.vals.length) * 5) := by nlinarith
          nlinarith
        | some c =>
          simp only [bind_cost', pure_cost']
          have := ih (i + 1) r' c.1 c.2.1 c.2.2
          nlinarith

lemma solveDP_cost (D : DPSpec) (m : ℕ) (hm : 1 ≤ m) (B : ℕ)
    (hcell : ∀ l s r mu md, (D.cell l s r mu md).cost ≤ B) :
    (solveDP D m).cost ≤ m * ((cellDom D.pos D.vals).length *
      (B + 1 + (D.pos.length + 1) * (D.vals.length * (D.vals.length * 5)))) +
      (startDom D).length + m * ((D.pos.length + 1) * (D.vals.length * D.vals.length) * 5) := by
  simp only [solveDP, bind_cost']
  have h1 := tables_cost D m B hcell (m - 1)
  have h2 := findL_cost (startDom D) (fun c => lookupLayer ((tables D m (m - 1)).val (m - 1)) ⊥ c.1
    c.2.1 c.2.2.1 c.2.2.2) 1 (by intro c _; simp [lookupLayer])
  have : m - 1 + 1 = m := by omega
  rw [this] at h1
  simp only [mul_one] at h2
  cases ho : (findL (startDom D) fun c => lookupLayer ((tables D m (m - 1)).val (m - 1)) ⊥ c.1
    c.2.1 c.2.2.1 c.2.2.2).val with
  | none => simp only [pure_cost']; omega
  | some c =>
    simp only [bind_cost', pure_cost']
    have := traceback_cost D m ((tables D m (m - 1)).val) m 1 c.1 c.2.1 c.2.2.1 c.2.2.2
    omega

lemma utilC7_cost (cdf : ℝ → ℝ) (R : ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    (utilC (queryCdf cdf) R l z r).cost ≤ 20 := by
  rcases l with _ | a <;> rcases r with _ | b <;>
    simp [utilC, botElim, topElim, Option.elim, queryCdf, query, add, div, sub, bind_cost', pure_cost']

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma approxSec4_cost_split (R M ε : ℝ) (m : ℕ) (cdf : ℝ → ℝ) (Cut : ℝ → ℝ → ℝ) :
    (approxSec4 R M ε m cdf Cut).cost ≤ 3 + ((quantilesC m Cut).cost +
      ((gridC R M ε).cost + 1 + (valsC (gridC R M ε).val (utilC (queryCdf cdf) R)).cost +
        (solveDP (spec7 R M ε cdf) m).cost)) := by
  simp only [approxSec4, bind_cost', bind_val', mul, div, le, decide_eq_true_eq]
  split_ifs with h
  · omega
  · simp only [bind_cost', bind_val']
    have e : (solveDP { pos := (gridC R M ε).val, vals := (valsC (gridC R M ε).val (utilC (queryCdf cdf) R)).val, cell := cellC1' (2 * ε) (utilC (queryCdf cdf) R) (bestUC (gridC R M ε).val (utilC (queryCdf cdf) R)), link := linkC2' (2 * ε) } m) = solveDP (spec7 R M ε cdf) m := rfl
    rw [e]
    cases ho : (solveDP (spec7 R M ε cdf) m).val with
    | none => simp only; omega
    | some L => simp only [pure_cost']; omega

lemma alg7_cost_bound (n m W B Tc S0 c0 g q T : ℕ) (hT : T = m + n + 1) (hm : 1 ≤ m)
    (hW : W ≤ (n + 1) * (n * (n + 1))) (hB : B ≤ 29 + 69 * n)
    (hTc : Tc ≤ (n + 1) * (n * ((n + 1) * (W * W))))
    (hS0 : S0 ≤ n * ((n + 1) * (W * W))) (hc0 : c0 ≤ (n + 1) * (n * (n + 1)) * 22)
    (hg : g ≤ 3 + 3 * n) (hq : q ≤ 1 + 2 * m) :
    3 + (q + (g + 1 + c0 + (m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) + S0 +
      m * ((n + 1) * (W * W) * 5)))) ≤ 1000 * T ^ 17 := by
  have h1 : 1 ≤ T := by omega
  have hn : n + 1 ≤ T := by omega
  have hn' : n ≤ T := by omega
  have hmN : m ≤ T := by omega
  have hpow : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j hij => Nat.pow_le_pow_right h1 hij
  have hW' : W ≤ T ^ 3 := by
    calc W ≤ (n + 1) * (n * (n + 1)) := hW
      _ ≤ T * (T * T) := by gcongr
      _ = T ^ 3 := by ring
  have hWW : W * W ≤ T ^ 6 := by
    calc W * W ≤ T ^ 3 * T ^ 3 := Nat.mul_le_mul hW' hW'
      _ = T ^ 6 := by ring
  have hTc' : Tc ≤ T ^ 9 := by
    calc Tc ≤ (n + 1) * (n * ((n + 1) * (W * W))) := hTc
      _ ≤ T * (T * (T * T ^ 6)) := by gcongr
      _ = T ^ 9 := by ring
  have hT7 : T ≤ T ^ 7 := by simpa using hpow 1 7 (by norm_num)
  have h17 : 1 ≤ T ^ 7 := Nat.one_le_pow _ _ h1
  have hinner : B + 1 + (n + 1) * (W * (W * 5)) ≤ 105 * T ^ 7 := by
    have e1 : (n + 1) * (W * (W * 5)) ≤ 5 * T ^ 7 := by
      calc (n + 1) * (W * (W * 5)) = 5 * ((n + 1) * (W * W)) := by ring
        _ ≤ 5 * (T * T ^ 6) := by gcongr
        _ = 5 * T ^ 7 := by ring
    omega
  have hmain : m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) ≤ 105 * T ^ 17 := by
    calc m * (Tc * (B + 1 + (n + 1) * (W * (W * 5)))) ≤ T * (T ^ 9 * (105 * T ^ 7)) := by gcongr
      _ = 105 * T ^ 17 := by ring
  have hS0' : S0 ≤ T ^ 17 := by
    calc S0 ≤ n * ((n + 1) * (W * W)) := hS0
      _ ≤ T * (T * T ^ 6) := by gcongr
      _ = T ^ 8 := by ring
      _ ≤ T ^ 17 := hpow 8 17 (by norm_num)
  have htb : m * ((n + 1) * (W * W) * 5) ≤ 5 * T ^ 17 := by
    calc m * ((n + 1) * (W * W) * 5) ≤ T * (T * T ^ 6 * 5) := by gcongr
      _ = 5 * T ^ 8 := by ring
      _ ≤ 5 * T ^ 17 := Nat.mul_le_mul_left 5 (hpow 8 17 (by norm_num))
  have hc0' : c0 ≤ 22 * T ^ 17 := by
    calc c0 ≤ (n + 1) * (n * (n + 1)) * 22 := hc0
      _ ≤ T * (T * T) * 22 := by gcongr
      _ = 22 * T ^ 3 := by ring
      _ ≤ 22 * T ^ 17 := Nat.mul_le_mul_left 22 (hpow 3 17 (by norm_num))
  have hT17 : T ≤ T ^ 17 := by simpa using hpow 1 17 (by norm_num)
  have h117 : 1 ≤ T ^ 17 := Nat.one_le_pow _ _ h1
  omega

theorem approxSec4_cost (I : DensityInstance) (ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m)
    (Cut : ℝ → ℝ → ℝ) :
    (approxSec4 I.R I.M ε m I.cdf Cut).cost ≤ 1000 * (m + (gridN I.R I.M ε + 1) + 1) ^ 17 := by
  have hR := I.R_pos
  have hM := I.M_pos
  have hn : (gridC I.R I.M ε).val.length = gridN I.R I.M ε + 1 := gridC_length I.R I.M ε
  have hu : ∀ l z r, (utilC (queryCdf I.cdf) I.R l z r).cost ≤ 20 :=
    fun l z r => utilC7_cost I.cdf I.R l z r
  have hcell : ∀ l s r mu md, ((spec7 I.R I.M ε I.cdf).cell l s r mu md).cost ≤
      29 + 69 * (gridC I.R I.M ε).val.length := by
    intro l s r mu md
    have := cellC1'_cost (2 * ε) (utilC (queryCdf I.cdf) I.R)
      (bestUC (gridC I.R I.M ε).val (utilC (queryCdf I.cdf) I.R)) 20
      ((gridC I.R I.M ε).val.length * 23) hu
      (fun p q => bestUC_cost _ _ 20 hu p q) l s r mu md
    show (cellC1' _ _ _ l s r mu md).cost ≤ _
    omega
  have hsol := solveDP_cost (spec7 I.R I.M ε I.cdf) m hm _ hcell
  have hDpos : (spec7 I.R I.M ε I.cdf).pos.length = (gridC I.R I.M ε).val.length := rfl
  have hW : (spec7 I.R I.M ε I.cdf).vals.length ≤ ((gridC I.R I.M ε).val.length + 1) *
      ((gridC I.R I.M ε).val.length * ((gridC I.R I.M ε).val.length + 1)) :=
    le_trans (valsC_length _ _) (tripleDom_length _)
  have hTc := cellDom_length (spec7 I.R I.M ε I.cdf).pos (spec7 I.R I.M ε I.cdf).vals
  have hS0 := startDom_length (spec7 I.R I.M ε I.cdf)
  rw [hDpos] at hTc hS0 hsol
  have hc0 : (valsC (gridC I.R I.M ε).val (utilC (queryCdf I.cdf) I.R)).cost ≤
      ((gridC I.R I.M ε).val.length + 1) * ((gridC I.R I.M ε).val.length *
        ((gridC I.R I.M ε).val.length + 1)) * 22 :=
    le_trans (valsC_cost _ _ 20 hu) (Nat.mul_le_mul_right _ (tripleDom_length _))
  have hg : (gridC I.R I.M ε).cost ≤ 3 + 3 * (gridC I.R I.M ε).val.length := by
    have := gridC_cost I.R I.M ε
    have := ceil_le_gridN I.R I.M ε hR hM hε
    omega
  have hq := quantilesC_cost m Cut
  have hsplit := approxSec4_cost_split I.R I.M ε m I.cdf Cut
  have := alg7_cost_bound (gridC I.R I.M ε).val.length m (spec7 I.R I.M ε I.cdf).vals.length _ _ _ _ _ _
    (m + (gridC I.R I.M ε).val.length + 1) rfl hm hW le_rfl hTc hS0 hc0 hg hq
  rw [← hn]
  omega

end HotellingEq


set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted

lemma bound8 (m N R M ε : ℝ) (hm0 : 0 ≤ m) (hR : 0 < R) (hM : 0 < M) (hε : 0 < ε)
    (hN : N ≤ 4 * M * R / ε + 1) : m + (N + 1) + 1 ≤ 8 * ((m + 1) * (R + 1) * (M / ε + 1)) := by
  have hMe : 0 ≤ M / ε := by positivity
  have hA : 1 ≤ (R + 1) * (M / ε + 1) := by nlinarith
  have hX1 : m + 1 ≤ (m + 1) * (R + 1) * (M / ε + 1) := by
    have : (m + 1) * 1 ≤ (m + 1) * ((R + 1) * (M / ε + 1)) :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    linarith [mul_assoc (m + 1) (R + 1) (M / ε + 1)]
  have hX2 : R * (M / ε) ≤ (m + 1) * (R + 1) * (M / ε + 1) := by
    have h1 : R * (M / ε) ≤ (R + 1) * (M / ε + 1) := by nlinarith
    have h2 : (R + 1) * (M / ε + 1) ≤ (m + 1) * ((R + 1) * (M / ε + 1)) := by
      have : 0 ≤ (R + 1) * (M / ε + 1) := by positivity
      nlinarith
    linarith [mul_assoc (m + 1) (R + 1) (M / ε + 1)]
  have e : 4 * M * R / ε = 4 * (R * (M / ε)) := by ring
  rw [e] at hN
  have h1 : (1 : ℝ) ≤ (m + 1) * (R + 1) * (M / ε + 1) := by linarith
  linarith

lemma cost7_real (I : DensityInstance) (ε : ℝ) (hε : 0 < ε) (m : ℕ) (hm : 1 ≤ m)
    (Cut : ℝ → ℝ → ℝ) :
    ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
      1000 * 8 ^ 17 * (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) ^ 17 := by
  have hR := I.R_pos
  have hM := I.M_pos
  obtain ⟨-, -, hmin⟩ := gridN_spec I.R I.M ε hR hM hε
  have hN : (gridN I.R I.M ε : ℝ) ≤ 4 * I.M * I.R / ε + 1 := by
    rcases hmin with h | h
    · rw [h]; push_cast; have : 0 ≤ 4 * I.M * I.R / ε := by positivity
      linarith
    · have : (gridN I.R I.M ε : ℝ) - 1 < 4 * I.M * I.R / ε := by rw [lt_div_iff₀ hε]; linarith
      linarith
  have hT := bound8 (m : ℝ) (gridN I.R I.M ε : ℝ) I.R I.M ε (Nat.cast_nonneg m) hR hM hε hN
  have h := approxSec4_cost I ε hε m hm Cut
  have h' : ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
      1000 * ((m : ℝ) + ((gridN I.R I.M ε : ℝ) + 1) + 1) ^ 17 := by exact_mod_cast h
  have hT0 : 0 ≤ (m : ℝ) + ((gridN I.R I.M ε : ℝ) + 1) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) (gridN I.R I.M ε)
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  generalize ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) = c at h' ⊢
  generalize ((m : ℝ) + ((gridN I.R I.M ε : ℝ) + 1) + 1) = T at h' hT hT0
  generalize (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) = X at hT ⊢
  have hpow : T ^ 17 ≤ (8 * X) ^ 17 := pow_le_pow_left₀ hT0 hT 17
  rw [mul_pow] at hpow
  calc c ≤ 1000 * T ^ 17 := h'
    _ ≤ 1000 * (8 ^ 17 * X ^ 17) := by gcongr
    _ = 1000 * 8 ^ 17 * X ^ 17 := by ring

theorem theorem_7' : ∃ C : ℝ, ∃ k : ℕ, ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ,
    (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ Cut : ℝ → ℝ → ℝ, I.CutSpec Cut → ∀ ε : ℝ, 0 < ε →
      ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
          C * (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) ^ k ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
        (∃ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S ∧ IsSeparated δ S ∧
          IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) →
        IsProfile (Set.Icc 0 I.R) m (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsSeparated δ (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsEpsEq I.μ (Set.Icc 0 I.R) δ (4 * ε) (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset := by
  refine ⟨1000 * 8 ^ 17, 17, delta0, fun m M R ε => ⟨delta0_pos m M R ε, delta0_M m M R ε⟩, ?_⟩
  intro I m hm Cut hCut ε hε
  refine ⟨cost7_real I ε hε m hm Cut, ?_⟩
  intro δ hδ hδ0 hex
  have hM := I.M_pos
  have hR := I.R_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hbig : 1 / (4 * (m : ℝ)) ≤ ε
  · rw [approxSec4_big I.R I.M ε m I.cdf Cut hbig]
    obtain ⟨hP, hsep, heq⟩ := I.quantile_eq m hm Cut hCut
    refine ⟨hP, ?_, ?_⟩
    · intro x hx y hy hxy
      refine le_trans ?_ (hsep x hx y hy hxy)
      have hq := delta0_qsep m I.M I.R ε hM hR hε
      have : δ * (((m : ℝ) + 1) * I.M) ≤ 1 / 2000 :=
        le_trans (mul_le_mul_of_nonneg_right hδ0 (by positivity)) hq
      rw [le_div_iff₀ (by positivity)]; linarith
    · apply isEpsEq_mono heq hδ.le
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / (m : ℝ) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have h2 : 1 / (m : ℝ) ≤ 4 * ε := by
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ (by positivity)] at hbig
        linarith
      linarith
  · obtain ⟨L, hsol, hP, hsep, heq⟩ :=
      I.grid_branch m hm ε hε (lt_of_not_ge hbig) δ hδ hδ0 hex
    rw [approxSec4_grid I.R I.M ε m I.cdf Cut hbig L hsol]
    exact ⟨hP, hsep, heq⟩

end HotellingEq

open HotellingEq in
theorem solution : ∃ C : ℝ, ∃ k : ℕ, ∃ δ₀ : ℕ → ℝ → ℝ → ℝ → ℝ,
    (∀ m M R ε, 0 < δ₀ m M R ε ∧ M * δ₀ m M R ε < 1 / 1000) ∧
    ∀ (I : DensityInstance) (m : ℕ), 1 ≤ m → ∀ Cut : ℝ → ℝ → ℝ, I.CutSpec Cut → ∀ ε : ℝ, 0 < ε →
      ((approxSec4 I.R I.M ε m I.cdf Cut).cost : ℝ) ≤
          C * (((m : ℝ) + 1) * (I.R + 1) * (I.M / ε + 1)) ^ k ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ m I.M I.R ε →
        (∃ S : Finset ℝ, IsProfile (Set.Icc 0 I.R) m S ∧ IsSeparated δ S ∧
          IsEpsEq I.μ (Set.Icc 0 I.R) δ ε S) →
        IsProfile (Set.Icc 0 I.R) m (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsSeparated δ (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset ∧
        IsEpsEq I.μ (Set.Icc 0 I.R) δ (4 * ε) (approxSec4 I.R I.M ε m I.cdf Cut).val.toFinset :=
  HotellingEq.theorem_7'
