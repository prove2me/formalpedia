-- Prove2me | solution 1 for InflMaxAdapt.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:12:46.099867+00:00
-- url     : https://prove2.me/submissions/9275b697-fd58-440e-8c08-cbd419b4cc78

import Mathlib
import Theorems.hex_59.hex_bf.Thm_InflMaxAdapt_sum_activProb_eq
import Theorems.hex_e0.hex_32.Thm_InflMaxAdapt_eq_3
import Theorems.hex_76.hex_8d.Thm_InflMaxAdapt_eq_5

open MeasureTheory

namespace IMAL4

open InflMaxAdapt

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Fintype V] [DecidableEq V]

theorem edgeWeight_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) (E : Finset (Sym2 V)) :
    0 ≤ edgeWeight q E := by
  unfold edgeWeight
  exact mul_nonneg (Finset.prod_nonneg fun e _ => (hq e).1)
    (Finset.prod_nonneg fun e _ => by linarith [(hq e).2])

theorem sum_edgeWeight (q : Sym2 V → ℝ) : ∑ E : Finset (Sym2 V), edgeWeight q E = 1 := by
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset (Sym2 V))
  simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at h
  unfold edgeWeight
  exact h.symm

theorem edgeProb_eq_sum (q : Sym2 V → ℝ) (ev : Finset (Sym2 V) → Prop) [DecidablePred ev] :
    edgeProb q ev = ∑ E, if ev E then edgeWeight q E else 0 := by
  unfold edgeProb
  congr
  funext E
  congr

theorem edgeProb_nonneg (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : 0 ≤ edgeProb q ev := by
  unfold edgeProb
  exact Finset.sum_nonneg fun E _ => by split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_le_one (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (ev : Finset (Sym2 V) → Prop) : edgeProb q ev ≤ 1 := by
  classical
  unfold edgeProb
  calc (∑ E : Finset (Sym2 V), if ev E then edgeWeight q E else 0)
      ≤ ∑ E : Finset (Sym2 V), edgeWeight q E := by
        refine Finset.sum_le_sum fun E _ => ?_
        split_ifs <;> simp [edgeWeight_nonneg q hq]
    _ = 1 := sum_edgeWeight q

theorem edgeProb_mono (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E → Q E) : edgeProb q P ≤ edgeProb q Q := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum]
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hP : P E
  · simp [hP, h E hP]
  · simp only [hP, if_false]; split_ifs <;> simp [edgeWeight_nonneg q hq]

theorem edgeProb_congr (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) (h : ∀ E, P E ↔ Q E) :
    edgeProb q P = edgeProb q Q := by
  have : P = Q := funext fun E => propext (h E)
  rw [this]

theorem edgeProb_split (q : Sym2 V → ℝ) (P Q : Finset (Sym2 V) → Prop) :
    edgeProb q P = edgeProb q (fun E => P E ∧ Q E) + edgeProb q (fun E => P E ∧ ¬ Q E) := by
  classical
  rw [edgeProb_eq_sum, edgeProb_eq_sum, edgeProb_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases hP : P E <;> by_cases hQ : Q E <;> simp [hP, hQ]

/-- The merging step of the proof of Lemma 4, as a statement about real numbers. -/
theorem merge (e x κ : V → ℝ) (K : ℝ) (he : ∀ v, 0 ≤ e v) (hx : ∀ v, 0 ≤ x v)
    (hκ : ∀ v, 0 ≤ κ v) (hκ1 : ∀ v, κ v ≤ 1) (hK : 0 ≤ K)
    (h3 : ∀ v, e v ≤ 8 * x v * κ v * K)
    (h5 : ∀ β : ℝ, 0 < β → β ≤ 1 → ∑ v ∈ Finset.univ.filter (fun v => β ≤ κ v), e v ≤ K / β) :
    ∑ v, e v ≤ 4 * Real.sqrt (∑ v, x v) * K := by
  classical
  -- per-seed bound
  have hper : ∀ v, e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t ≤ 8 * x v * K ^ 2 := by
    intro v
    have hS : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t :=
      Finset.sum_nonneg fun t _ => he t
    rcases (hκ v).eq_or_lt with h0 | hpos
    · have : e v ≤ 0 := by have := h3 v; rw [← h0] at this; simpa using this
      have hev : e v = 0 := le_antisymm this (he v)
      rw [hev, zero_mul]; have := hx v; positivity
    · have hb := h5 (κ v) hpos (hκ1 v)
      calc e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t ≤ e v * (K / κ v) :=
            mul_le_mul_of_nonneg_left hb (he v)
        _ ≤ (8 * x v * κ v * K) * (K / κ v) :=
            mul_le_mul_of_nonneg_right (h3 v) (div_nonneg hK hpos.le)
        _ = 8 * x v * K ^ 2 := by field_simp
  have hsq : (∑ v, e v) ^ 2 ≤ 16 * K ^ 2 * ∑ v, x v := by
    have h1 : (∑ v, e v) ^ 2 = ∑ v, ∑ t, e v * e t := by
      rw [sq, Finset.sum_mul_sum]
    have h2 : ∑ v, ∑ t, e v * e t ≤
        ∑ v, ∑ t, (e v * e t * (if κ v ≤ κ t then 1 else 0) +
          e v * e t * (if κ t ≤ κ v then 1 else 0)) := by
      refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun t _ => ?_
      have hvt := mul_nonneg (he v) (he t)
      by_cases h : κ v ≤ κ t
      · simp only [h, if_true, mul_one]
        split_ifs <;> linarith
      · have h' : κ t ≤ κ v := le_of_lt (not_le.mp h)
        simp [h, h']
    have h3' : ∑ v, ∑ t, (e v * e t * (if κ v ≤ κ t then 1 else 0) +
          e v * e t * (if κ t ≤ κ v then 1 else 0)) =
        2 * ∑ v, e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun v t => e v * e t * (if κ t ≤ κ v then (1:ℝ) else 0))]
      have : ∀ v, ∑ t, e v * e t * (if κ v ≤ κ t then (1:ℝ) else 0) =
          e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t := by
        intro v
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp
      have h'' : ∀ v, ∑ t, e t * e v * (if κ v ≤ κ t then (1:ℝ) else 0) =
          e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t := by
        intro v; rw [← this v]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp only [this, h'']
      ring
    have h4 : 2 * ∑ v, e v * ∑ t ∈ Finset.univ.filter (fun t => κ v ≤ κ t), e t ≤
        2 * ∑ v, 8 * x v * K ^ 2 := by
      have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hper v
      linarith
    have h5' : 2 * ∑ v, 8 * x v * K ^ 2 = 16 * K ^ 2 * ∑ v, x v := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [h1]; linarith
  have hX : 0 ≤ ∑ v, x v := Finset.sum_nonneg fun v _ => hx v
  have hs0 : 0 ≤ ∑ v, e v := Finset.sum_nonneg fun v _ => he v
  have hr : 0 ≤ 4 * Real.sqrt (∑ v, x v) * K := by positivity
  have hsqrt := Real.sq_sqrt hX
  by_contra hne
  push Not at hne
  nlinarith [mul_self_lt_mul_self hr hne]

end IMAL4

open IMAL4 InflMaxAdapt in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (π : Policy V k Ω) (hπ : π.IsMeasurable) (u : V) (S : Finset V) :
    hitProb q μ π u ≤
      2 * ∑ v, seedProb q μ π v * edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) +
        4 * Real.sqrt (∑ v, seedProb q μ π v) * kappa q S u := by
  rw [← sum_activProb_eq q hq μ π hπ u]
  have hmerge := merge (fun v => excess q μ π u S v) (fun v => seedProb q μ π v)
    (fun v => kappa q S v) (kappa q S u) (fun v => le_max_right _ _)
    (fun v => integral_nonneg fun ω => edgeProb_nonneg q hq _)
    (fun v => edgeProb_nonneg q hq _) (fun v => edgeProb_le_one q hq _)
    (edgeProb_nonneg q hq _) (fun v => eq_3 q hq μ π hπ u S v)
    (fun β h0 h1 => eq_5 q hq μ π hπ u S β h0 h1)
  have hpt : ∀ v, activProb q μ π v u ≤
      2 * (seedProb q μ π v * edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) +
        excess q μ π u S v := by
    intro v
    have := le_max_left (activProb q μ π v u - 2 * seedProb q μ π v *
      edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) 0
    unfold excess
    linarith
  calc ∑ v, activProb q μ π v u
      ≤ ∑ v, (2 * (seedProb q μ π v * edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S)) +
          excess q μ π u S v) := Finset.sum_le_sum fun v _ => hpt v
    _ = 2 * ∑ v, seedProb q μ π v * edgeProb q (fun E => Conn E u v ∧ ¬ ConnSet E u S) +
          ∑ v, excess q μ π u S v := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith [hmerge]
