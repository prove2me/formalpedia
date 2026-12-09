-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4MeasurableBellmanEpsilonAction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:34:44.356426+00:00
-- url     : https://prove2.me/submissions/3fa1d4e7-2b23-4170-89fa-df6b77544b31

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.ENNReal.Operations
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

/-- Countable feasible actions with a finite pointwise Bellman bound have
a measurable ε-maximiser. No continuity of the action or state space is
needed. -/
theorem solution {E : Type*} [MeasurableSpace E]
    (F : ℕ → E → ℝ≥0∞) (K : ℕ → E → Prop)
    (hF : ∀ i, Measurable (F i)) (hK : ∀ i, MeasurableSet {z | K i z})
    (h0 : ∀ z, ∃ i, K i z) (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (hV : ∀ z, (⨆ i : ℕ, if K i z then F i z else 0) ≠ ⊤) :
    ∃ a : E → ℕ, Measurable a ∧ ∀ z, K (a z) z ∧
      (⨆ i : ℕ, if K i z then F i z else 0) ≤ F (a z) z + ε := by
  classical
  let V (z : E) := ⨆ i : ℕ, if K i z then F i z else 0
  have hm : Measurable V := Measurable.iSup fun i =>
    Measurable.ite (hK i) (hF i) measurable_const
  have hex (z : E) : ∃ i, K i z ∧ V z ≤ F i z + ε := by
    by_cases hz : V z ≤ ε
    · obtain ⟨i,hi⟩ := h0 z
      exact ⟨i,hi,hz.trans (le_add_self)⟩
    · have hlt : V z - ε < V z :=
        ENNReal.sub_lt_self (hV z) (ne_of_gt (hε.trans (lt_of_not_ge hz))) hε.ne'
      obtain ⟨i,hi⟩ := lt_iSup_iff.mp hlt
      by_cases hh : K i z
      swap
      · simp [hh] at hi
      have hI : V z - ε < F i z := by simpa [hh] using hi
      refine ⟨i,hh,?_⟩
      have hEq : V z - ε + ε = V z := tsub_add_cancel_of_le (le_of_lt (lt_of_not_ge hz))
      rw [←hEq]
      exact add_le_add_left hI.le _
  let a (z : E) := Nat.find (hex z)
  refine ⟨a,?_,fun z => Nat.find_spec (hex z)⟩
  apply measurable_find
  intro i
  exact (hK i).inter (measurableSet_le hm ((hF i).add measurable_const))
