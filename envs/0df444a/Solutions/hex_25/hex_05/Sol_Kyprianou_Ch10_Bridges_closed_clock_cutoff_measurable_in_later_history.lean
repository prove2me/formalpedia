-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.closed_clock_cutoff_measurable_in_later_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T21:17:44.953103+00:00
-- url     : https://prove2.me/submissions/a27132ee-3151-4b28-b4fa-707fbb7d5123

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (a r : ℝ≥0) (har : a < r) :
    MeasurableSet[F r] {w | σ w ≤ (a : ℝ≥0∞)} := by
  let J := {q : ℚ // a < (Real.toNNReal (q : ℝ)) ∧ Real.toNNReal (q : ℝ) < r}
  let E := fun q : J => {w | σ w < (Real.toNNReal (q.1 : ℝ) : ℝ≥0∞)}
  have he : {w | σ w ≤ (a : ℝ≥0∞)} = ⋂ q : J, E q := by
    ext w
    simp only [mem_setOf_eq, mem_iInter, E]
    refine ⟨fun hw q => hw.trans_lt (ENNReal.coe_lt_coe.mpr q.2.1), ?_⟩
    intro h
    by_contra! ha
    have hb : (a : ℝ≥0∞) < min (σ w) (r : ℝ≥0∞) :=
      lt_min ha (ENNReal.coe_lt_coe.mpr har)
    obtain ⟨q, _, hqa, hqb⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hb
    have hqR : Real.toNNReal (q : ℝ) < r :=
      ENNReal.coe_lt_coe.mp (hqb.trans_le (min_le_right _ _))
    have hqA : a < Real.toNNReal (q : ℝ) := ENNReal.coe_lt_coe.mp hqa
    exact (not_lt_of_ge (hqb.trans_le (min_le_left _ _)).le) (h ⟨q, hqA, hqR⟩)
  rw [he]
  exact MeasurableSet.iInter (fun q =>
    hF q.2.2.le _ (hσ _))
