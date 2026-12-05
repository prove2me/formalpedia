-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.borelRightContinuousEvaluationFromDenseSamplesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:16:05.23082+00:00
-- url     : https://prove2.me/submissions/35ccce7e-8ee8-4f28-b991-4875544b1b43

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Topology Filter
open scoped NNReal
set_option autoImplicit false

theorem solution (d : ℕ → ℝ≥0) (hd : DenseRange d) :
    ∃ Eval : ℝ≥0 × (ℕ → ℝ) → ℝ, Measurable Eval ∧
      ∀ (f : ℝ≥0 → ℝ), (∀ t, ContinuousWithinAt f (Ici t) t) →
        ∀ t, Eval (t, fun k => f (d k)) = f t := by
  classical
  let δ : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hP (n : ℕ) (t : ℝ≥0) : ∃ k, d k ∈ Ioo t (t + δ n) := by
    have hlt : t < t + δ n := lt_add_of_pos_right _ (hδ n)
    exact hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hlt)
  let j (n : ℕ) (t : ℝ≥0) : ℕ := Nat.find (hP n t)
  have hj (n : ℕ) : Measurable (j n) := by
    apply measurable_find (hP n)
    intro k
    have ht : Measurable (fun z : ℝ≥0 => z + δ n) := measurable_id.add_const _
    exact (measurableSet_lt (f := fun z : ℝ≥0 => z) (g := fun _ => d k)
      measurable_id measurable_const).inter
        (measurableSet_lt (f := fun _ => d k) (g := fun z => z + δ n) measurable_const ht)
  let F (n : ℕ) (z : ℝ≥0 × (ℕ → ℝ)) : ℝ := z.2 (j n z.1)
  have hV : Measurable (fun p : ℕ × (ℕ → ℝ) => p.2 p.1) :=
    measurable_from_prod_countable_right (fun k : ℕ => measurable_pi_apply k)
  have hF (n : ℕ) : Measurable (F n) :=
    hV.comp (((hj n).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun z => limUnder atTop (fun n => F n z),
    (StronglyMeasurable.limUnder (fun n => (hF n).stronglyMeasurable)).measurable,
    ?_⟩
  intro f hf t
  have ht (n : ℕ) : d (j n t) ∈ Ioo t (t+δ n) := Nat.find_spec (hP n t)
  have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ≥0)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hRight : Tendsto (fun n => t+δ n) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδ0
  have hSeq : Tendsto (fun n => d (j n t)) atTop (𝓝[≥] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ht n).1.le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRight
      (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  exact ((hf t).tendsto.comp hSeq).limUnder_eq
