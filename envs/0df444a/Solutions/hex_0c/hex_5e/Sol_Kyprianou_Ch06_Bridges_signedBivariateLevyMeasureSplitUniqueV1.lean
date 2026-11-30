-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.signedBivariateLevyMeasureSplitUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:10:17.910961+00:00
-- url     : https://prove2.me/submissions/e94ad62d-a9ee-4197-b764-8722cca6794a

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Uniqueness of the positive and negative spatial parts of a bivariate
Lévy measure when neither decomposition has mass on the zero spatial axis. -/
theorem solution
    (mp mm np nm : Measure (NNReal × Real))
    (hp : mp {z | z.2 ≤ 0} = 0) (hm : mm {z | 0 ≤ z.2} = 0)
    (hp' : np {z | z.2 ≤ 0} = 0) (hm' : nm {z | 0 ≤ z.2} = 0)
    (h : mp + mm = np + nm) : mp = np ∧ mm = nm := by
  let S : Set (NNReal × Real) := {z | 0 < z.2}
  have hs : MeasurableSet S := measurableSet_lt measurable_const measurable_snd
  have hsc : Sᶜ = {z | z.2 ≤ 0} := by ext z; simp [S, not_lt]
  have hmp : mp.restrict S = mp := by
    have hh := Measure.restrict_add_restrict_compl (μ := mp) hs
    rw [hsc, Measure.restrict_eq_zero.mpr hp, add_zero] at hh
    exact hh
  have hnp : np.restrict S = np := by
    have hh := Measure.restrict_add_restrict_compl (μ := np) hs
    rw [hsc, Measure.restrict_eq_zero.mpr hp', add_zero] at hh
    exact hh
  have hmm : mm.restrict S = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null (show S ⊆ {z | 0 ≤ z.2} from fun z hz => (show 0 ≤ z.2 from le_of_lt (show 0 < z.2 from hz))) hm)
  have hnm : nm.restrict S = 0 :=
    Measure.restrict_eq_zero.mpr (measure_mono_null (show S ⊆ {z | 0 ≤ z.2} from fun z hz => (show 0 ≤ z.2 from le_of_lt (show 0 < z.2 from hz))) hm')
  have hplus := congrArg (fun mu : Measure (NNReal × Real) => mu.restrict S) h
  simp only [Measure.restrict_add, hmp, hnp, hmm, hnm, add_zero] at hplus
  have hmmc : mm.restrict Sᶜ = mm := by
    have hh := Measure.restrict_add_restrict_compl (μ := mm) hs
    rw [hmm, zero_add] at hh
    exact hh
  have hnmc : nm.restrict Sᶜ = nm := by
    have hh := Measure.restrict_add_restrict_compl (μ := nm) hs
    rw [hnm, zero_add] at hh
    exact hh
  have hminus := congrArg (fun mu : Measure (NNReal × Real) => mu.restrict Sᶜ) h
  simp only [Measure.restrict_add, hsc, Measure.restrict_eq_zero.mpr hp,
    Measure.restrict_eq_zero.mpr hp', zero_add] at hminus
  rw [← hsc, hmmc, hnmc] at hminus
  exact ⟨hplus, hminus⟩
