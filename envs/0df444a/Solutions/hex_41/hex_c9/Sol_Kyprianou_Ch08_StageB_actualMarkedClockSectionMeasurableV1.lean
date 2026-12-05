-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.actualMarkedClockSectionMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:59.998706+00:00
-- url     : https://prove2.me/submissions/e60958d5-b115-4499-afbf-c1e635899d10

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_a3.hex_48.Thm_AvramDividend_Classical_avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (X : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (E : Set ((ℝ≥0 × Ω) × ℝ)) (hE : MeasurableSet E) :
    let Z := fun t w => X.X t w - Function.leftLim (fun u => X.X u w) t
    let N := fun w => (Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ Z t w ≠ 0}).map
      (fun t => (t, Z t w))
    Measurable (fun w => N w {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}) := by
  classical
  intro Z N
  obtain ⟨T,A,J,hT,hA,hJ,hN⟩ :=
    AvramDividend.Classical.avram_a99_original_measurable_physical_marked_jump_measure_dirac_enumeration_20261114 X
  let Eₙ := fun k => A k ∩ {w | ((T k w,w),J k w) ∈ E}
  have hM (k : ℕ) : MeasurableSet (Eₙ k) :=
    (hA k).inter (hE.preimage (((hT k).prodMk measurable_id).prodMk (hJ k)))
  have he : (fun w => N w {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}) =
      fun w => ∑' k, (Eₙ k).indicator (fun _ => (1 : ℝ≥0∞)) w := by
    funext w
    let B := {p : ℝ≥0 × ℝ | ((p.1,w),p.2) ∈ E}
    have hB : MeasurableSet B :=
      hE.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    change N w B = _
    rw [show N w = _ from hN w, Measure.sum_apply _ hB]
    apply tsum_congr
    intro k
    by_cases hw : w ∈ A k
    · rw [indicator_of_mem hw]
      have hB' : (T k w,J k w) ∈ B ↔ w ∈ Eₙ k := by simp [B,Eₙ,hw]
      by_cases h : (T k w,J k w) ∈ B
      · rw [Measure.dirac_apply_of_mem h, indicator_of_mem (hB'.1 h)]
      · rw [Measure.dirac_apply' _ hB, indicator_of_notMem h, indicator_of_notMem (h ∘ hB'.2)]
    · simp [Eₙ,hw]
  rw [he]
  exact Measurable.tsum fun k => measurable_const.indicator (hM k)
