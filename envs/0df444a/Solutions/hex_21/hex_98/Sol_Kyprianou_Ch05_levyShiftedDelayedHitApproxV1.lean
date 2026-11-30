-- Prove2me | solution 1 for Kyprianou.Ch05.levyShiftedDelayedHitApproxV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T11:19:47.401687+00:00
-- url     : https://prove2.me/submissions/f84454f4-bfdf-4c40-84f7-0a8f0dcf0426

import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Probability.Process.Stopping
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_b4.hex_59.Thm_Kyprianou_Ch05_openHitAfterExtendedStopV1
import Theorems.hex_8b.hex_20.Thm_Kyprianou_Ch05_closedHitAfterExtendedStopApproxV1
import Theorems.hex_94.hex_9f.Thm_Kyprianou_Ch05_extendedStopAddNNRealV1
import Theorems.hex_cb.hex_8f.Thm_Kyprianou_Ch05_shiftedHitClockAddV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- On the finite-stop event, the relative delayed closed-hit clocks have
the same neighbourhood convergence as the absolute stopping clocks. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (x : ℝ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → ∀ j : ℕ,
      (⨆ n : ℕ, sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) ''
        {u | 1 / ((j : ℝ≥0) + 1) ≤ u ∧
          X ((τ w).untopD 0 + u) w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun u : ℝ≥0 => (u : WithTop ℝ≥0)) ''
        {u | 1 / ((j : ℝ≥0) + 1) ≤ u ∧ X ((τ w).untopD 0 + u) w = x}) := by
  have hadd := Kyprianou.Ch05.shiftedHitClockAddV1
  have hrc := Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P X hX F hF
  have hl (j : ℕ) := Kyprianou.Ch05.closedHitAfterExtendedStopApproxV1
    P F X hX hF (fun w => τ w + (1 / ((j : ℝ≥0) + 1) : ℝ≥0))
      {x} isClosed_singleton
    (fun n w => sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
      {t | τ w + (1 / ((j : ℝ≥0) + 1) : ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        X t w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}}))
    (fun _ _ => rfl) (fun n =>
      Kyprianou.Ch05.openHitAfterExtendedStopV1 P F X hX hF hrc _
        (Kyprianou.Ch05.extendedStopAddNNRealV1 F τ hτ _) _ Metric.isOpen_thickening)
  filter_upwards [ae_all_iff.2 hl] with w hw hf j
  let s := (τ w).untopD 0
  have hs : τ w = (s : WithTop ℝ≥0) := by
    cases h : τ w with
    | top => exact (hf h).elim
    | coe t =>
      change (t : WithTop ℝ≥0) = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [h]
      rfl
  have h := hw j
  simp only [hs, ← WithTop.coe_add, WithTop.coe_le_coe, mem_singleton_iff] at h
  let a : ℝ≥0 := 1 / ((j : ℝ≥0) + 1)
  change (⨆ n : ℕ, sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
    {t | s + a ≤ t ∧ X t w ∈ Metric.thickening (1 / ((n : ℝ) + 1)) {x}})) =
      sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | s + a ≤ t ∧ X t w = x}) at h
  have hc := hadd (fun t => X t w) s a {x}
  simp only [mem_singleton_iff] at hc
  simp only [hadd, hc] at h
  rw [← ENNReal.add_iSup] at h
  exact (ENNReal.add_right_inj ENNReal.coe_ne_top).mp h
