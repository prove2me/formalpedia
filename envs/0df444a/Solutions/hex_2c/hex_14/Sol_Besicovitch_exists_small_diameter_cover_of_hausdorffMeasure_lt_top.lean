-- Prove2me | solution 1 for Besicovitch.exists_small_diameter_cover_of_hausdorffMeasure_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:49.167919+00:00
-- url     : https://prove2.me/submissions/a0083c9a-72a0-4f20-89a9-64ccd8e45f9a

module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_79.hex_1e.Def_Besicovitch_Measure_HausdorffSeparable

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set TopologicalSpace
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {s : Set X}
    (hs : μH[1] s < ∞) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ t : ℕ → Set X,
      s ⊆ ⋃ n, t n ∧ ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal epsilon := by
  rw [Measure.hausdorffMeasure_apply] at hs
  have h := lt_of_le_of_lt
    (le_iSup_of_le (ENNReal.ofReal epsilon)
      (le_iSup_of_le (ENNReal.ofReal_pos.mpr hepsilon) le_rfl)) hs
  simp only [iInf_lt_iff] at h
  obtain ⟨t, ht, hdiam, -⟩ := h
  exact ⟨t, ht, hdiam⟩
end Besicovitch
