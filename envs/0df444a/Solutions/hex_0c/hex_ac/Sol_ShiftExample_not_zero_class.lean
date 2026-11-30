-- Prove2me | solution 1 for ShiftExample.not_zero_class
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:27.988922+00:00
-- url     : https://prove2.me/submissions/646c9360-ee83-4bda-872e-44ccd5d22c8a

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_7e.hex_80.Thm_ShiftExample_norm_Phi_eq_one

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (hp : p ≠ ∞) : ¬ (shiftSystem hp).IsZeroClass := by
  intro h0
  have h : Tendsto (fun t => ‖(shiftSystem hp).Φ t‖) (nhdsWithin 0 (Set.Ici 0)) (𝓝 0) := h0
  have h1 : Tendsto (fun t => ‖(shiftSystem hp).Φ t‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    h.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hev : (fun _ : ℝ => (1 : ℝ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun t => ‖(shiftSystem hp).Φ t‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (norm_Phi_eq_one hp ht).symm
  have h2 : Tendsto (fun t => ‖(shiftSystem hp).Φ t‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) :=
    tendsto_const_nhds.congr' hev
  have h3 : (1 : ℝ) = 0 := tendsto_nhds_unique h2 h1
  exact one_ne_zero h3
end ShiftExample
