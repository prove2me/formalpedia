-- Prove2me | solution 1 for Besicovitch.measurableSet_uniformDensitySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:18:01.580178+00:00
-- url     : https://prove2.me/submissions/c30cddab-e64b-4f9a-bd44-3d17e9072a0e

module
public import Definitions.hex_14.hex_41.Def_Besicovitch_Measure_DensityBasic
public import Mathlib.MeasureTheory.Measure.Prod
public import Definitions.hex_70.hex_8f.Def_Besicovitch_Measure_UniformDensity
public import Theorems.hex_dd.hex_36.Thm_Besicovitch_measurable_measure_ball

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
namespace Besicovitch
theorem _root_.solution [SecondCountableTopology X] [OpensMeasurableSpace X]
    (mu : Measure X) [SFinite mu]
    {A : Set X} (hA : MeasurableSet A) (γ : ℝ) (m : ℕ) :
    MeasurableSet (uniformDensitySet mu A γ m) := by
  rw [show uniformDensitySet mu A γ m =
      A ∩ ⋂ q : ℚ, ⋂ (_ : 0 < (q : ℝ)), ⋂ (_ : (q : ℝ) < 1 / (m + 1 : ℝ)),
        {x | ENNReal.ofReal (2 * γ * (q : ℝ)) ≤ mu (Metric.ball x q)} by
    ext x
    simp only [uniformDensitySet, mem_setOf_eq, mem_inter_iff, mem_iInter]]
  refine hA.inter <| MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_le measurable_const (measurable_measure_ball mu q)
end Besicovitch
