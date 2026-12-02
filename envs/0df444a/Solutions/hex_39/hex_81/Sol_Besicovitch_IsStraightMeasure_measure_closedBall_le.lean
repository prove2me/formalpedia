-- Prove2me | solution 1 for Besicovitch.IsStraightMeasure.measure_closedBall_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:18.256371+00:00
-- url     : https://prove2.me/submissions/9c62ff73-784e-4158-97ad-b6f1ec9361ae

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_21.hex_59.Def_Besicovitch_Measure_StraightDifferentiation

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
namespace Besicovitch
namespace IsStraightMeasure
theorem _root_.solution {mu : Measure X}
    (hmu : IsStraightMeasure mu) (z : X) (r : ℝ) :
    mu (Metric.closedBall z r) ≤ ENNReal.ofReal (2 * r) := by
  apply (hmu _ measurableSet_closedBall).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have hxz : dist x z ≤ r := Metric.mem_closedBall.mp hx
  have hzy : dist z y ≤ r := by simpa [dist_comm] using Metric.mem_closedBall.mp hy
  exact (dist_triangle x z y).trans (by linarith)
end IsStraightMeasure
end Besicovitch
