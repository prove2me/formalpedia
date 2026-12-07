-- Prove2me | solution 2 for Besicovitch.Example.graphMap_apply_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:55.260864+00:00
-- url     : https://prove2.me/submissions/46b100ba-0e29-4f6a-9895-f0c140796aca

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
theorem solution (x : ℝ) : graphMap x 1 = besicovitchFun x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
