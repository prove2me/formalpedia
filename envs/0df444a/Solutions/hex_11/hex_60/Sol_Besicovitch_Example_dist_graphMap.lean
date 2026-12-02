-- Prove2me | solution 1 for Besicovitch.Example.dist_graphMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:35.366643+00:00
-- url     : https://prove2.me/submissions/a36fb154-356c-4577-871c-ce15be08a339

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (x y : ℝ) :
    dist (graphMap x) (graphMap y) =
      √((x - y) ^ 2 + (besicovitchFun x - besicovitchFun y) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
end Besicovitch.Example
