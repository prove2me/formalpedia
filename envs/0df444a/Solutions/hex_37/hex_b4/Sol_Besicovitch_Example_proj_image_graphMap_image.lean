-- Prove2me | solution 1 for Besicovitch.Example.proj_image_graphMap_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:59:43.595544+00:00
-- url     : https://prove2.me/submissions/4ee38d07-aace-4fb6-b5d2-28f1e39951a7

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
theorem _root_.solution (A : Set ℝ) :
    (fun p : Plane ↦ p 0) '' (graphMap '' A) = A := by
  rw [image_image]; simp
end Besicovitch.Example
