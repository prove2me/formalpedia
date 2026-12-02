-- Prove2me | solution 1 for Besicovitch.Example.mem_cell_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:26.780795+00:00
-- url     : https://prove2.me/submissions/f31e4cb2-b136-4519-8b49-b7758a18f59d

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_2b.hex_9d.Def_Besicovitch_Example_Plane
public import Theorems.hex_bc.hex_ab.Thm_Besicovitch_Example_cellLength_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {n : ℕ} {i : ℤ} {x : ℝ} : x ∈ cell n i ↔ cellIndex n x = i := by
  have hpos := cellLength_pos n
  rw [cell, cellIndex, mem_Ico, Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos]
end Besicovitch.Example
