-- Prove2me | solution 1 for Besicovitch.Example.volume_cellHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:50.864088+00:00
-- url     : https://prove2.me/submissions/81ced868-ab3c-4f71-81ef-48118a2c5422

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_cb.hex_e5.Thm_Besicovitch_Example_cell_disjoint


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (U : Set ℝ) :
    volume (cellHull n U) = ∑' i : {i : ℤ // cell n i ⊆ U}, volume (cell n i) := by
  unfold cellHull
  refine measure_biUnion (Set.to_countable _) ?_ fun i _ ↦ measurableSet_Ico
  intro i _ j _ hij
  exact cell_disjoint hij
end Besicovitch.Example
