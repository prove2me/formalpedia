-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_le_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:10:33.816584+00:00
-- url     : https://prove2.me/submissions/ccab9138-2477-495d-90c6-985dbe90f1da

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_fb.hex_2a.Thm_Besicovitch_Example_cellHull_subset
public import Theorems.hex_97.hex_60.Thm_Besicovitch_Example_monotone_cellHull
public import Theorems.hex_84.hex_79.Thm_Besicovitch_Example_iUnion_cellHull_of_isOpen
public import Theorems.hex_27.hex_be.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_cellHull_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {U : Set ℝ} (hU : IsOpen U) :
    μH[1] (graphMap '' U) ≤ 2 * volume U := by
  have hmono : Monotone fun n ↦ graphMap '' cellHull n U :=
    fun m n hmn ↦ image_mono (monotone_cellHull U hmn)
  have hlim := tendsto_measure_iUnion_atTop (μ := μH[1]) hmono
  rw [← image_iUnion, iUnion_cellHull_of_isOpen hU] at hlim
  refine le_of_tendsto' hlim fun n ↦ ?_
  calc μH[1] (graphMap '' cellHull n U) ≤ 2 * volume (cellHull n U) :=
        hausdorffMeasure_graphMap_image_cellHull_le n U
    _ ≤ 2 * volume U := by gcongr; exact cellHull_subset n U
end Besicovitch.Example
