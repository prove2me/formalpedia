-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_graphMap_image_cellHull_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:52.889347+00:00
-- url     : https://prove2.me/submissions/fb202373-9406-4ff0-beb6-3f443e7c1d27

module
public import Definitions.hex_88.hex_ef.Def_Besicovitch_Example_Cover
public import Mathlib.MeasureTheory.Measure.Regular
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Theorems.hex_31.hex_a3.Thm_Besicovitch_Example_volume_cellHull
public import Theorems.hex_cd.hex_0c.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_cell_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) (U : Set ℝ) :
    μH[1] (graphMap '' cellHull n U) ≤ 2 * volume (cellHull n U) := by
  unfold cellHull
  rw [image_iUnion₂]
  calc μH[1] (⋃ i ∈ {i : ℤ | cell n i ⊆ U}, graphMap '' cell n i)
      ≤ ∑' i : {i : ℤ // cell n i ⊆ U}, μH[1] (graphMap '' cell n i) :=
        measure_biUnion_le _ (Set.to_countable _) _
    _ ≤ ∑' i : {i : ℤ // cell n i ⊆ U}, 2 * volume (cell n i) := by
        gcongr with i; exact hausdorffMeasure_graphMap_image_cell_le _
    _ = 2 * volume (⋃ i ∈ {i : ℤ | cell n i ⊆ U}, cell n i) := by
        rw [ENNReal.tsum_mul_left, ← volume_cellHull]; rfl
end Besicovitch.Example
