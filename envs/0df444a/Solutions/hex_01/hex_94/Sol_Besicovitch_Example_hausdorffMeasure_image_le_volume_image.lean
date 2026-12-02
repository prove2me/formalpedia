-- Prove2me | solution 1 for Besicovitch.Example.hausdorffMeasure_image_le_volume_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:37.604054+00:00
-- url     : https://prove2.me/submissions/c3966e76-f040-4b66-aa53-1d9a1da59cc2

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_b4.hex_f8.Thm_Besicovitch_Example_image_subset_graphMap_image
public import Theorems.hex_85.hex_dc.Thm_Besicovitch_Example_hausdorffMeasure_graphMap_image_le


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {f : ℝ → Plane} {S : Set ℝ}
    (hS : S ⊆ f ⁻¹' besicovitchSet) :
    μH[1] (f '' S) ≤ 2 * volume ((fun t ↦ f t 0) '' S) :=
  (measure_mono (image_subset_graphMap_image hS)).trans
    (hausdorffMeasure_graphMap_image_le _)
end Besicovitch.Example
