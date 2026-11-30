-- Prove2me | Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
-- name    : StdSimplexMeasure_IntrinsicMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T07:30:46.355309+00:00
-- url     : https://prove2.me/theorems/74f35f1d-fe26-4c68-8f0e-8ad072da1596
-- title:
--   Intrinsic Measure
-- statement:
--   Definitions and structural lemmas for Intrinsic Measure, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/IntrinsicMeasure.lean

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Theorems.hex_bd.hex_6d.Thm_Convexity_StdSimplex_measurableEmbedding_coordinates
public import Theorems.hex_a3.hex_5e.Thm_Convexity_StdSimplex_range_coordinates

set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
@[expose] public section
noncomputable section
namespace Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
def coordinateMeasure : Measure (StdSimplex ℝ ι) :=
  stdSimplexMeasure.comap coordinates
theorem map_coordinates_coordinateMeasure :
    Measure.map coordinates (coordinateMeasure (ι := ι)) =
      stdSimplexMeasure.restrict (coordinateSet ℝ ι) := by
  rw [coordinateMeasure, measurableEmbedding_coordinates.map_comap, range_coordinates]
instance : IsFiniteMeasure (coordinateMeasure (ι := ι)) := by
  have hm : IsFiniteMeasure (Measure.map coordinates (coordinateMeasure (ι := ι))) := by
    rw [map_coordinates_coordinateMeasure]
    infer_instance
  exact Measure.isFiniteMeasure_of_map measurableEmbedding_coordinates.measurable.aemeasurable
end Convexity.StdSimplex
end


