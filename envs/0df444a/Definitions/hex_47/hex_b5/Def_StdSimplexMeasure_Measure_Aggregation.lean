-- Prove2me | Definitions.hex_47.hex_b5.Def_StdSimplexMeasure_Measure_Aggregation
-- name    : StdSimplexMeasure_Measure_Aggregation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T06:44:08.992044+00:00
-- url     : https://prove2.me/theorems/47b5e8d1-04e3-5c1d-ac98-89b8ffae2c06
-- title:
--   Aggregation
-- statement:
--   Definitions and structural lemmas for Aggregation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Measure/Aggregation.lean

module
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Dirac
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
noncomputable section StdSimplexCoordinateMeasure
namespace MeasureTheory.Measure
variable {ι : Type*} [Fintype ι]
open scoped Classical
@[expose] def stdSimplexAggregateDensity
    {κ : Type*} [Fintype κ] (f : ι → κ) (v : κ → ℝ) : ENNReal := by
  classical
  exact ∏ k,
      (ENNReal.ofReal (v k)) ^
          (stdSimplexAggregateFiberCard f k - 1) /
        (Nat.factorial
          (stdSimplexAggregateFiberCard f k - 1) : ENNReal)
end MeasureTheory.Measure
end StdSimplexCoordinateMeasure


