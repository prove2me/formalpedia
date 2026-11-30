-- Prove2me | Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
-- name    : StdSimplexMeasure_SimplexFTC
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T08:42:52.156859+00:00
-- url     : https://prove2.me/theorems/6ce8018b-ec58-4675-a6ae-c0ec080a707a
-- title:
--   Simplex FTC
-- statement:
--   Definitions and structural lemmas for Simplex FTC, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/SimplexFTC.lean

module
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
@[expose] public section
noncomputable section
namespace MeasureTheory
def finSimplexPoint (v : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc v (1 - ∑ k, v k)
end MeasureTheory


