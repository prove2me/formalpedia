-- Prove2me | Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
-- name    : StdSimplexMeasure_PositiveSimplex_Aggregation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:38:43.616519+00:00
-- url     : https://prove2.me/theorems/16811589-527b-5db3-83c5-33e80749b2db
-- title:
--   Aggregation
-- statement:
--   Definitions and structural lemmas for Aggregation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
@[expose] public section
noncomputable section
def posSimplexAggregateDensity {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (z : β → ℝ) : ENNReal :=
  ∏ k, ENNReal.ofReal (z k) ^ (Fintype.card {i : α // f i = k} - 1) /
    (Nat.factorial (Fintype.card {i : α // f i = k} - 1) : ENNReal)


