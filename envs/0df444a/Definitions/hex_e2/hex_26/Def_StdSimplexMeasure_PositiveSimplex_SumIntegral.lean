-- Prove2me | Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
-- name    : StdSimplexMeasure_PositiveSimplex_SumIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:24:36.809832+00:00
-- url     : https://prove2.me/theorems/e22644c6-b178-41a0-b9ae-9673301363a8
-- title:
--   Sum Integral
-- statement:
--   Definitions and structural lemmas for Sum Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/SumIntegral.lean

module
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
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


