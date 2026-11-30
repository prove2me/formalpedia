-- Prove2me | Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
-- name    : SeveralComplexVariables_ContourIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:56:46.469182+00:00
-- url     : https://prove2.me/theorems/00be39dd-a6d1-4951-8d33-3c18df090025
-- title:
--   Contour Integral
-- statement:
--   Definitions and structural lemmas for Contour Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ContourIntegral.lean

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
@[expose] section
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace α] [TopologicalSpace α]
  [BorelSpace α] [T2Space α]
end


