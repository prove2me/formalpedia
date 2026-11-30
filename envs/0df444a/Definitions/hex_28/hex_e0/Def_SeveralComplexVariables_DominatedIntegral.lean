-- Prove2me | Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
-- name    : SeveralComplexVariables_DominatedIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:58:24.557654+00:00
-- url     : https://prove2.me/theorems/28e0d0cc-f5a0-498a-957e-3c50d9010a99
-- title:
--   Dominated Integral
-- statement:
--   Definitions and structural lemmas for Dominated Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/DominatedIntegral.lean

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Complex.Schwarz
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
@[expose] section
variable {α ι : Type*} [MeasurableSpace α] [Fintype ι]
end


