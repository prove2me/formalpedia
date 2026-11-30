-- Prove2me | Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
-- name    : SeveralComplexVariables_ParametricIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:21:56.995889+00:00
-- url     : https://prove2.me/theorems/e7e38b09-70cc-4dd0-9081-081d0e617201
-- title:
--   Parametric Integral
-- statement:
--   Definitions and structural lemmas for Parametric Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ParametricIntegral.lean

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Filter MeasureTheory Set
open scoped Topology
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
end


