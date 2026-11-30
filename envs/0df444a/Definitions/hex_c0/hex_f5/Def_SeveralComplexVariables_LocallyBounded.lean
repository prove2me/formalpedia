-- Prove2me | Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
-- name    : SeveralComplexVariables_LocallyBounded
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:56:31.090842+00:00
-- url     : https://prove2.me/theorems/c0f5bdf7-d44c-4de4-a0ec-e6f399b75382
-- title:
--   Locally Bounded
-- statement:
--   Definitions and structural lemmas for Locally Bounded, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyBounded.lean

module
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Calculus.MeanValue
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Complex Filter Function Metric Set
open scoped Classical NNReal Topology
namespace SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
end SeveralComplexVariables
end


