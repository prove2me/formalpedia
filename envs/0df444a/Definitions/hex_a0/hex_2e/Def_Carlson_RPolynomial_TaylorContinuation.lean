-- Prove2me | Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
-- name    : Carlson_RPolynomial_TaylorContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:10.612321+00:00
-- url     : https://prove2.me/theorems/a02e3596-7695-4264-85ff-b6ebd4b7bc5f
-- title:
--   Taylor Continuation
-- statement:
--   Definitions and structural lemmas for Taylor Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial/TaylorContinuation.lean

module
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.Analysis.Complex.TaylorSeries
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical Topology NNReal ENNReal
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


