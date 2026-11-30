-- Prove2me | Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
-- name    : Dirichlet_Average_JointContinuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:37.352077+00:00
-- url     : https://prove2.me/theorems/a059d8dc-c879-441c-a90d-b20a7fbb99ae
-- title:
--   Joint Continuation
-- statement:
--   Definitions and structural lemmas for Joint Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


