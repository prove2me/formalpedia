-- Prove2me | Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
-- name    : Dirichlet_Average_Aggregation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:05:33.763604+00:00
-- url     : https://prove2.me/theorems/6f280a2e-9cfb-50d6-8164-068b04555c91
-- title:
--   Aggregation
-- statement:
--   Definitions and structural lemmas for Aggregation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_0e.hex_a7.Def_Dirichlet_Moments
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
end DirichletTransform
end


