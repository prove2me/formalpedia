-- Prove2me | Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
-- name    : Carlson_R_SingleIntegral_Continuation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:32:31.528325+00:00
-- url     : https://prove2.me/theorems/d6e9e7c9-246e-5c6e-be7a-9c8ef8334113
-- title:
--   Continuation
-- statement:
--   Definitions and structural lemmas for Continuation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/Continuation.lean

module
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


