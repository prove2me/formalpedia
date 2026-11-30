-- Prove2me | Definitions.hex_05.hex_84.Def_Carlson_TwoVariable_QuadraticSlit
-- name    : Carlson_TwoVariable_QuadraticSlit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:50:46.325582+00:00
-- url     : https://prove2.me/theorems/05848f4a-faa8-5380-aaab-c7cdc2e4dd5b
-- title:
--   Quadratic Slit
-- statement:
--   Definitions and structural lemmas for Quadratic Slit, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable
end


