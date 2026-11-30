-- Prove2me | Definitions.hex_f8.hex_00.Def_Carlson_TwoVariable_L_Inversion
-- name    : Carlson_TwoVariable_L_Inversion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:08:52.137456+00:00
-- url     : https://prove2.me/theorems/f800ea2a-ea06-5ac9-aa4b-7fdcd953aa8f
-- title:
--   Inversion
-- statement:
--   Definitions and structural lemmas for Inversion, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L/Inversion.lean

module
public import Definitions.hex_f9.hex_56.Def_Carlson_TwoVariable_R_Inversion
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


