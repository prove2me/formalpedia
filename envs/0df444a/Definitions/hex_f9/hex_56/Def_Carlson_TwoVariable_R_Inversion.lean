-- Prove2me | Definitions.hex_f9.hex_56.Def_Carlson_TwoVariable_R_Inversion
-- name    : Carlson_TwoVariable_R_Inversion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:02:11.570872+00:00
-- url     : https://prove2.me/theorems/f9561237-e4f5-5246-b9bb-47412b7a3a8f
-- title:
--   Inversion
-- statement:
--   Definitions and structural lemmas for Inversion, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Inversion.lean

module
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


