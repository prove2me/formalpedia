-- Prove2me | Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
-- name    : Carlson_TwoVariable_R_Associated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:02:59.43233+00:00
-- url     : https://prove2.me/theorems/e6daef3b-89e9-5591-84de-1fd67fd8db02
-- title:
--   Associated
-- statement:
--   Definitions and structural lemmas for Associated, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


