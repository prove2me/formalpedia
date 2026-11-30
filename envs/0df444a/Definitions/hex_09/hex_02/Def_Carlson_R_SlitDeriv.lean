-- Prove2me | Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
-- name    : Carlson_R_SlitDeriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:55:50.715709+00:00
-- url     : https://prove2.me/theorems/0902b9f1-94d8-5481-b218-2c86e0150b33
-- title:
--   Slit Deriv
-- statement:
--   Definitions and structural lemmas for Slit Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


