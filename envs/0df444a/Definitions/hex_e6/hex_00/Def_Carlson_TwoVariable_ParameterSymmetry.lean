-- Prove2me | Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
-- name    : Carlson_TwoVariable_ParameterSymmetry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:49:41.937688+00:00
-- url     : https://prove2.me/theorems/e600c9ef-f89e-5378-bf5a-8ecd5edd773b
-- title:
--   Parameter Symmetry
-- statement:
--   Definitions and structural lemmas for Parameter Symmetry, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable


