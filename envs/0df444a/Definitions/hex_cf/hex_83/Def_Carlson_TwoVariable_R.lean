-- Prove2me | Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
-- name    : Carlson_TwoVariable_R
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:39:25.644917+00:00
-- url     : https://prove2.me/theorems/cf83dfce-4699-5f29-bf59-1b620931c0f4
-- title:
--   R
-- statement:
--   Definitions and structural lemmas for R, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R.lean

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonTwoVariable
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable
end CarlsonTwoVariable


