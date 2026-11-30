-- Prove2me | Definitions.hex_67.hex_06.Def_Carlson_L_SlitIntegral
-- name    : Carlson_L_SlitIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:02:04.753695+00:00
-- url     : https://prove2.me/theorems/6706e8d1-d1c3-518c-b539-1fed9375cdb1
-- title:
--   Slit Integral
-- statement:
--   Definitions and structural lemmas for Slit Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitIntegral.lean

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


