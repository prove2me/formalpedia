-- Prove2me | Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
-- name    : Carlson_L_Relations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:55:57.046034+00:00
-- url     : https://prove2.me/theorems/f0fec689-e3b3-5ea1-b2bd-dd82fd4afa9f
-- title:
--   Relations
-- statement:
--   Definitions and structural lemmas for Relations, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Relations.lean

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


