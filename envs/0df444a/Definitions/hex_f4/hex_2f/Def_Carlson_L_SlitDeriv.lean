-- Prove2me | Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
-- name    : Carlson_L_SlitDeriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:19:20.432328+00:00
-- url     : https://prove2.me/theorems/f42f149e-3859-5216-8d1f-3519e61f5551
-- title:
--   Slit Deriv
-- statement:
--   Definitions and structural lemmas for Slit Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


