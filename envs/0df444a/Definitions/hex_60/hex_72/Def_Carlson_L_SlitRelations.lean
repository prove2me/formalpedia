-- Prove2me | Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
-- name    : Carlson_L_SlitRelations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:12:55.307421+00:00
-- url     : https://prove2.me/theorems/6072473e-c77e-4e55-bcf6-3249a3a383dc
-- title:
--   Slit Relations
-- statement:
--   Definitions and structural lemmas for Slit Relations, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


