-- Prove2me | Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
-- name    : Carlson_R_ZeroParameter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:28:12.780474+00:00
-- url     : https://prove2.me/theorems/2676ac6b-a757-5ae1-9871-30a2a94ed433
-- title:
--   Zero Parameter
-- statement:
--   Definitions and structural lemmas for Zero Parameter, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ZeroParameter.lean

module
public import Definitions.hex_78.hex_5c.Def_Carlson_ZeroParameter
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


