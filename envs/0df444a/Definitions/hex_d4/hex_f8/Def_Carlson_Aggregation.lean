-- Prove2me | Definitions.hex_d4.hex_f8.Def_Carlson_Aggregation
-- name    : Carlson_Aggregation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T05:12:48.34412+00:00
-- url     : https://prove2.me/theorems/d4f8245a-666e-5481-80eb-ded5c2cff8fd
-- title:
--   Aggregation
-- statement:
--   Definitions and structural lemmas for Aggregation, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/Aggregation.lean

module
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
end DirichletTransform
end


