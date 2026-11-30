-- Prove2me | Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
-- name    : Carlson_R_Deriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:07:39.714326+00:00
-- url     : https://prove2.me/theorems/956fd2f1-1a6f-4602-8caf-8bfee6970411
-- title:
--   Deriv
-- statement:
--   Definitions and structural lemmas for Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Deriv.lean

module
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonR


