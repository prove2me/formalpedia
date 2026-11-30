-- Prove2me | Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
-- name    : Carlson_R_Relations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:14:00.510396+00:00
-- url     : https://prove2.me/theorems/0d038c5d-415f-537f-ba53-496a79854b1f
-- title:
--   Relations
-- statement:
--   Definitions and structural lemmas for Relations, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Relations.lean

module
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonR


