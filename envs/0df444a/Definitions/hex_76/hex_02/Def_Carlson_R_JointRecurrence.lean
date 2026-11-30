-- Prove2me | Definitions.hex_76.hex_02.Def_Carlson_R_JointRecurrence
-- name    : Carlson_R_JointRecurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:51:21.324308+00:00
-- url     : https://prove2.me/theorems/76025a22-737a-5a64-b03a-06fe1efa15f6
-- title:
--   Joint Recurrence
-- statement:
--   Definitions and structural lemmas for Joint Recurrence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointRecurrence.lean

module
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_95.hex_14.Def_Carlson_R_Recurrence_JointCoefficients
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


