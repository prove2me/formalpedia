-- Prove2me | Definitions.hex_14.hex_b8.Def_Carlson_R_SlitAssociated
-- name    : Carlson_R_SlitAssociated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:21:47.268321+00:00
-- url     : https://prove2.me/theorems/14b81191-c9ee-53e3-873f-f53be379cd96
-- title:
--   Slit Associated
-- statement:
--   Definitions and structural lemmas for Slit Associated, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitAssociated.lean

module
public import Definitions.hex_23.hex_6d.Def_Carlson_R_AssociatedDependence
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


