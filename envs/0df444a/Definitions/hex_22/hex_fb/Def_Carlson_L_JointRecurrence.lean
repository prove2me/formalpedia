-- Prove2me | Definitions.hex_22.hex_fb.Def_Carlson_L_JointRecurrence
-- name    : Carlson_L_JointRecurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:04:56.476132+00:00
-- url     : https://prove2.me/theorems/22fb34a7-cd11-5f3c-91ab-b87417919823
-- title:
--   Joint Recurrence
-- statement:
--   Definitions and structural lemmas for Joint Recurrence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/JointRecurrence.lean

module
public import Definitions.hex_76.hex_02.Def_Carlson_R_JointRecurrence
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


