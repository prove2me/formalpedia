-- Prove2me | Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
-- name    : Carlson_R_ContinuedRecurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:04:35.784081+00:00
-- url     : https://prove2.me/theorems/c8f1013c-ddcb-507b-ace5-ffbe752c3616
-- title:
--   Continued Recurrence
-- statement:
--   Definitions and structural lemmas for Continued Recurrence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/ContinuedRecurrence.lean

module
public import Definitions.hex_3f.hex_97.Def_Carlson_R_AssociatedRecurrence
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
end DirichletTransform
end


