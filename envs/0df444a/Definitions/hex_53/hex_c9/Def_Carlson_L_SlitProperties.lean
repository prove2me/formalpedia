-- Prove2me | Definitions.hex_53.hex_c9.Def_Carlson_L_SlitProperties
-- name    : Carlson_L_SlitProperties
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T11:08:39.871983+00:00
-- url     : https://prove2.me/theorems/53c9ca7b-3b37-5418-8dea-05d188f2671e
-- title:
--   Slit Properties
-- statement:
--   Definitions and structural lemmas for Slit Properties, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitProperties.lean

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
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


