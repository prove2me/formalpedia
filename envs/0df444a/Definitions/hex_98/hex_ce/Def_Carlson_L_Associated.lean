-- Prove2me | Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
-- name    : Carlson_L_Associated
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:03:56.49061+00:00
-- url     : https://prove2.me/theorems/98ce1941-b526-4d17-ba50-c6e43fd038f5
-- title:
--   Associated
-- statement:
--   Definitions and structural lemmas for Associated, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Associated.lean

module
public import Definitions.hex_f0.hex_fe.Def_Carlson_L_Relations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


