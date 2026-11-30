-- Prove2me | Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
-- name    : Carlson_L_Deriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:29:14.198619+00:00
-- url     : https://prove2.me/theorems/a69a9b85-f49a-5c9f-88eb-5486a471bc88
-- title:
--   Deriv
-- statement:
--   Definitions and structural lemmas for Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/Deriv.lean

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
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


