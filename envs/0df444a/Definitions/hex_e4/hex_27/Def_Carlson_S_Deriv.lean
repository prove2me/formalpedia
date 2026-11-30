-- Prove2me | Definitions.hex_e4.hex_27.Def_Carlson_S_Deriv
-- name    : Carlson_S_Deriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:00:25.457999+00:00
-- url     : https://prove2.me/theorems/e427e720-ff1e-570a-ac8c-535527aa0afa
-- title:
--   Deriv
-- statement:
--   Definitions and structural lemmas for Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Deriv.lean

module
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


