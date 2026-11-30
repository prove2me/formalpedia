-- Prove2me | Definitions.hex_05.hex_a9.Def_Carlson_TwoVariable_S
-- name    : Carlson_TwoVariable_S
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:17:17.70458+00:00
-- url     : https://prove2.me/theorems/05a94f71-a33d-554d-bf2f-fb8544632ac7
-- title:
--   S
-- statement:
--   Definitions and structural lemmas for S, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/S.lean

module
public import Definitions.hex_e8.hex_e3.Def_Carlson_TwoVariable_S_Basic
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_01.hex_2b.Def_Carlson_R_Confluence
set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonTwoVariable
namespace DirichletTransform.TwoVariable
end DirichletTransform.TwoVariable
end CarlsonTwoVariable


