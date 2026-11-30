-- Prove2me | Definitions.hex_7f.hex_8b.Def_Carlson_S_Properties
-- name    : Carlson_S_Properties
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:35.730263+00:00
-- url     : https://prove2.me/theorems/7f8b841a-7a10-4d21-b5a9-436e2b95add2
-- title:
--   Properties
-- statement:
--   Definitions and structural lemmas for Properties, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Properties.lean

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


