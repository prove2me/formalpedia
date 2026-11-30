-- Prove2me | Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
-- name    : Carlson_S_Analytic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:32.152928+00:00
-- url     : https://prove2.me/theorems/181ec7d2-7335-55dd-a695-e6d164a20dbf
-- title:
--   Analytic
-- statement:
--   Definitions and structural lemmas for Analytic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean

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


