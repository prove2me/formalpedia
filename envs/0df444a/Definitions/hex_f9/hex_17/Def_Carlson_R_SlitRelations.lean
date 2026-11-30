-- Prove2me | Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
-- name    : Carlson_R_SlitRelations
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:50:08.97161+00:00
-- url     : https://prove2.me/theorems/f917674f-8802-5fe3-979e-d9d695079eaa
-- title:
--   Slit Relations
-- statement:
--   Definitions and structural lemmas for Slit Relations, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


