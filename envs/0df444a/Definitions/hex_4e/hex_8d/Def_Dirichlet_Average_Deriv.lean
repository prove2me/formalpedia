-- Prove2me | Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
-- name    : Dirichlet_Average_Deriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:51:39.447054+00:00
-- url     : https://prove2.me/theorems/4e8d01bd-19ed-486b-88a0-7487b4dec5eb
-- title:
--   Deriv
-- statement:
--   Definitions and structural lemmas for Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end CarlsonDirichletAverage


