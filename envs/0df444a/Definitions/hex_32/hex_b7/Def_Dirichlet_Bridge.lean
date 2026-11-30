-- Prove2me | Definitions.hex_32.hex_b7.Def_Dirichlet_Bridge
-- name    : Dirichlet_Bridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:10:11.412056+00:00
-- url     : https://prove2.me/theorems/32b7d2b6-3f93-4672-b845-fb9c13f5f03d
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Bridge.lean

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace Complex
variable {ι : Type*} [Fintype ι]
end Complex
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
end ProbabilityTheory
end


