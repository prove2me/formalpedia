-- Prove2me | Definitions.hex_2a.hex_54.Def_Dirichlet_Average_Associated_Analytic
-- name    : Dirichlet_Average_Associated_Analytic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:50:05.768831+00:00
-- url     : https://prove2.me/theorems/2a549b20-f354-5092-aeb1-dffb85150726
-- title:
--   Analytic
-- statement:
--   Definitions and structural lemmas for Analytic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Analytic.lean

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


