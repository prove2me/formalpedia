-- Prove2me | Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
-- name    : Dirichlet_Complex_Parametric
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:45:50.319377+00:00
-- url     : https://prove2.me/theorems/7a3baf83-6709-5286-93c0-12248325e140
-- title:
--   Parametric
-- statement:
--   Definitions and structural lemmas for Parametric, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Parametric.lean

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set Metric
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
end DirichletTransform
end


