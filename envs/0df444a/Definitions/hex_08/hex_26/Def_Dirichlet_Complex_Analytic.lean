-- Prove2me | Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
-- name    : Dirichlet_Complex_Analytic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:08:26.723899+00:00
-- url     : https://prove2.me/theorems/08268877-f3dc-48db-a9cf-cf8461075c54
-- title:
--   Analytic
-- statement:
--   Definitions and structural lemmas for Analytic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Complex/Analytic.lean

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
@[expose] public section
noncomputable section
namespace ProbabilityTheory
variable {ι : Type*} [Fintype ι]
end ProbabilityTheory
end


