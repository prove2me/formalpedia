-- Prove2me | Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
-- name    : Carlson_R_SingleIntegralAnalytic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:32:31.500387+00:00
-- url     : https://prove2.me/theorems/b304619f-bdd3-5cff-9be3-6441a479db41
-- title:
--   Single Integral Analytic
-- statement:
--   Definitions and structural lemmas for Single Integral Analytic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegralAnalytic.lean

module
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
public import Definitions.hex_28.hex_e0.Def_SeveralComplexVariables_DominatedIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
end DirichletTransform


