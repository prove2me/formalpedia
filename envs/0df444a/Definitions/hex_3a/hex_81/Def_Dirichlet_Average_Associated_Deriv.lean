-- Prove2me | Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
-- name    : Dirichlet_Average_Associated_Deriv
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:35.115155+00:00
-- url     : https://prove2.me/theorems/3a81e94f-9781-4e04-ac69-0ca19288bd97
-- title:
--   Deriv
-- statement:
--   Definitions and structural lemmas for Deriv, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Associated/Deriv.lean

module
public import Definitions.hex_f9.hex_5e.Def_Dirichlet_Average_Associated_Relations
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def iteratedAddDirichletUnit : List ι → (ι → ℂ) → (ι → ℂ)
  | [], b => b
  | i :: is, b => addDirichletUnit (iteratedAddDirichletUnit is b) i
def iteratedDirichletShiftCoeff : List ι → (ι → ℂ) → ℂ
  | [], _ => 1
  | i :: is, b =>
      iteratedDirichletShiftCoeff is b * iteratedAddDirichletUnit is b i
end DirichletTransform


