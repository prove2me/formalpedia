-- Prove2me | Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
-- name    : Dirichlet_Average_DifferentialOperators
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:46:29.156588+00:00
-- url     : https://prove2.me/theorems/f0e263b6-9c44-4f2f-ae68-0cbf625e26d8
-- title:
--   Differential Operators
-- statement:
--   Definitions and structural lemmas for Differential Operators, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/DifferentialOperators.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
set_option autoImplicit true
@[expose] public section
@[expose] public section
noncomputable section CarlsonDirichletAverage
namespace DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
def carlsonPartialDeriv (i : ι)
    (G : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  deriv (fun w ↦ G (Function.update z i w)) (z i)
def carlsonIteratedPartialDeriv : List ι → ((ι → ℂ) → ℂ) → (ι → ℂ) → ℂ
  | [], G, z => G z
  | i :: is, G, z => carlsonPartialDeriv i (fun w => carlsonIteratedPartialDeriv is G w) z
def carlsonTotalDeriv (G : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, carlsonPartialDeriv i G z
def carlsonDirectionalDeriv (a : ι → ℂ) (G : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ i, a i * carlsonPartialDeriv i G z
def carlsonEulerPoissonOperator (i j : ι) (b z : ι → ℂ)
    (G : (ι → ℂ) → ℂ) : ℂ :=
  (z i - z j) * carlsonPartialDeriv i (carlsonPartialDeriv j G) z +
    b i * carlsonPartialDeriv j G z - b j * carlsonPartialDeriv i G z
end DirichletTransform
end CarlsonDirichletAverage


