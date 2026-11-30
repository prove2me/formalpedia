-- Prove2me | Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
-- name    : Dirichlet_Average_Real
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:37:16.809394+00:00
-- url     : https://prove2.me/theorems/c77b3cbc-d06b-5f3a-84f5-4c74c38b816b
-- title:
--   Real
-- statement:
--   Definitions and structural lemmas for Real, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Real.lean

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section RealCarlsonDirichletAverage
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def realCarlsonDirichletAverage (b : ι → ℝ) (z : ι → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ u, f (carlsonAffineForm z u) ∂dirichletMeasure b
end DirichletTransform
end RealCarlsonDirichletAverage


