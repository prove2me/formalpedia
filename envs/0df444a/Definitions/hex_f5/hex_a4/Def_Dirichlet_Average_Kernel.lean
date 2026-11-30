-- Prove2me | Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
-- name    : Dirichlet_Average_Kernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:04:04.513036+00:00
-- url     : https://prove2.me/theorems/f5a48258-9f84-407f-a23e-fd15b06d3f82
-- title:
--   Kernel
-- statement:
--   Definitions and structural lemmas for Kernel, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Kernel.lean

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
@[expose] public section
noncomputable section CarlsonDirichletKernel
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
def carlsonAffineForm (z : ι → ℂ) (u : ι → ℝ) : ℂ :=
  ∑ i, (u i : ℂ) * z i
noncomputable def carlsonAffineFormCLM (u : ι → ℝ) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, (u i : ℂ) • (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ)
def carlsonSimplexCLM (z : ι → ℂ) : (ι → ℝ) →L[ℝ] ℂ :=
  ∑ k, z k • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj k))
end DirichletTransform
end CarlsonDirichletKernel


