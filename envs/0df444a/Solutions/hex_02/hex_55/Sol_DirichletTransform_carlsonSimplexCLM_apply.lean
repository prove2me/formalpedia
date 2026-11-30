-- Prove2me | solution 1 for DirichletTransform.carlsonSimplexCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:07.813866+00:00
-- url     : https://prove2.me/submissions/8a354162-c6e7-487e-bff9-c41e9277fb64

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) (u : ι → ℝ) :
    carlsonSimplexCLM z u = carlsonAffineForm z u := by
  simp [carlsonSimplexCLM, carlsonAffineForm, mul_comm]
end DirichletTransform
