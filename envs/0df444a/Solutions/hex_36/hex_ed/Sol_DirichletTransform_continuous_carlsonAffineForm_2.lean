-- Prove2me | solution 2 for DirichletTransform.continuous_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:52.530147+00:00
-- url     : https://prove2.me/submissions/99927426-7c9b-441a-ab95-e6f59d03e44e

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
theorem solution (z : ι → ℂ) :
    Continuous (carlsonAffineForm z) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold carlsonAffineForm; first | fun_prop | continuity | measurability | simp_all | aesop)
