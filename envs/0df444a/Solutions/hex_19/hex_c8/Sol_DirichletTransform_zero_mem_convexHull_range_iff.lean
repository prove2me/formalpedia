-- Prove2me | solution 1 for DirichletTransform.zero_mem_convexHull_range_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:18.695901+00:00
-- url     : https://prove2.me/submissions/5dd1ad2d-1051-4b16-aacf-0c7e55f06c67

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Definitions.hex_b5.hex_0e.Def_StdSimplexMeasure_Intrinsic
public import Mathlib.Analysis.Convex.Combination
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Theorems.hex_59.hex_75.Thm_DirichletTransform_mem_convexHull_range_iff_carlsonAffineForm

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) :
    (0 : ℂ) ∈ convexHull ℝ (Set.range z) ↔
      ∃ u : Convexity.StdSimplex ℝ ι, carlsonAffineForm z u.coordinates = 0 :=
  mem_convexHull_range_iff_carlsonAffineForm z 0
end DirichletTransform
