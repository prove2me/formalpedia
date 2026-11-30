-- Prove2me | solution 1 for DirichletTransform.regCarlsonDirichletAverage_finsetSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:54:18.054694+00:00
-- url     : https://prove2.me/submissions/0c1174c8-a4e5-4234-b7ef-07a6d73ace14

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {κ : Type*} {s : Finset κ}
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (f : κ → ℂ → ℂ)
    (hf : ∀ k ∈ s, ContinuousOn (fun u : ι → ℝ => f k (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regCarlsonDirichletAverage b z (fun w => ∑ k ∈ s, f k w) =
      ∑ k ∈ s, regCarlsonDirichletAverage b z (f k) := by
  unfold regCarlsonDirichletAverage regDirichletIntegral
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum]
  intro k hk
  exact integrableOn_regDirichletDensity_mul b hb (hf k hk)
end DirichletTransform
