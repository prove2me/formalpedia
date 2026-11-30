-- Prove2me | solution 1 for DirichletTransform.carlsonAffineForm_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:05.773823+00:00
-- url     : https://prove2.me/submissions/a9753867-4d57-449f-bfcf-11afb39c8156

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_f5.hex_a4.Def_Dirichlet_Average_Kernel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Complex.Convex
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι)
    (a t : ℂ) (z : ι → ℂ) :
    carlsonAffineForm (fun i ↦ a * z i + t) u = a * carlsonAffineForm z u + t := by
  have hsum : ∑ i, (u i : ℂ) = 1 := by exact_mod_cast hu.2
  unfold carlsonAffineForm
  calc
    ∑ i, (u i : ℂ) * (a * z i + t) =
        ∑ i, (a * ((u i : ℂ) * z i) + (u i : ℂ) * t) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = a * ∑ i, (u i : ℂ) * z i + (∑ i, (u i : ℂ)) * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = a * ∑ i, (u i : ℂ) * z i + t := by rw [hsum, one_mul]
end DirichletTransform
