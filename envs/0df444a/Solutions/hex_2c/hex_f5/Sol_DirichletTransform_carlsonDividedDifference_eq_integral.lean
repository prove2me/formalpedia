-- Prove2me | solution 1 for DirichletTransform.carlsonDividedDifference_eq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:29:04.272147+00:00
-- url     : https://prove2.me/submissions/69d69cec-fcc3-4e11-8a84-fd85bd99382b

module
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_c7.hex_7b.Def_Dirichlet_Average_Real
public import Definitions.hex_6c.hex_e8.Def_StdSimplexMeasure_SimplexFTC
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Theorems.hex_a0.hex_50.Thm_DirichletTransform_carlsonUnweightedAverage_eq_factorial_integral
public import Theorems.hex_4f.hex_fb.Thm_MeasureTheory_integral_stdSimplex_fin


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : Fin (n + 1) → ℂ) (f : ℂ → ℂ) :
    carlsonDividedDifference n f z =
      ∫ v in posSimplexFin n 1, iteratedDeriv n f (carlsonAffineForm z (finSimplexPoint v)) := by
  rw [carlsonDividedDifference, carlsonUnweightedAverage_eq_factorial_integral]
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]
  exact integral_stdSimplex_fin _
end DirichletTransform
