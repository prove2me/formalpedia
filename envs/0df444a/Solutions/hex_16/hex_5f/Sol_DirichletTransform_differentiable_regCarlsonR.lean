-- Prove2me | solution 1 for DirichletTransform.differentiable_regCarlsonR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:10:44.056253+00:00
-- url     : https://prove2.me/submissions/796ebb4c-1be5-4f0c-8c8b-42fbba2552e0

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Theorems.hex_89.hex_36.Thm_DirichletTransform_differentiable_regDirichletMvPolynomialTransform


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ) :
    Differentiable ℂ (regCarlsonR n z) :=
  differentiable_regDirichletMvPolynomialTransform (carlsonPowerPolynomial n z)
end DirichletTransform
