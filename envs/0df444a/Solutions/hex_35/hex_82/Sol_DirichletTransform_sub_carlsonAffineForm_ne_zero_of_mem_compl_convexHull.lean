-- Prove2me | solution 1 for DirichletTransform.sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:42:45.511142+00:00
-- url     : https://prove2.me/submissions/806540d5-3b60-4171-b6b6-9bcf8286977d

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Theorems.hex_bc.hex_c6.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (z : ι → ℂ) {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι)
    {s : ℂ} (hs : s ∈ (convexHull ℝ (Set.range z))ᶜ) :
    s - carlsonAffineForm z u ≠ 0 :=
  sub_carlsonAffineForm_ne_zero hs hu
end DirichletTransform
