-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_carlsonCauchyKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:55.972251+00:00
-- url     : https://prove2.me/submissions/57c2c2b3-f6a8-4bfb-9ce9-d93af56135b5

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Theorems.hex_35.hex_82.Thm_DirichletTransform_sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (z : ι → ℂ)
    {u : ι → ℝ} (hu : u ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    AnalyticOnNhd ℂ (carlsonCauchyKernel n z u)
      ((convexHull ℝ (Set.range z))ᶜ) := by
  intro s hs
  unfold carlsonCauchyKernel
  exact (analyticAt_id.sub analyticAt_const).zpow
    (sub_carlsonAffineForm_ne_zero_of_mem_compl_convexHull z hu hs)
end DirichletTransform
