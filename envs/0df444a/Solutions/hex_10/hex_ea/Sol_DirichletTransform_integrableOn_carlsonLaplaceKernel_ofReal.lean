-- Prove2me | solution 1 for DirichletTransform.integrableOn_carlsonLaplaceKernel_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:08:34.137748+00:00
-- url     : https://prove2.me/submissions/ce7f2f94-7b56-4418-af4f-59f7602e5feb

module
public import Definitions.hex_90.hex_43.Def_Carlson_R_Basic
public import Definitions.hex_3e.hex_4b.Def_Carlson_S
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Convex.PathConnected
public import Definitions.hex_83.hex_9b.Def_Carlson_R_Laplace
public import Theorems.hex_ba.hex_32.Thm_DirichletTransform_integral_carlsonLaplaceKernel_ofReal

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution {a : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hr : 0 < r) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (a - 1) * exp (-(r * y))) (Set.Ioi 0) := by
  have hval := integral_carlsonLaplaceKernel_ofReal (a := a) (r := r) ha hr
  by_contra h
  have hz : (∫ y : ℝ in Set.Ioi 0, (y : ℂ) ^ (a - 1) * exp (-(r * y))) = 0 :=
    integral_undef h
  have hne : (1 / r : ℂ) ^ a * Gamma a ≠ 0 := by
    refine mul_ne_zero ?_ (Gamma_ne_zero_of_re_pos ha)
    exact cpow_ne_zero_iff.mpr (Or.inl (one_div_ne_zero (ofReal_ne_zero.mpr hr.ne')))
  exact hne (hval ▸ hz)
end DirichletTransform
