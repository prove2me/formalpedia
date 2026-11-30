-- Prove2me | solution 1 for DirichletTransform.regCarlsonResolvent_eq_regDirichletIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:40:44.59819+00:00
-- url     : https://prove2.me/submissions/ab6f9348-0830-4d0e-a20a-c2a87734a09f

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy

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
    (n : ℕ) (b z : ι → ℂ) (s : ℂ) :
    regCarlsonResolvent n b z s =
      regDirichletIntegral b (fun u ↦ carlsonCauchyKernel n z u s) := by
  rfl
end DirichletTransform
