-- Prove2me | solution 1 for DirichletTransform.continuousOn_carlsonLKernel_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:36.898333+00:00
-- url     : https://prove2.me/submissions/768c5548-368f-4871-bf05-54442f6b13a1

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_54.hex_82.Thm_DirichletTransform_carlsonAffineForm_mem_slitPlane
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm


set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    ContinuousOn (fun u => carlsonLKernel t (carlsonAffineForm z u))
      (Convexity.StdSimplex.coordinateSet ℝ ι) :=
  (analyticOnNhd_carlsonLKernel t).continuousOn.comp
    (continuous_carlsonAffineForm z).continuousOn
    (fun _ hu => carlsonAffineForm_mem_slitPlane hz hu)
end DirichletTransform
