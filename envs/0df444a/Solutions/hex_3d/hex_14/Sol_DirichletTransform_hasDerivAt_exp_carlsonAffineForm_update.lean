-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_exp_carlsonAffineForm_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:48.258132+00:00
-- url     : https://prove2.me/submissions/9013a682-c576-4a4b-869d-08d25f5060ba

module
public import Definitions.hex_3a.hex_81.Def_Dirichlet_Average_Associated_Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Theorems.hex_c3.hex_52.Thm_DirichletTransform_HasDerivAt_comp_carlsonAffineForm_update


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (z : ι → ℂ) (u : ι → ℝ) (i : ι) :
    HasDerivAt (fun w ↦ exp (carlsonAffineForm (Function.update z i w) u))
      ((u i : ℂ) * exp (carlsonAffineForm z u)) (z i) := by
  exact HasDerivAt.comp_carlsonAffineForm_update i
    (Complex.hasDerivAt_exp (carlsonAffineForm z u))
end DirichletTransform
