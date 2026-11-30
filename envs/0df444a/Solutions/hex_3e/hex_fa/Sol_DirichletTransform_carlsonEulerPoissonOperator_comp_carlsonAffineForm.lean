-- Prove2me | solution 1 for DirichletTransform.carlsonEulerPoissonOperator_comp_carlsonAffineForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:03.497976+00:00
-- url     : https://prove2.me/submissions/09a92cb2-255e-4e4d-b0a4-266a576e6e04

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Definitions.hex_f0.hex_e2.Def_Dirichlet_Average_DifferentialOperators
public import Theorems.hex_b1.hex_0d.Thm_DirichletTransform_carlsonPartialDeriv_comp_carlsonAffineForm
public import Theorems.hex_bf.hex_f8.Thm_DirichletTransform_carlsonPartialDeriv_carlsonPartialDeriv_comp_carlsonAffineForm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletTransform
open Complex
open scoped Classical
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (i j : ι) (b z : ι → ℂ) (u : ι → ℝ)
    {f f' : ℂ → ℂ} {f'' : ℂ} (hf : ∀ w, HasDerivAt f (f' w) w)
    (hf' : HasDerivAt f' f'' (carlsonAffineForm z u)) :
    carlsonEulerPoissonOperator i j b z
        (fun z ↦ f (carlsonAffineForm z u)) =
      (z i - z j) * ((u i : ℂ) * (u j : ℂ) * f'') +
        b i * ((u j : ℂ) * f' (carlsonAffineForm z u)) -
        b j * ((u i : ℂ) * f' (carlsonAffineForm z u)) := by
  rw [carlsonEulerPoissonOperator,
    carlsonPartialDeriv_carlsonPartialDeriv_comp_carlsonAffineForm i j hf hf',
    carlsonPartialDeriv_comp_carlsonAffineForm j (hf (carlsonAffineForm z u)),
    carlsonPartialDeriv_comp_carlsonAffineForm i (hf (carlsonAffineForm z u))]
end DirichletTransform
