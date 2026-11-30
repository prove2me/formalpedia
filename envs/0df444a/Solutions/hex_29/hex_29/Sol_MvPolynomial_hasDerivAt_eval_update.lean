-- Prove2me | solution 1 for MvPolynomial.hasDerivAt_eval_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:38.282565+00:00
-- url     : https://prove2.me/submissions/216132a8-a487-447e-a28b-323c0c2fd6a4

module
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_21.hex_c6.Def_SeveralComplexVariables_PolynomialDerivatives
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
open scoped Classical
public section
noncomputable section
open MvPolynomial
variable {ι : Type*}
namespace MvPolynomial
theorem _root_.solution (p : MvPolynomial ι ℂ) (z : ι → ℂ) (i : ι) (x : ℂ) :
    HasDerivAt (fun w => p.eval (Function.update z i w))
      ((pderiv i p).eval (Function.update z i x)) x := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const x c
  | add p q hp hq => simpa using! hp.add hq
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simpa [pderiv_mul, mul_comm, add_comm] using! hp.mul (hasDerivAt_id x)
    · simpa [pderiv_mul, h, Ne.symm h, mul_comm] using! hp.mul (hasDerivAt_const x (z j))
end MvPolynomial
