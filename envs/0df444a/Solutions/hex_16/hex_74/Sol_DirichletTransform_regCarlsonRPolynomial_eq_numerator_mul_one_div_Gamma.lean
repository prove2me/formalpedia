-- Prove2me | solution 1 for DirichletTransform.regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:08:09.596087+00:00
-- url     : https://prove2.me/submissions/99bcc3af-6c08-47d7-86a3-ada397f88b0a

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
public import Theorems.hex_c7.hex_e1.Thm_DirichletTransform_regCarlsonRPolynomial_eq_pochhammer_sum

set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (n : ℕ) (b z : ι → ℂ) :
    regCarlsonRPolynomial n b z =
      carlsonRPolynomialNumerator n b z * (Gamma ((∑ i, b i) + n))⁻¹ := by
  rw [regCarlsonRPolynomial_eq_pochhammer_sum]
  unfold carlsonRPolynomialNumerator
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hmdeg : m.sum (fun _ e ↦ e) = n := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm)
      (coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne n z m hne)
  have hsum : ∑ i, (b i + m i : ℂ) = (∑ i, b i) + n := by
    rw [Finset.sum_add_distrib]
    congr 1
    have hmfun : ∑ i, m i = n := by
      rw [← m.sum_fintype (fun _ e ↦ e) (fun _ ↦ rfl)]
      exact hmdeg
    exact_mod_cast hmfun
  rw [hsum]
  ring
end DirichletTransform
