-- Prove2me | solution 1 for NRR.FiniteMultivariateGenericPerturbation.exists_small_positive_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:21.20313+00:00
-- url     : https://prove2.me/submissions/72a1e079-9278-4892-982d-62ab0cbb1f0a

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Theorems.hex_48.hex_71.Thm_NRR_FiniteMultivariateGenericPerturbation_exists_common_eval_ne_zero
import Theorems.hex_fe.hex_e8.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_linePolynomial
import Theorems.hex_e1.hex_58.Thm_NRR_FiniteMultivariateGenericPerturbation_eval_one_linePolynomial
import Theorems.hex_c2.hex_68.Thm_NRR_FiniteMultivariateGenericPerturbation_linePolynomial_ne_zero_of_target
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
import Theorems.hex_bf.hex_a4.Thm_NRR_FiniteGenericPerturbation_exists_small_positive_avoiding
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath


attribute [local simp] NRR.FiniteMultivariateGenericPerturbation.eval_one_linePolynomial

set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]
namespace NRR.FiniteMultivariateGenericPerturbation
theorem _root_.solution
    (P : I → MvPolynomial J Real) (hP : ∀ i, P i ≠ 0)
    (a : J → Real) {eps : Real} (heps : 0 < eps) :
    ∃ (b : J → Real) (t : Real),
      0 < t ∧ t < eps ∧
        ∀ i, MvPolynomial.eval (fun j => a j + t * (b j - a j)) (P i) ≠ 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_common_eval_ne_zero P hP
  let Q : I → Real[X] := fun i => linePolynomial a b (P i)
  have hQ : ∀ i, Q i ≠ 0 :=
    fun i => linePolynomial_ne_zero_of_target a b (P i) (hb i)
  obtain ⟨t, ht0, hteps, ht⟩ :=
    FiniteGenericPerturbation.exists_small_positive_avoiding Q hQ heps
  refine ⟨b, t, ht0, hteps, ?_⟩
  intro i
  simpa [Q, eval_linePolynomial] using ht i
end NRR.FiniteMultivariateGenericPerturbation
