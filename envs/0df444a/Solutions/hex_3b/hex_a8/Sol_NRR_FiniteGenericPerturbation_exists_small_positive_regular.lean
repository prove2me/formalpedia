-- Prove2me | solution 1 for NRR.FiniteGenericPerturbation.exists_small_positive_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:18.638628+00:00
-- url     : https://prove2.me/submissions/9167b1c6-0312-40f2-8949-6e269f0fe705

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Theorems.hex_65.hex_5e.Thm_NRR_FiniteGenericPerturbation_eval_determinantPath
import Theorems.hex_34.hex_3e.Thm_NRR_FiniteGenericPerturbation_eval_one_determinantPath
import Theorems.hex_e4.hex_b7.Thm_NRR_FiniteGenericPerturbation_determinantPath_ne_zero_of_target
import Theorems.hex_bf.hex_a4.Thm_NRR_FiniteGenericPerturbation_exists_small_positive_avoiding
attribute [local simp] NRR.FiniteGenericPerturbation.eval_one_determinantPath

set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]
namespace NRR.FiniteGenericPerturbation
theorem _root_.solution
    [Fintype I]
    (A B : I → Matrix n n Real)
    (hB : ∀ i, Matrix.det (B i) ≠ 0)
    {eps : Real} (heps : 0 < eps) :
    ∃ t : Real, 0 < t ∧ t < eps ∧
      ∀ i, Matrix.det ((1 - t) • A i + t • B i) ≠ 0 := by
  let P : I → Real[X] := fun i => determinantPath (A i) (B i)
  have hP : ∀ i, P i ≠ 0 := fun i => determinantPath_ne_zero_of_target _ _ (hB i)
  obtain ⟨t, ht0, hteps, ht⟩ := exists_small_positive_avoiding P hP heps
  refine ⟨t, ht0, hteps, ?_⟩
  intro i
  simpa [P, eval_determinantPath] using ht i
end NRR.FiniteGenericPerturbation
