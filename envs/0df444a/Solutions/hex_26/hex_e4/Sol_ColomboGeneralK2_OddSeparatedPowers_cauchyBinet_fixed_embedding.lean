-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.cauchyBinet_fixed_embedding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:40.066143+00:00
-- url     : https://prove2.me/submissions/5e1277cf-ccd7-4f48-8c23-4b5aece8cccd

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m n : Nat}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (e : Fin m ↪o Fin n) :
    (∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
      Equiv.Perm.sign σ * ∏ i, A (σ i) (e (τ i)) * B (e (τ i)) i) =
      (A.submatrix id e).det * (B.submatrix e id).det := by
  calc
    _ = ∑ τ : Equiv.Perm (Fin m),
        (∏ i, B (e (τ i)) i) *
          (A.submatrix id (fun i ↦ e (τ i))).det := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [Matrix.det_apply']
      simp only [Matrix.submatrix_apply, id_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      rw [Finset.prod_mul_distrib]
      ring
    _ = ∑ τ : Equiv.Perm (Fin m),
        (∏ i, B (e (τ i)) i) *
          (Equiv.Perm.sign τ * (A.submatrix id e).det) := by
      apply Finset.sum_congr rfl
      intro τ hτ
      rw [← Matrix.det_permute' τ (A.submatrix id e)]
      rfl
    _ = (A.submatrix id e).det *
        (∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ *
          ∏ i, B (e (τ i)) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro τ hτ
      ring
    _ = (A.submatrix id e).det * (B.submatrix e id).det := by
      congr 1
      rw [Matrix.det_apply']
      simp
end ColomboGeneralK2.OddSeparatedPowers
