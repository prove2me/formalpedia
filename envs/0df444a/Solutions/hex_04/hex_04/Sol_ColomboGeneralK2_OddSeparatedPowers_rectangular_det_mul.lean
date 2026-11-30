-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:16.085363+00:00
-- url     : https://prove2.me/submissions/3966d432-c064-4a34-962d-fd50757ab06c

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
import Theorems.hex_67.hex_c2.Thm_ColomboGeneralK2_OddSeparatedPowers_rectangular_det_mul_aux
import Theorems.hex_26.hex_e4.Thm_ColomboGeneralK2_OddSeparatedPowers_cauchyBinet_fixed_embedding

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    (A * B).det = ∑ e : Fin m ↪o Fin n,
      (A.submatrix id e).det * (B.submatrix e id).det := by
  calc
    (A * B).det = ∑ p : Fin m → Fin n, ∑ σ : Equiv.Perm (Fin m),
        Equiv.Perm.sign σ * ∏ i, A (σ i) (p i) * B (p i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = ∑ p : Fin m → Fin n with Function.Injective p,
        ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ *
          ∏ i, A (σ i) (p i) * B (p i) i := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpinj ↦ ?_).symm
      apply rectangular_det_mul_aux A B
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hpinj
    _ = ∑ p : {p : Fin m → Fin n // Function.Injective p},
        ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ *
          ∏ i, A (σ i) ((p : Fin m → Fin n) i) *
            B ((p : Fin m → Fin n) i) i := by
      apply Finset.sum_subtype
      intro p
      simp
    _ = ∑ p : (Fin m ↪o Fin n) × Equiv.Perm (Fin m),
        ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ *
          ∏ i, A (σ i) (p.1 (p.2 i)) * B (p.1 (p.2 i)) i := by
      symm
      apply Fintype.sum_equiv (injectionEquivSortedPerm m n).symm
      intro p
      rfl
    _ = ∑ e : Fin m ↪o Fin n,
        (A.submatrix id e).det * (B.submatrix e id).det := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro e he
      exact cauchyBinet_fixed_embedding A B e
end ColomboGeneralK2.OddSeparatedPowers
