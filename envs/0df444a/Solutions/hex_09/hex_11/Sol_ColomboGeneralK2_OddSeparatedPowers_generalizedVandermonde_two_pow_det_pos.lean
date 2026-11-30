-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_two_pow_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:25.30336+00:00
-- url     : https://prove2.me/submissions/24d6890d-248c-41cc-b1c7-1fe5ea7739a8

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
theorem _root_.solution {m : Nat} {e : Fin m → Nat}
    (he : StrictMono e) :
    0 < (generalizedVandermonde m (fun i ↦ (2 : ℝ) ^ (i : Nat)) e).det := by
  have hmatrix : generalizedVandermonde m (fun i ↦ (2 : ℝ) ^ (i : Nat)) e =
      (Matrix.vandermonde fun j ↦ (2 : ℝ) ^ e j)ᵀ := by
    ext i j
    change ((2 : ℝ) ^ (i : Nat)) ^ e j = ((2 : ℝ) ^ e j) ^ (i : Nat)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hmatrix, Matrix.det_transpose, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  rw [sub_pos]
  exact pow_lt_pow_right₀ (by norm_num) (he (Finset.mem_Ioi.mp hj))
end ColomboGeneralK2.OddSeparatedPowers
