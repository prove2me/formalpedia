-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.shiftedLeft_minor_signed_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:49.305309+00:00
-- url     : https://prove2.me/submissions/d35f0112-40db-4681-b255-6eef5a606fd0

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
import Theorems.hex_a7.hex_21.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {c : ℝ} {y : Fin m → ℝ}
    (hy : StrictMono y) (hypos : ∀ i, 0 < c - y i) (e : Fin m ↪o Fin (r + 1)) :
    0 < ((Fin.revPerm (n := m)).sign : ℝ) *
      ((shiftedLeft m r c y).submatrix id e).det := by
  let x : Fin m → ℝ := fun i ↦ c - y i
  let xr : Fin m → ℝ := fun i ↦ x i.rev
  let ex : Fin m → Nat := fun k ↦ (e k : Nat)
  have hxrpos : ∀ i, 0 < xr i := fun i ↦ hypos i.rev
  have hxr : StrictMono xr := by
    intro i j hij
    have hrev : j.rev < i.rev := by
      rw [Fin.rev_lt_rev]
      exact hij
    dsimp [xr, x]
    linarith [hy hrev]
  have hex : StrictMono ex := by
    intro i j hij
    exact e.strictMono hij
  have hG : 0 < (generalizedVandermonde m xr ex).det :=
    generalizedVandermonde_det_pos hxrpos hxr hex
  let coeff : Fin m → ℝ := fun k ↦ r.choose (e k : Nat)
  have hcoeff : ∀ k, 0 < coeff k := by
    intro k
    change 0 < (r.choose (e k : Nat) : ℝ)
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (e k).isLt)
  have hcoeffprod : 0 < ∏ k, coeff k :=
    Finset.prod_pos fun k hk ↦ hcoeff k
  let L : Matrix (Fin m) (Fin m) ℝ := (shiftedLeft m r c y).submatrix id e
  have hmatrix : L.submatrix Fin.revPerm id =
      Matrix.of fun i k ↦ coeff k * generalizedVandermonde m xr ex i k := by
    ext i k
    rfl
  have hdet : (L.submatrix Fin.revPerm id).det =
      (∏ k, coeff k) * (generalizedVandermonde m xr ex).det := by
    rw [hmatrix, Matrix.det_mul_row]
  have hprod : 0 < (∏ k, coeff k) * (generalizedVandermonde m xr ex).det :=
    mul_pos hcoeffprod hG
  rw [← hdet, Matrix.det_permute] at hprod
  exact hprod
end ColomboGeneralK2.OddSeparatedPowers
