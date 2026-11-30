-- Prove2me | solution 1 for BN.det_add_diagonal_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:24:22.885259+00:00
-- url     : https://prove2.me/submissions/6e66f71a-6816-413e-85d3-dfbf3f6d8a2d

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (d : n → ℝ) :
    (A + diagonal d).det =
      ∑ S : Finset n,
        (∏ i ∈ Sᶜ, d i) *
          (A.submatrix (Subtype.val : {x // x ∈ S} → n)
            (Subtype.val : {x // x ∈ S} → n)).det := by
  let D := detRowAlternating (R := ℝ) (n := n)
  have hdet : (A + diagonal d).det = D (fun i ↦ A i + (diagonal d) i) := rfl
  have hadd : (fun i ↦ A i + (diagonal d) i) =
      (fun i ↦ A i) + fun i ↦ (diagonal d) i := rfl
  rw [hdet, hadd, D.map_add_univ]
  refine Fintype.sum_congr _ _ fun S ↦ ?_
  have hscale :
      S.piecewise (A : n → n → ℝ) (diagonal d) =
        fun i ↦ (if i ∈ S then (1 : ℝ) else d i) •
          S.piecewise (A : n → n → ℝ) (1 : Matrix n n ℝ) i := by
    ext i j
    by_cases hi : i ∈ S
    · simp [Finset.piecewise, hi]
    · simp [Finset.piecewise, hi, diagonal, Matrix.one_apply, smul_eq_mul, mul_ite]
  rw [hscale, D.map_smul_univ, smul_eq_mul]
  have hc : (∏ i : n, if i ∈ S then (1 : ℝ) else d i) = ∏ i ∈ Sᶜ, d i := by
    rw [prod_ite, filter_univ_mem]
    have hSc : univ.filter (fun i : n ↦ i ∉ S) = Sᶜ := by
      ext i
      simp
    rw [hSc, prod_const_one, one_mul]
  rw [hc]
  congr 1
  have hpw :
      S.piecewise (A : n → n → ℝ) (1 : Matrix n n ℝ) =
        of (S.piecewise A.row (1 : Matrix n n ℝ).row) := by
    ext i j
    rfl
  rw [hpw]
  exact det_piecewise_one_eq_submatrix_det A S
end BN
