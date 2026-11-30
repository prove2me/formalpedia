-- Prove2me | solution 1 for BN.W_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:08:03.62926+00:00
-- url     : https://prove2.me/submissions/d5011217-1726-456c-a4b7-156d4ea338ec

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_17.hex_8a.Thm_BN_D_inv
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_15.hex_b8.Thm_BN_fKernel_eq_trunc
import Theorems.hex_36.hex_43.Thm_BN_Dinv_mulVec_v
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero


attribute [local simp] BN.cVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (x : ℝ) (i j : Fin k) :
    W t x i j = 1 + 2 * t i * t j + fKernel x (t i) * t j ^ 2 := by
  unfold W
  rw [D_inv, Dinv_mulVec_v]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [dotProduct, Fin.sum_univ_three, cVec_zero, cVec_one, cVec_two]
  simp [cons_val_zero, cons_val_one, cons_val_two, vecHead, vecTail]
  rw [fKernel_eq_trunc]
  ring_nf
  simp [hsq]
  ring
end BN
