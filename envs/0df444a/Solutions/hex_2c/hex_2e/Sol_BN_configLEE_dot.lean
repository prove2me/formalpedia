-- Prove2me | solution 1 for BN.configLEE_dot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:05:50.121319+00:00
-- url     : https://prove2.me/submissions/d1a1754a-1aac-44ed-b3be-00ca882a2ebd

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_3c.hex_de.Thm_BN_configLEE_mulVec_none
import Theorems.hex_ed.hex_2f.Thm_BN_configLEE_mulVec_some
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero


attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ

set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (v : Option (Fin k) → ℝ) :
    v ⬝ᵥ configLEE s t ρ x *ᵥ v =
      configσ s * v none ^ 2 - 2 * v none * ∑ i, s i * v (some i) +
        ∑ i, s i * configD t ρ x i * v (some i) ^ 2 := by
  simp only [dotProduct]
  rw [Fintype.sum_option, configLEE_mulVec_none]
  simp only [configLEE_mulVec_some]
  calc
    v none * (configσ s * v none - ∑ i, s i * v (some i)) +
        ∑ i, v (some i) * (-s i * v none + s i * configD t ρ x i * v (some i))
      = configσ s * v none ^ 2 - v none * ∑ i, s i * v (some i) +
          ∑ i, (-(s i * v none * v (some i)) +
            s i * configD t ρ x i * v (some i) ^ 2) := by
          simp [mul_sub, mul_add, sum_add_distrib, pow_two, mul_assoc,
            mul_left_comm, mul_comm]
    _ = configσ s * v none ^ 2 - v none * ∑ i, s i * v (some i) -
          ∑ i, s i * v none * v (some i) +
            ∑ i, s i * configD t ρ x i * v (some i) ^ 2 := by
          simp [sum_add_distrib, sum_neg_distrib]
          abel
    _ = configσ s * v none ^ 2 - 2 * v none * ∑ i, s i * v (some i) +
          ∑ i, s i * configD t ρ x i * v (some i) ^ 2 := by
          have : ∑ i, s i * v none * v (some i) = v none * ∑ i, s i * v (some i) := by
            simp [Finset.mul_sum, mul_left_comm, mul_assoc]
          rw [this]
          ring
end BN
