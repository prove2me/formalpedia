-- Prove2me | solution 1 for BN.one_add_configFE_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:32:04.674356+00:00
-- url     : https://prove2.me/submissions/cc0698ce-a860-46e1-82a3-671e3a635ab4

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
import Theorems.hex_5e.hex_2a.Thm_BN_configFE_none
import Theorems.hex_04.hex_c6.Thm_BN_configFE_some
import Theorems.hex_4e.hex_eb.Thm_BN_Vvec_eq_e0_add_sum
import Theorems.hex_8b.hex_66.Thm_BN_configInvFE_none
import Theorems.hex_fd.hex_2b.Thm_BN_configInvFE_some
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
import Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x =
      𝒦Mat t (configQ s t ρ x) (configγ s t ρ x) := by
  have hmul :
      (configFE s t ρ x)ᵀ * (configLEE s t ρ x)⁻¹ * configFE s t ρ x =
        (configFE s t ρ x)ᵀ * configInvFE s t ρ x := by
    simp [configInvFE, Matrix.mul_assoc]
  rw [hmul]
  ext c d
  have hentry :
      ((configFE s t ρ x)ᵀ * configInvFE s t ρ x) c d =
        configFE s t ρ x none c * configInvFE s t ρ x none d +
          ∑ i, configFE s t ρ x (some i) c * configInvFE s t ρ x (some i) d := by
    simp only [mul_apply, transpose_apply]
    rw [Fintype.sum_option]
  rw [Matrix.add_apply, one_apply, hentry]
  simp only [configFE_none, configInvFE_none s t ρ x hs hρ hγ, configFE_some,
    configInvFE_some s t ρ x hs hρ hγ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hV : e (0 : Fin 3) c + ∑ i, configQ s t ρ x i * v (t i) c =
      Vvec t (configQ s t ρ x) c := by
    simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrArg (fun f => f c) (Vvec_eq_e0_add_sum t (configQ s t ρ x)).symm
  have hsum :
      ∑ i, s i * v (t i) c *
          ((configD t ρ x i)⁻¹ *
            (v (t i) d + (configγ s t ρ x)⁻¹ * Vvec t (configQ s t ρ x) d)) =
        ∑ i, configQ s t ρ x i * v (t i) c * v (t i) d +
          (configγ s t ρ x)⁻¹ * (∑ i, configQ s t ρ x i * v (t i) c) *
            Vvec t (configQ s t ρ x) d := by
    simp only [mul_add, sum_add_distrib, configQ, div_eq_mul_inv]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Fintype.sum_congr _ _ fun i => ?_
      ring
    · simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  rw [hsum]
  have he0 :
      e (0 : Fin 3) c * ((configγ s t ρ x)⁻¹ * Vvec t (configQ s t ρ x) d) +
          ((configγ s t ρ x)⁻¹ * ∑ i, configQ s t ρ x i * v (t i) c) *
            Vvec t (configQ s t ρ x) d =
        (configγ s t ρ x)⁻¹ * Vvec t (configQ s t ρ x) c *
          Vvec t (configQ s t ρ x) d := by
    linear_combination
      (configγ s t ρ x)⁻¹ * Vvec t (configQ s t ρ x) d * hV
  simp only [𝒦Mat, 𝒜_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, div_eq_inv_mul]
  linear_combination he0
end BN
