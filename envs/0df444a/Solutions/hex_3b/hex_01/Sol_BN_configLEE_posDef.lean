-- Prove2me | solution 1 for BN.configLEE_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:19:19.149995+00:00
-- url     : https://prove2.me/submissions/58deeef3-5fd2-4a98-a0b2-875e1acfdddc

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_0c.hex_7f.Thm_P2M_BN_config__eq_sum_b7d7c419412f
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_07.hex_93.Thm_BN_configLEE_quad
import Theorems.hex_5c.hex_51.Thm_BN_configLEE_isHermitian
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_ac.hex_de.Thm_BN_configH_nonneg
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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    (configLEE s t ρ x).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (configLEE_isHermitian s t ρ x) fun v hv => ?_
  have hstar : star v = v := funext fun _ => star_trivial _
  rw [hstar, configLEE_quad]
  have h1nn : 0 ≤ ∑ i, s i * (v none - v (some i)) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hs i).le (sq_nonneg _)
  have h2nn : 0 ≤ ∑ i, s i * configH t ρ x i * v (some i) ^ 2 :=
    sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (hs i).le (configH_nonneg t hρ x i)) (sq_nonneg _)
  refine lt_of_le_of_ne (add_nonneg h1nn h2nn) fun hz => ?_
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg h1nn h2nn).1 hz.symm
  have hconst : ∀ i, v (some i) = v none := by
    intro i
    have : s i * (v none - v (some i)) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hs i).le (sq_nonneg _)).1 h1 _ (mem_univ _)
    exact (eq_of_sub_eq_zero (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp this).resolve_left (hs i).ne'))).symm
  have hv0sq : ∑ i, s i * configH t ρ x i * v none ^ 2 = 0 := by
    simpa [hconst] using h2
  rcases eq_or_ne (v none) 0 with hv0 | hvn
  · have : v = 0 := by
      ext a
      cases a with
      | none => exact hv0
      | some i => simpa [hv0] using hconst i
    exact hv this
  · have hH0 : ∑ i, s i * configH t ρ x i = 0 := by
      have : (∑ i, s i * configH t ρ x i) * v none ^ 2 = 0 := by
        rw [Finset.sum_mul]
        simpa [mul_assoc] using hv0sq
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hvn)
    have hγ0 : configγ s t ρ x = 0 := by
      rw [configγ_eq_sum s t hρ x]
      refine Fintype.sum_eq_zero _ fun i => ?_
      have hterm : s i * configH t ρ x i = 0 :=
        (sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hs i).le (configH_nonneg t hρ x i)).1 hH0 _ (mem_univ _)
      simp [hterm]
    exact (ne_of_gt hγ) hγ0
end BN
