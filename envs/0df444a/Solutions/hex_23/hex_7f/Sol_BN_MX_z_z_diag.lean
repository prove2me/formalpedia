-- Prove2me | solution 1 for BN.MX_z_z_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:10:43.899921+00:00
-- url     : https://prove2.me/submissions/99ae4152-a833-43ec-a528-32564be469e9

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_cb.hex_69.Thm_BN_idxZ0_lt_idxZ
import Theorems.hex_bd.hex_d5.Thm_BN_idxZ_lt_idxY
import Theorems.hex_e9.hex_4d.Thm_BN_sum_configIdx
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_bb.hex_70.Thm_BN_Xconfig_z0_z
import Theorems.hex_e4.hex_aa.Thm_BN_Xconfig_z_z
import Theorems.hex_8f.hex_42.Thm_BN_Xconfig_z_y
import Theorems.hex_d9.hex_33.Thm_BN_M_diag
import Theorems.hex_5a.hex_d5.Thm_BN_Xconfig_z0_z_neg
import Theorems.hex_02.hex_67.Thm_BN_Xconfig_z_z_pos
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply


attribute [local simp] BN.z0_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.zVec_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.yVec_one

set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (i : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ i) =
      s i * s i * (1 + t i * t i) ^ 2 + s i * configD t ρ x i := by
  rw [M_diag, Xconfig_z_z]
  have hXii :
      (Real.sqrt (s i) * Real.sqrt (s i) * (1 + t i * t i)) ^ 2 =
        s i * s i * (1 + t i * t i) ^ 2 := by
    rw [Real.mul_self_sqrt (hs i).le, mul_pow, pow_two]
  rw [hXii]
  have hlow :
      ∑ β : ConfigIdx k p,
        (if β < idxZ i ∧ Xconfig s t ρ x β (idxZ i) < 0 then
          Xconfig s t ρ x β (idxZ i) ^ 2 else 0) =
        s i := by
    rw [sum_configIdx]
    have hz0 :
        (if (idxZ0 : ConfigIdx k p) < idxZ (p := p) i ∧
            Xconfig s t ρ x idxZ0 (idxZ (p := p) i) < 0 then
          Xconfig s t ρ x idxZ0 (idxZ (p := p) i) ^ 2 else 0) = s i := by
      have hlt' : (idxZ0 : ConfigIdx k p) < idxZ (p := p) i :=
        idxZ0_lt_idxZ (p := p) i
      have hneg : Xconfig s t ρ x idxZ0 (idxZ (p := p) i) < 0 :=
        Xconfig_z0_z_neg s t ρ x hs i
      rw [if_pos (And.intro hlt' hneg), Xconfig_z0_z, neg_sq, Real.sq_sqrt (hs i).le]
    have hz : ∑ h : Fin k,
        (if idxZ (p := p) h < idxZ (p := p) i ∧
            Xconfig s t ρ x (idxZ (p := p) h) (idxZ (p := p) i) < 0 then
          Xconfig s t ρ x (idxZ (p := p) h) (idxZ (p := p) i) ^ 2 else 0) = 0 := by
      refine Fintype.sum_eq_zero _ fun h => ?_
      simp [not_lt.mpr (Xconfig_z_z_pos s t ρ x hs ht h i).le]
    have hy : ∑ j : Fin p,
        (if idxY (k := k) j < idxZ (p := p) i ∧
            Xconfig s t ρ x (idxY (k := k) j) (idxZ (p := p) i) < 0 then
          Xconfig s t ρ x (idxY (k := k) j) (idxZ (p := p) i) ^ 2 else 0) = 0 := by
      refine Fintype.sum_eq_zero _ fun j => ?_
      simp [not_lt.mpr (idxZ_lt_idxY (p := p) i j).le]
    rw [hz0, hz, hy]
    ring
  have hup :
      ∑ γ : ConfigIdx k p,
        (if idxZ i < γ ∧ Xconfig s t ρ x (idxZ i) γ < 0 then
          Xconfig s t ρ x (idxZ i) γ ^ 2 else 0) =
        s i * configH t ρ x i := by
    rw [sum_configIdx]
    simp only [not_lt.mpr (idxZ0_lt_idxZ (p := p) i).le, false_and, ite_false, zero_add]
    have hz : ∑ h : Fin k,
        (if idxZ (p := p) i < idxZ (p := p) h ∧
            Xconfig s t ρ x (idxZ (p := p) i) (idxZ (p := p) h) < 0 then
          Xconfig s t ρ x (idxZ (p := p) i) (idxZ (p := p) h) ^ 2 else 0) = 0 := by
      refine Fintype.sum_eq_zero _ fun h => ?_
      simp [not_lt.mpr (Xconfig_z_z_pos s t ρ x hs ht i h).le]
    have hy : ∑ j : Fin p,
        (if idxZ (p := p) i < idxY (k := k) j ∧
            Xconfig s t ρ x (idxZ (p := p) i) (idxY (k := k) j) < 0 then
          Xconfig s t ρ x (idxZ (p := p) i) (idxY (k := k) j) ^ 2 else 0) =
        s i * configH t ρ x i := by
      simp only [idxZ_lt_idxY (p := p), true_and, Xconfig_z_y, configH, Finset.mul_sum]
      refine Fintype.sum_congr _ _ fun j => ?_
      have hc : 0 < Real.sqrt (s i) * Real.sqrt (ρ j) :=
        mul_pos (Real.sqrt_pos.mpr (hs i)) (Real.sqrt_pos.mpr (hρ j))
      by_cases htx : t i < x j
      · have hneg : Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) < 0 :=
          mul_neg_of_pos_of_neg hc (sub_neg.mpr htx)
        have hmax : max (x j - t i) 0 = x j - t i :=
          max_eq_left (sub_nonneg.mpr htx.le)
        simp [hneg, hmax, mul_pow, Real.sq_sqrt (hs i).le, Real.sq_sqrt (hρ j).le]
        have : t i - x j = -(x j - t i) := by ring
        rw [this, neg_sq]
        ring
      · have hnn : ¬ Real.sqrt (s i) * Real.sqrt (ρ j) * (t i - x j) < 0 :=
          not_lt.mpr (mul_nonneg hc.le (sub_nonneg.mpr (le_of_not_gt htx)))
        have hmax : max (x j - t i) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt htx))
        simp [hnn, hmax]
    rw [hz, hy, zero_add]
  rw [hlow, hup, configD]
  ring
end BN
