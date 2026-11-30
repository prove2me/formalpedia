-- Prove2me | solution 1 for BN.MX_z_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:18:11.964136+00:00
-- url     : https://prove2.me/submissions/46173c5f-27a2-4eab-8d10-201e7bdea974

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_f8.hex_ab.Thm_BN_MX_z_z_of_ne
import Theorems.hex_23.hex_7f.Thm_BN_MX_z_z_diag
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
    (i h : Fin k) :
    M (Xconfig s t ρ x) (idxZ i) (idxZ h) =
      s i * s h * (1 + t i * t h) ^ 2 +
        (if i = h then s i * configD t ρ x i else 0) := by
  rcases eq_or_ne i h with rfl | hih
  · simp [MX_z_z_diag s t ρ x hs ht hρ i]
  · simp [hih, MX_z_z_of_ne s t ρ x hs ht hih]
end BN
