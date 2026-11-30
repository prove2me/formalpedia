-- Prove2me | solution 2 for SoberonConvexBody.Tensors.QuantitativeFrame.normalize_near_unit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:55.398136+00:00
-- url     : https://prove2.me/submissions/d9e54631-0db3-4fff-ae88-31d7ebcec818

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Theorems.hex_99.hex_f9.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_normalize_norm
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
namespace SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v u : E4) (a : Real)
    (hu : norm u = 1) (hclose : norm (v-u) ≤ a) (ha : a < 1) :
    norm (normalize v) = 1 ∧ norm (normalize v-u) ≤ 2*a := by
  have hv : v ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, hu] at hclose
    linarith
  have hunit := normalize_norm v hv
  have hrec : norm v • normalize v = v := by
    simp [normalize, smul_smul, norm_ne_zero_iff.mpr hv]
  have heq : normalize v - v = (1-norm v) • normalize v := by
    rw [sub_smul, one_smul, hrec]
  have hn : norm (normalize v - v) ≤ a := by
    rw [heq, norm_smul, Real.norm_eq_abs, hunit, mul_one]
    have h := abs_norm_sub_norm_le v u
    rw [hu, abs_sub_comm] at h
    exact h.trans hclose
  refine ⟨hunit, ?_⟩
  have : normalize v - u = (normalize v - v) + (v - u) := by abel
  rw [this]
  exact (norm_add_le _ _).trans (by linarith)
end SoberonConvexBody.Tensors.QuantitativeFrame
