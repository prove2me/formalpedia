-- Prove2me | solution 1 for SoberonConvexBody.Tensors.QuantitativeFrame.normalize_near_unit
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:35.060777+00:00
-- url     : https://prove2.me/submissions/78fa8546-e44b-4c8e-891b-a02bd908fece

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (v u : E4) (a : Real)
    (hu : norm u = 1) (hclose : norm (v-u) ≤ a) (ha : a < 1) :
    norm (normalize v) = 1 ∧ norm (normalize v-u) ≤ 2*a  := by
  have h1 : |norm v - 1| ≤ a := by
    rw [← hu]; exact (abs_norm_sub_norm_le v u).trans hclose
  have hv0 : 0 < norm v := by
    have := (abs_le.1 h1).1; linarith
  have hv : v ≠ 0 := norm_pos_iff.1 hv0
  unfold SoberonConvexBody.Tensors.QuantitativeFrame.normalize
  have hn : norm ((norm v)⁻¹ • v) = 1 := by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hv0.ne'
  refine ⟨hn, ?_⟩
  have h2 : norm ((norm v)⁻¹ • v - v) = |norm v - 1| := by
    have e : (norm v)⁻¹ • v - v = ((norm v)⁻¹ - 1) • v := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    conv_lhs => arg 2; rw [← abs_of_pos hv0]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ hv0.ne', one_mul, abs_sub_comm]
  calc norm ((norm v)⁻¹ • v - u) = norm (((norm v)⁻¹ • v - v) + (v - u)) := by congr 1; abel
    _ ≤ norm ((norm v)⁻¹ • v - v) + norm (v - u) := norm_add_le _ _
    _ ≤ a + a := by rw [h2]; exact add_le_add h1 hclose
    _ = 2 * a := by ring

