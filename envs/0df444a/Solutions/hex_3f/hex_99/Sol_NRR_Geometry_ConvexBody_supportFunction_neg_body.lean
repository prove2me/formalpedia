-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_neg_body
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:57:47.772054+00:00
-- url     : https://prove2.me/submissions/f6565319-3baf-426a-bc34-97db79aca6e3

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction


attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) :
    supportFunction K.neg u = supportFunction K (-u) := by
  apply le_antisymm
  · apply K.neg.supportFunction_le
    intro y hy
    rw [mem_neg] at hy
    have : (inner ℝ y u : ℝ) = (inner ℝ (-y) (-u) : ℝ) := by
      rw [inner_neg_neg]
    rw [this]
    exact K.inner_le_supportFunction hy
  · obtain ⟨x, hx, hxeq⟩ := K.exists_supportPoint (-u)
    have hmem : -x ∈ (K.neg : Set E) := by
      rw [mem_neg]; simpa using hx
    calc supportFunction K (-u) = (inner ℝ x (-u) : ℝ) := hxeq.symm
      _ = (inner ℝ (-x) u : ℝ) := by rw [inner_neg_left, inner_neg_right]
      _ ≤ supportFunction K.neg u := K.neg.inner_le_supportFunction hmem
end NRR.Geometry.ConvexBody
