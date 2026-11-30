-- Prove2me | solution 1 for NRR.Halfspace.hyperplane_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:09:15.845636+00:00
-- url     : https://prove2.me/submissions/0a207033-7557-4138-ae1d-00d0596b36d3

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Theorems.hex_6a.hex_fc.Thm_NRR_Halfspace_of_eq_lowerClosedHalfspace
import Theorems.hex_99.hex_83.Thm_NRR_Halfspace_mem_halfspace
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_0d.hex_27.Thm_NRR_Geometry_ConvexBody_cutLowerClosed_carrier
import Theorems.hex_04.hex_89.Thm_NRR_Geometry_ConvexBody_cutUpperClosed_carrier
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_bb.hex_b1.Thm_NRR_Geometry_ConvexBody_mem_cutLowerClosed
import Theorems.hex_3a.hex_33.Thm_NRR_Geometry_ConvexBody_mem_cutUpperClosed
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.cutLowerClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.cutUpperClosed_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutLowerClosed
attribute [local simp] NRR.Geometry.ConvexBody.mem_cutUpperClosed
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
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody


attribute [local simp] NRR.Halfspace.of_eq_lowerClosedHalfspace
attribute [local simp] NRR.Halfspace.mem_halfspace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
namespace NRR.Halfspace
theorem _root_.solution {u : E2} (hu : u ≠ 0) (c : ℝ) :
    MeasureTheory.volume {x : E2 | ⟪u, x⟫ = c} = 0 := by
  by_contra h_nonzero
  -- The set `{x | ⟪u, x⟫ = c}` is a translate of the kernel of `⟪u, ·⟫`.
  have hnorm : ‖u‖ ^ 2 ≠ 0 := by
    have : ‖u‖ ≠ 0 := by simpa [norm_eq_zero] using hu
    positivity
  have h_translate :
      {x : E2 | ⟪u, x⟫ = c}
        = (fun y => (c / ‖u‖ ^ 2) • u + y) '' {x | ⟪u, x⟫ = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hx
      refine ⟨x - (c / ‖u‖ ^ 2) • u, ?_, by abel⟩
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
      field_simp
      ring
    · rintro ⟨y, hy, rfl⟩
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hy]
      field_simp
      ring
  -- The kernel of `⟪u, ·⟫` is a proper submodule.
  have h_kernel :
      ∃ s : Submodule ℝ E2, s ≠ ⊤ ∧ {x : E2 | ⟪u, x⟫ = 0} = s := by
    refine ⟨LinearMap.ker (innerₛₗ ℝ u), ?_, ?_⟩
    · have hmem : u ∉ LinearMap.ker (innerₛₗ ℝ u) := by
        simp [LinearMap.mem_ker, hu]
      exact fun htop => hmem (htop ▸ Submodule.mem_top)
    · ext x; simp [LinearMap.mem_ker]
  obtain ⟨s, hs₁, hs₂⟩ := h_kernel
  rw [h_translate, hs₂, Set.image_add_left] at h_nonzero
  refine h_nonzero ?_
  rw [MeasureTheory.measure_preimage_add]
  exact MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume s hs₁
end NRR.Halfspace
