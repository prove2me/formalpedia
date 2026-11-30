-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.coefficient_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:38:34.090152+00:00
-- url     : https://prove2.me/submissions/0ac2500b-e421-4714-837a-db1e632e9863

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_ba.hex_5d.Thm_SoberonConvexBody_Ellipsoid_norm_add_sq
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_87.hex_d8.Thm_SoberonConvexBody_NearIdentity_inverse_error
import Theorems.hex_93.hex_92.Thm_SoberonConvexBody_NearIdentity_inverse_norm_le
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
namespace SoberonConvexBody.Ellipsoid
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (t : E4) (beta : Real)
    (hb0 : 0 ≤ beta) (hb : beta ≤ 1/800)
    (he : forall x, norm (e x-x) ≤ beta*norm x) (ht : norm t ≤ beta)
    (u : UnitSphere) :
    |coeffA e u-1| ≤ 8*beta ∧ |coeffB e t u| ≤ 8*beta ∧
      0 ≤ coeffC e t ∧ coeffC e t ≤ (8*beta)^2 := by
  have hbhalf : beta ≤ 1/2 := by linarith
  have hu : norm (u : E4) = 1 := SphereGeometry.norm_coe u
  have hv := inverse_error e beta hb0 hbhalf he (u : E4)
  rw [hu,mul_one] at hv
  have hbu := inverse_norm_le e beta hbhalf he (u : E4)
  rw [hu,mul_one] at hbu
  have hbt : norm (e.symm t) ≤ 2*beta :=
    (inverse_norm_le e beta hbhalf he t).trans (by linarith)
  have hid : coeffA e u - 1 =
      2*inner Real (u : E4) (e.symm (u : E4)-(u : E4))+
        norm (e.symm (u : E4)-(u : E4))^2 := by
    have h := norm_add_sq (u : E4) (e.symm (u : E4)-(u : E4))
    rw [add_sub_cancel,hu] at h
    dsimp [coeffA]
    nlinarith
  have hi : |inner Real (u : E4) (e.symm (u : E4)-(u : E4))| ≤ 2*beta := by
    have h := abs_real_inner_le_norm (u : E4) (e.symm (u : E4)-(u : E4))
    rw [hu,one_mul] at h
    exact h.trans hv
  have hv2 : norm (e.symm (u : E4)-(u : E4))^2 ≤ 4*beta^2 := by
    nlinarith [norm_nonneg (e.symm (u : E4)-(u : E4))]
  have hc2 : coeffC e t ≤ 4*beta^2 := by
    dsimp [coeffC]
    nlinarith [norm_nonneg (e.symm t)]
  refine ⟨?_,?_,sq_nonneg _,?_⟩
  · rw [hid]
    calc
      |2*inner Real (u : E4) (e.symm (u : E4)-(u : E4))+
          norm (e.symm (u : E4)-(u : E4))^2|
          ≤ |2*inner Real (u : E4) (e.symm (u : E4)-(u : E4))|+
            |norm (e.symm (u : E4)-(u : E4))^2| := abs_add_le _ _
      _ ≤ 8*beta := by
        simp only [abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : Real) < 2)]
        nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb)]
  · unfold coeffB
    have h := abs_real_inner_le_norm (e.symm (u : E4)) (e.symm t)
    have hp := mul_le_mul hbu hbt (norm_nonneg _) (by norm_num : (0 : Real) ≤ 2)
    nlinarith
  · nlinarith [sq_nonneg beta]
end SoberonConvexBody.Ellipsoid
