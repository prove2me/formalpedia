-- Prove2me | solution 1 for SoberonConvexBody.Ellipsoid.radius_fourth_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:39.735125+00:00
-- url     : https://prove2.me/submissions/950eeb77-c542-443b-b5ca-eddcd15115fc

import Mathlib
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Theorems.hex_23.hex_91.Thm_SoberonConvexBody_Ellipsoid_coefficient_bounds
import Theorems.hex_3b.hex_f8.Thm_SoberonConvexBody_Ellipsoid_coefficient_linear_errors
import Theorems.hex_ef.hex_64.Thm_SoberonConvexBody_EllipsoidScalar_fourth_power_expansion
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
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


section
noncomputable section
namespace SoberonConvexBody.Ellipsoid
open scoped BigOperators
open Tensors SphereGeometry NearIdentity
private theorem abs_sub (a b : Real) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg]
  have h := abs_add_le a (-b)
  rwa [abs_neg] at h
end SoberonConvexBody.Ellipsoid
end
end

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
    |radius e t u ^ 4 -
      (1+4*inner Real (u : E4) (e (u : E4)-(u : E4))-4*inner Real (u : E4) t)|
      ≤ 13000*beta^2 := by
  obtain ⟨ha,hb',hc0,hc⟩ := coefficient_bounds e t beta hb0 hb he ht u
  have hroot := EllipsoidScalar.fourth_power_expansion
    (coeffA e u) (coeffB e t u) (coeffC e t) (8*beta) (by positivity)
    (by linarith) ha hb' hc0 hc
  change |radius e t u ^ 4-(3-2*coeffA e u-4*coeffB e t u)| ≤ 200*(8*beta)^2 at hroot
  obtain ⟨h1,h2⟩ := coefficient_linear_errors e t beta hb0 hb he ht u
  have hid : radius e t u ^ 4 -
      (1+4*inner Real (u : E4) (e (u : E4)-(u : E4))-4*inner Real (u : E4) t) =
      (radius e t u ^ 4-(3-2*coeffA e u-4*coeffB e t u))-
        2*(coeffA e u-1+2*inner Real (u : E4) (e (u : E4)-(u : E4)))-
        4*(coeffB e t u-inner Real (u : E4) t) := by ring
  rw [hid]
  calc
    _ ≤ |radius e t u ^ 4-(3-2*coeffA e u-4*coeffB e t u)|+
        |2*(coeffA e u-1+2*inner Real (u : E4) (e (u : E4)-(u : E4)))|+
        |4*(coeffB e t u-inner Real (u : E4) t)| := by
      have h1 := abs_sub (radius e t u ^ 4 - (3 - 2 * coeffA e u - 4 * coeffB e t u) -
        2 * (coeffA e u - 1 + 2 * inner Real (u : E4) (e (u : E4) - (u : E4))))
        (4 * (coeffB e t u - inner Real (u : E4) t))
      have h2 := abs_sub (radius e t u ^ 4 - (3 - 2 * coeffA e u - 4 * coeffB e t u))
        (2 * (coeffA e u - 1 + 2 * inner Real (u : E4) (e (u : E4) - (u : E4))))
      linarith
    _ ≤ 13000*beta^2 := by
      simp only [abs_mul,show |(2 : Real)|=2 by norm_num,show |(4 : Real)|=4 by norm_num]
      nlinarith [sq_nonneg beta]
end SoberonConvexBody.Ellipsoid
