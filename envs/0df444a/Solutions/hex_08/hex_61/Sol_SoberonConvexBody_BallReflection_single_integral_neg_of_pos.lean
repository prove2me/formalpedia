-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.single_integral_neg_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:04:13.24101+00:00
-- url     : https://prove2.me/submissions/263043eb-cac7-4974-a172-9d7951060eab

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_38.hex_0e.Thm_SoberonConvexBody_BallReflection_integral_pos_of_open
import Theorems.hex_9d.hex_73.Thm_SoberonConvexBody_BallReflection_integrable_single
import Theorems.hex_95.hex_2e.Thm_SoberonConvexBody_BallReflection_single_integral_centered
import Theorems.hex_44.hex_1e.Thm_SoberonConvexBody_BallReflection_closedSign_monotone
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero


attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (a : E4) (ha : norm a=1) (t : Real) (ht : 0 < t) :
    (∫ x, single a t x ∂ballMeasure) < 0 := by
  let S : Set E4 := {x | norm x < 1 ∧ 0 < inner Real x a ∧ inner Real x a < t}
  have hS : IsOpen S := by
    have h1 : Continuous (fun x : E4 => norm x) := continuous_norm
    have h2 : Continuous (fun x : E4 => inner Real x a) := continuous_id.inner continuous_const
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const))
  let r : Real := min (t/2) (1/2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r < t := by have h := min_le_left (t/2) (1/2); dsimp [r]; linarith
  have hr1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ha2 : inner Real a a=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hne : S.Nonempty := by
    refine ⟨r • a,?_⟩
    simp only [S,Set.mem_setOf_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hr,ha,mul_one,
      real_inner_smul_left,ha2]
    exact ⟨hr1,hr,hrt⟩
  have hp : 0 < ∫ x, (single a 0 x-single a t x) ∂ballMeasure := by
    apply integral_pos_of_open _ ((integrable_single a 0).sub (integrable_single a t))
      (fun x => sub_nonneg.mpr (closedSign_monotone (by linarith))) S hS hne
    · intro x hx
      exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx.1.le)
    · intro x hx
      have hp : 0 ≤ inner Real x a := hx.2.1.le
      have hn : ¬ 0 ≤ inner Real x a-t := by linarith [hx.2.2]
      norm_num [single,closedSign,hp,hn]
  rw [integral_sub (integrable_single a 0) (integrable_single a t),
    single_integral_centered a ha] at hp
  linarith
end SoberonConvexBody.BallReflection
