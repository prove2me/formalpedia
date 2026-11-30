-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.high_shell_stability
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:01:35.870486+00:00
-- url     : https://prove2.me/submissions/ca11cf7e-9b8f-4dce-98a2-d30fc1a795d8

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Theorems.hex_55.hex_c7.Thm_SoberonConvexBody_ShellBounds_scalar_shell_stability
import Theorems.hex_01.hex_65.Thm_SoberonConvexBody_ShellBounds_norm_five_le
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
import Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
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



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (tau M : Real) (hM : 0 < M) :
    ∃ eps0 C : Real, 0 < eps0 ∧ 0 < C ∧
      forall eps c q, |eps| < eps0 -> UnitCfg c -> Tensors.IsONFrame q ->
        (forall i, |c.offset i| ≤ M*|eps|) ->
        (forall i, norm (c.normal i - q i) ≤ M*|eps|) ->
        norm ((highWalsh (radialMeasure tau eps) c -
          highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
          highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩))
          ≤ C*eps^2 := by
  obtain ⟨B, hB, hbound⟩ := angularPerturbation_bounded_on_sphere tau
  refine ⟨1/(2*B), 7680*B*M, by positivity, by positivity, ?_⟩
  intro eps c q heps _hunit hq hoff hnormal
  have heB : |eps| * B ≤ 1/2 := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num) hB)).mp heps
    nlinarith
  have h := norm_five_le
    ((highWalsh (radialMeasure tau eps) c -
      highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
      (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
      highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩))
    (1536*B*M*eps^2) (by positivity) (by
      intro i
      fin_cases i
      · simpa [highWalsh, PiLp.sub_apply, PiLp.toLp_apply] using
          scalar_shell_stability tau eps B M hB hM heB hbound c q hq hoff hnormal {1,2,3}
      · simpa [highWalsh, PiLp.sub_apply, PiLp.toLp_apply] using
          scalar_shell_stability tau eps B M hB hM heB hbound c q hq hoff hnormal {0,2,3}
      · simpa [highWalsh, PiLp.sub_apply, PiLp.toLp_apply] using
          scalar_shell_stability tau eps B M hB hM heB hbound c q hq hoff hnormal {0,1,3}
      · simpa [highWalsh, PiLp.sub_apply, PiLp.toLp_apply] using
          scalar_shell_stability tau eps B M hB hM heB hbound c q hq hoff hnormal {0,1,2}
      · simpa [highWalsh, PiLp.sub_apply, PiLp.toLp_apply] using
          scalar_shell_stability tau eps B M hB hM heB hbound c q hq hoff hnormal {0,1,2,3})
  nlinarith only [h]
end SoberonConvexBody.ShellBounds
