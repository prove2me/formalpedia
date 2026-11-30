-- Prove2me | solution 1 for SoberonConvexBody.BallLocal.high_quadratic_flatness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:06:58.227383+00:00
-- url     : https://prove2.me/submissions/e6d911af-7566-4d49-a39d-f9594f495155

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Theorems.hex_3e.hex_07.Thm_SoberonConvexBody_BallLocal_remainderConstant_pos
import Theorems.hex_c4.hex_c0.Thm_SoberonConvexBody_BallLocal_coefficient_estimates
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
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



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid
namespace SoberonConvexBody.BallLocal
theorem _root_.solution :
    ∃ delta C : Real, 0 < delta ∧ 0 < C ∧
      forall d c q, 0 ≤ d -> d < delta -> UnitCfg c -> IsONFrame q ->
        (forall i, |c.offset i| ≤ d) -> (forall i, norm (c.normal i-q i) ≤ d) ->
        norm (highWalsh ballMeasure c) ≤ C*d^2 := by
  obtain ⟨delta,hdelta,hest⟩ := coefficient_estimates
  refine ⟨delta,5*remainderConstant,hdelta,mul_pos (by norm_num) remainderConstant_pos,?_⟩
  intro d c q hd hsmall _hunit hq ht hn
  obtain ⟨J,hJlo,hJhi,hs,hp,hh⟩ := hest d c q hd hsmall hq ht hn
  have h := ShellBounds.norm_five_le (highWalsh ballMeasure c) (remainderConstant*d^2)
    (mul_nonneg remainderConstant_pos.le (sq_nonneg d)) (by
      intro i
      fin_cases i
      · simpa [highWalsh,PiLp.toLp_apply] using hh {1,2,3} (by decide)
      · simpa [highWalsh,PiLp.toLp_apply] using hh {0,2,3} (by decide)
      · simpa [highWalsh,PiLp.toLp_apply] using hh {0,1,3} (by decide)
      · simpa [highWalsh,PiLp.toLp_apply] using hh {0,1,2} (by decide)
      · simpa [highWalsh,PiLp.toLp_apply] using hh {0,1,2,3} (by decide))
  nlinarith only [h]
end SoberonConvexBody.BallLocal
