-- Prove2me | solution 1 for SoberonConvexBody.RadialLocalization.robust_localization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:13:24.771457+00:00
-- url     : https://prove2.me/submissions/d37a602a-66a0-4971-9b7d-7b45db6be54f

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Theorems.hex_7e.hex_fb.Thm_SoberonConvexBody_RadialLocalization_walsh_radial_ball_le
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_48.hex_05.Thm_SoberonConvexBody_BallLocalization_localization
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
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
import Theorems.hex_77.hex_13.Thm_SoberonConvexBody_angularPerturbation_bounded_on_sphere
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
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
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal
namespace SoberonConvexBody.RadialLocalization
theorem _root_.solution (tau A : Real) (hA : 0 ≤ A) :
    ∃ eps0 C : Real, 0 < eps0 ∧ 0 < C ∧
      forall eps c, |eps| < eps0 -> UnitCfg c ->
        (forall I : Walsh4.Index, I.Nonempty -> I.card ≤ 2 ->
          |walsh (radialMeasure tau eps) c I| ≤ A*eps^2) ->
        ∃ q : Fin 4 -> E4, IsONFrame q ∧
          (forall i, |c.offset i| ≤ C*|eps|) ∧
          (forall i, norm (c.normal i-q i) ≤ C*|eps|) := by
  obtain ⟨B,hB,hbound⟩ := angularPerturbation_bounded_on_sphere tau
  obtain ⟨b0,K,hb0,hK,hloc⟩ := BallLocalization.localization
  let L : Real := A+2048*B
  have hL : 0 < L := by dsimp [L]; positivity
  let eps0 : Real := min (min 1 (1/(2*B))) (b0/L)
  have heps0 : 0 < eps0 := by dsimp [eps0]; positivity
  refine ⟨eps0,K*L,heps0,mul_pos hK hL,?_⟩
  intro eps c heps hc hlow
  have he1 : |eps| < 1 := lt_of_lt_of_le heps ((min_le_left _ _).trans (min_le_left _ _))
  have heB : |eps| < 1/(2*B) := lt_of_lt_of_le heps ((min_le_left _ _).trans (min_le_right _ _))
  have heL : |eps| < b0/L := lt_of_lt_of_le heps (min_le_right _ _)
  have hsmall : |eps| * B ≤ 1/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*B)).mp heB
    nlinarith only [h]
  have he2 : eps^2 ≤ |eps| := by
    have h := mul_le_mul_of_nonneg_left he1.le (abs_nonneg eps)
    nlinarith only [h,sq_abs eps]
  have hle (I : Walsh4.Index) (hI : I.Nonempty) (hcard : I.card ≤ 2) :
      |walsh ballMeasure c I| ≤ L*|eps| := by
    have hdiff := walsh_radial_ball_le tau eps B hB hsmall hbound c I
    have hr := hlow I hI hcard
    have hr' := mul_le_mul_of_nonneg_left he2 hA
    have ht : |walsh ballMeasure c I| ≤
        |walsh (radialMeasure tau eps) c I-walsh ballMeasure c I|+
        |walsh (radialMeasure tau eps) c I| := by
      have hid : walsh ballMeasure c I =
          -(walsh (radialMeasure tau eps) c I-walsh ballMeasure c I)+
            walsh (radialMeasure tau eps) c I := by ring
      conv_lhs => rw [hid]
      have h1 := abs_add_le (-(walsh (radialMeasure tau eps) c I - walsh ballMeasure c I))
        (walsh (radialMeasure tau eps) c I)
      rw [abs_neg] at h1
      exact h1
    dsimp [L]
    nlinarith only [hdiff,hr,hr',ht]
  have hbsmall : L*|eps| < b0 := by
    have h := (lt_div_iff₀ hL).mp heL
    nlinarith only [h]
  obtain ⟨q,hq,hoff,hnormal⟩ := hloc (L*|eps|) c (by positivity) hbsmall hc hle
  refine ⟨q,hq,?_,?_⟩
  · intro i
    simpa only [mul_assoc] using hoff i
  · intro i
    simpa only [mul_assoc] using hnormal i
end SoberonConvexBody.RadialLocalization
