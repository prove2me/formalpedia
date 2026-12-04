-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.int_dZv_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:27.990475+00:00
-- url     : https://prove2.me/submissions/974ccfdc-c8ef-4d3b-8425-38c465511548

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
import Theorems.hex_a5.hex_7f.Thm_Formalism_FourierDecayAlt_P5_HerB_hsB_apply
import Theorems.hex_dd.hex_c3.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_sub_left
import Theorems.hex_7d.hex_e7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_right
import Theorems.hex_d0.hex_26.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_left
import Theorems.hex_71.hex_d7.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_smul_right
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_15.hex_b3.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_right
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_B5_hs_smul_right
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (A G : ℂ → (Wq →L[ℂ] Wp))
    (hA : ∀ x ∈ tsupport G, DifferentiableAt ℝ A x) (hG : ∀ x ∈ tsupport A, DifferentiableAt ℝ G x)
    (h1 : Integrable (fun x => B.hsInner (fderiv ℝ A x 1) (G x)))
    (h2 : Integrable (fun x => B.hsInner (A x) (fderiv ℝ G x 1)))
    (h3 : Integrable (fun x => B.hsInner (fderiv ℝ A x Complex.I) (G x)))
    (h4 : Integrable (fun x => B.hsInner (A x) (fderiv ℝ G x Complex.I)))
    (h5 : Integrable (fun x => B.hsInner (A x) (G x))) :
    ∫ x, B.hsInner (dZv A x) (G x) = -∫ x, B.hsInner (A x) (dZbv G x) := by
  have e1 := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := hsB) (v := (1 : ℂ))
    (μ := volume) h1 h2 h5 hA hG
  have e2 := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := hsB) (v := Complex.I)
    (μ := volume) h3 h4 h5 hA hG
  simp only [hsB_apply] at e1 e2
  have l1 : ∫ x, B.hsInner (dZv A x) (G x) = (1 / 2 : ℂ) * ((∫ x, B.hsInner (fderiv ℝ A x 1) (G x)) -
      Complex.I * ∫ x, B.hsInner (fderiv ℝ A x Complex.I) (G x)) := by
    rw [← integral_const_mul, ← integral_sub h1 (h3.const_mul _), ← integral_const_mul]
    congr 1; funext x; unfold dZv
    rw [hs_smul_left, hs_sub_left, hs_smul_left]
  have l2 : ∫ x, B.hsInner (A x) (dZbv G x) = (1 / 2 : ℂ) * ((∫ x, B.hsInner (A x) (fderiv ℝ G x 1)) -
      Complex.I * ∫ x, B.hsInner (A x) (fderiv ℝ G x Complex.I)) := by
    rw [← integral_const_mul, ← integral_sub h2 (h4.const_mul _), ← integral_const_mul]
    congr 1; funext x; unfold dZbv
    rw [hs_smul_right, hs_add_right, hs_smul_right]
    simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
    ring
  rw [l1, l2, e1, e2]
  ring
end Formalism.FourierDecayAlt.P5.HerB
