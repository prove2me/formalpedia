-- Prove2me | Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:09:02.893204+00:00
-- url     : https://prove2.me/theorems/79233749-85b2-5117-89b2-69044777e84a
-- title:
--   Hs Real Smul Right
-- statement:
--   Definitions and structural lemmas for Hs Real Smul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HsRealSmulRight.lean

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Theorems.hex_1f.hex_2c.Thm_Formalism_FourierDecayAlt_P5_HerB_hs_add_left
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
import Theorems.hex_1b.hex_b2.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_left
import Theorems.hex_15.hex_b3.Thm_Formalism_FourierDecayAlt_P_B5_hs_add_right
import Theorems.hex_70.hex_d4.Thm_Formalism_FourierDecayAlt_P_B5_hs_smul_right
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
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
namespace Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def dZv (A : ℂ → (Wq →L[ℂ] Wp)) (c : ℂ) : Wq →L[ℂ] Wp :=
  (1 / 2 : ℂ) • (fderiv ℝ A c 1 - Complex.I • fderiv ℝ A c Complex.I)
def dZbv (A : ℂ → (Wq →L[ℂ] Wp)) (c : ℂ) : Wq →L[ℂ] Wp :=
  (1 / 2 : ℂ) • (fderiv ℝ A c 1 + Complex.I • fderiv ℝ A c Complex.I)
theorem hs_real_smul_right (r : ℝ) (A C : Wq →L[ℂ] Wp) : B.hsInner A (r • C) = r * B.hsInner A C := by
  rw [show r • C = (r : ℂ) • C from rfl, hs_smul_right, Complex.conj_ofReal]
theorem hs_real_smul_left (r : ℝ) (A C : Wq →L[ℂ] Wp) : B.hsInner (r • A) C = r * B.hsInner A C := by
  rw [show r • A = (r : ℂ) • A from rfl, hs_smul_left]
def hsR (A : Wq →L[ℂ] Wp) : (Wq →L[ℂ] Wp) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C => B.hsInner A C
      map_add' := fun C C' => hs_add_right A C C'
      map_smul' := fun r C => by simp only [RingHom.id_apply, hs_real_smul_right, Complex.real_smul] }
def hsB : (Wq →L[ℂ] Wp) →L[ℝ] (Wq →L[ℂ] Wp) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => hsR A
      map_add' := fun A A' => by ext C; simp [hsR, hs_add_left]
      map_smul' := fun r A => by ext C; simp [hsR, hs_real_smul_left, Complex.real_smul] }
end Formalism.FourierDecayAlt.P5.HerB


