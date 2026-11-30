-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Om.mat_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:49.352778+00:00
-- url     : https://prove2.me/submissions/15c3ac96-e01d-4d55-8bc5-2a2a3f2251f7

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_34.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixOneZero
import Theorems.hex_71.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBJ_Om_symmetricScalarBlockMatrix_one_zero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_1f.Thm_Formalism_FourierDecayAlt_P_G4_blk_mul
import Theorems.hex_ef.hex_7e.Thm_Formalism_FourierDecayAlt_P_G5_blk_mul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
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
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Om
namespace Formalism.FourierDecayAlt.P.PBJ.Om
theorem _root_.solution {n : ℕ} (a : Fin 1 → Fin n → ℂ) (b : Fin n → Fin 1 → ℂ) (u : G.UT n → ℂ) (t c : ℂ) :
    U.Zj a b (G.ptLong n t * G.upper u) (Matrix.of fun _ _ => c) =
      G.lowRow (a 0) * G.ptBlock n t c * G.blk (G.upper u) (G.upper u *ᵥ fun i => b i 0) 0 1 := by
  unfold U.Zj
  rw [symmetricScalarBlockMatrix_one_zero, symmetricScalarBlockMatrix_one_zero, symmetricScalarBlockMatrix_one_zero, Matrix.mul_assoc, Matrix.mul_assoc]
  unfold G.ptBlock G.lowRow
  refine congrArg₂ (· * ·) ?_ ?_
  · congr 1
  · rw [G4.blk_mul, G4.blk_mul]
    unfold G.ptLong
    congr 1
    all_goals first | rfl | (funext i; simp [Matrix.vecMulVec, Matrix.mulVec_mulVec]; done) |
      (simp [Matrix.vecMulVec, Matrix.mulVec_mulVec]; done)
end Formalism.FourierDecayAlt.P.PBJ.Om
