-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.zj_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:38:02.161556+00:00
-- url     : https://prove2.me/submissions/65784997-cee1-44f3-be62-624dcbb81ce4

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_11.hex_78.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_headH_split
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_80.hex_d7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_headH_split
import Theorems.hex_8e.hex_72.Thm_Formalism_FourierDecayAlt_P_Ux4_ux_zjAffine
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s)) (dh : Fin p → ℂ) (db : Fin s → ℂ)
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (v : U.LW (sigQ σh σb) → ℂ) (u : G.UT (p + s) → ℂ) :
    U.headH (sigQ σh σb) (dQ dh db) v u =
      U.Zj (Matrix.of.symm (aN σh σb v)) (Matrix.of.symm (bN p s u)) (U.headH σh dh (v1 σh σb v) (u1 p s u))
        (U.headH σb db (v2 σh σb v) (u2 p s u)) := by
  have hL := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_low σh (v1 σh σb v))
  have hW := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_wP σh)
  have hU := Matrix.mul_nonsing_inv _ (Dx2.SL.isUnit_up (u1 p s u))
  have hHb : U.headH σh dh (v1 σh σb v) (u1 p s u) * bN p s u =
      U.wP σh * U.lowW σh (v1 σh σb v) * Matrix.diagonal dh * Bm p s u := by
    unfold U.headH bN
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G.upper (u1 p s u)), hU, Matrix.one_mul]
  have hAH : aN σh σb v * U.headH σh dh (v1 σh σb v) (u1 p s u) =
      U.wP σb * Am σh σb v * Matrix.diagonal dh * G.upper (u1 p s u) := by
    unfold U.headH aN
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U.wP σh)⁻¹ (U.wP σh), hW, Matrix.one_mul,
      ← Matrix.mul_assoc (U.lowW σh (v1 σh σb v))⁻¹, hL, Matrix.one_mul]
  have hAHb : aN σh σb v * U.headH σh dh (v1 σh σb v) (u1 p s u) * bN p s u =
      U.wP σb * Am σh σb v * Matrix.diagonal dh * Bm p s u := by
    rw [hAH]
    unfold bN
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (G.upper (u1 p s u)), hU, Matrix.one_mul]
  rw [headH_split, Ux4.ux_zjAffine]
  simp only [Equiv.apply_symm_apply]
  rw [hHb, hAHb, hAH]
  rfl
end Formalism.FourierDecayAlt.P.PBJ.Fub
