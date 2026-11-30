-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.conj_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:27:46.169657+00:00
-- url     : https://prove2.me/submissions/a4b63592-3219-46d9-af13-9317f90c286e

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_89.hex_79.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_sigQ_symm
import Theorems.hex_77.hex_aa.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_permutationMatrix_sumCongr
import Theorems.hex_56.hex_77.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_lowW_sigQ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ae.hex_bc.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_inv
import Theorems.hex_64.hex_06.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_symm_mul
import Theorems.hex_95.hex_aa.Thm_Formalism_FourierDecayAlt_P_Ux2_symmetricScalarBlockMatrix_mul
import Theorems.hex_ce.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux3_symmetricScalarBlockMatrix_mul
import Theorems.hex_31.hex_46.Thm_Formalism_FourierDecayAlt_P_Ux4_symmetricScalarBlockMatrix_mul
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
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (v : U.LW (sigQ σh σb) → ℂ) :
    U.wP (sigQ σh σb) * U.lowW (sigQ σh σb) v * (U.wP (sigQ σh σb))⁻¹ =
      U.blk2 1 0 (Matrix.of (Matrix.of.symm (aN σh σb v))) 1 *
        U.blk2 (U.wP σh * U.lowW σh (v1 σh σb v) * (U.wP σh)⁻¹) 0 0
          (U.wP σb * U.lowW σb (v2 σh σb v) * (U.wP σb)⁻¹) := by
  have hL := Matrix.nonsing_inv_mul _ (Dx2.SL.isUnit_low σh (v1 σh σb v))
  have hW : U.wP σh.symm * U.wP σh = 1 := Ux2.permutationMatrix_symm_mul σh
  have hC : aN σh σb v * (U.wP σh * U.lowW σh (v1 σh σb v) * U.wP σh.symm) =
      U.wP σb * Am σh σb v * U.wP σh.symm := by
    unfold aN
    rw [Ux2.permutationMatrix_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U.wP σh.symm) (U.wP σh), hW, Matrix.one_mul,
      ← Matrix.mul_assoc (U.lowW σh (v1 σh σb v))⁻¹, hL, Matrix.one_mul]
  rw [Ux2.permutationMatrix_inv, sigQ_symm, permutationMatrix_sumCongr, permutationMatrix_sumCongr, lowW_sigQ, Ux2.permutationMatrix_inv, Ux2.permutationMatrix_inv]
  simp only [Ux2.symmetricScalarBlockMatrix_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    Equiv.apply_symm_apply]
  rw [hC]
end Formalism.FourierDecayAlt.P.PBJ.Fub
