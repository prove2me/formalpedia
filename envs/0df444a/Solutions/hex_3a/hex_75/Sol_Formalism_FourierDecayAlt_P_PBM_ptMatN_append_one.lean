-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.ptMatN_append_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:01:30.568119+00:00
-- url     : https://prove2.me/submissions/8dacc37b-4018-48e5-a01f-7be81ff2f4a5

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_aa.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_ptEntry_append
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_48.hex_06.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_ptEntry_append
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_83.hex_ab.Thm_Formalism_FourierDecayAlt_P_Ux3_column_index_first_val
import Theorems.hex_82.hex_74.Thm_Formalism_FourierDecayAlt_P_Ux3_column_index_second_val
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (h : C.LPt) (ζ : ℂ) (j : ℕ) (hj : D.ptSize h = j) :
    D.ptMatN (h ++ [(1, ζ)]) (j + 1) =
      Matrix.reindex (Ux3.eC j 0) (Ux3.eC j 0) (Matrix.fromBlocks (D.ptMatN h j) 0 0 (Matrix.of fun _ _ => ζ)) := by
  ext a b
  obtain ⟨x, rfl⟩ := (Ux3.eC j 0).surjective a
  obtain ⟨y, rfl⟩ := (Ux3.eC j 0).surjective b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, D.ptMatN]
  rcases x with x | x <;> rcases y with y | y
  · simp only [Matrix.fromBlocks_apply₁₁, ptEntry_append, Ux3.column_index_first_val, hj, x.isLt, y.isLt, and_self, if_true]
    rfl
  · simp only [Matrix.fromBlocks_apply₁₂, ptEntry_append, Ux3.column_index_first_val, Ux3.column_index_second_val, hj, Matrix.zero_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [Matrix.fromBlocks_apply₂₁, ptEntry_append, Ux3.column_index_first_val, Ux3.column_index_second_val, hj, Matrix.zero_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  · have hx : x.val = 0 := by omega
    have hy : y.val = 0 := by omega
    simp only [Matrix.fromBlocks_apply₂₂, ptEntry_append, Ux3.column_index_second_val, hj, Matrix.of_apply]
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, hx, hy]
    simp [D.ptEntry]
end Formalism.FourierDecayAlt.P.PBM
