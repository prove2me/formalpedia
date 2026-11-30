-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.zhat_mMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:51:14.009785+00:00
-- url     : https://prove2.me/submissions/69d021a5-cc83-4f03-a990-f0a826b41039

import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_80.hex_2f.Thm_Formalism_FourierDecayAlt_P_G3_wMat_mul_self
import Theorems.hex_68.hex_8c.Thm_Formalism_FourierDecayAlt_P_G5_wMat_mul_self
import Theorems.hex_53.hex_1e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_reindex
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_self
import Theorems.hex_15.hex_73.Thm_Formalism_FourierDecayAlt_P_Ux3_z_hat_of_block3
import Theorems.hex_12.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_mul_self
import Theorems.hex_69.hex_e5.Thm_Formalism_FourierDecayAlt_P_Ux5_wMat_mul_self
import Theorems.hex_c9.hex_8a.Thm_Formalism_FourierDecayAlt_P_Ux6_wMat_mul_self
import Theorems.hex_d8.hex_5d.Thm_Formalism_QuantumDeterminants_Zhat_eq
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_64.hex_cd.Thm_PI_StabPairsW_Zhat_eq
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
variable {k j : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (z z' : Fin (2 * (j + 0) + k + 1) → ℂ) (hz : inWb k (j + 0) z) (hz' : inWb k (j + 0) z')
    (Z : Matrix (Fin j) (Fin j) ℂ) (γ0 : B.Mat k 0) :
    Zhat k (j + 0) z z' (mMap k j 0 Z γ0) =
      Matrix.reindex (Ux3.eC j 0) (Ux3.eC j 0)
        (Matrix.fromBlocks Z 0 0 (Zhat k 0 (lowV k j 0 z) (lowV k j 0 z') γ0)) := by
  unfold mMap
  rw [Ux3.z_hat_of_block3 z z' hz hz']
  congr 1
  rw [← Matrix.mul_assoc, Ux3.wMat_mul_self, Matrix.one_mul, Formalism.QuantumDeterminants.Zhat_eq]
  simp [Matrix.mul_assoc]
end Formalism.FourierDecayAlt.P.PBM
