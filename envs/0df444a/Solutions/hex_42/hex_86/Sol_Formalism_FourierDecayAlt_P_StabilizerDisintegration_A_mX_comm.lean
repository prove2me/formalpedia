-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.mX_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:57.717295+00:00
-- url     : https://prove2.me/submissions/bbd705bf-c761-4ea8-b49b-40f012e721d1

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Theorems.hex_06.hex_e2.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mat_ext_mulVec
import Theorems.hex_d4.hex_19.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_fix_supX
import Theorems.hex_1d.hex_b9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_fix_supXs
import Theorems.hex_b1.hex_6d.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mX_Wb
import Theorems.hex_63.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mX_supX
import Theorems.hex_fe.hex_3b.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_mX_supXs
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0e.hex_6d.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_decomp
import Theorems.hex_18.hex_2e.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_m0_mulVec_mem_orthogonal
import Theorems.hex_b2.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_decomp
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_52.hex_12.Thm_PI_StabSplit_Alg_decomp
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {h : B.Mat k r} (hh : h ∈ UWset k r z)
    (vX : Matrix (Fin r) (Fin r) ℂ) : h * C2.mX k r vX = C2.mX k r vX * h := by
  obtain ⟨hU, hfix, -⟩ := hh
  have hme : ∀ a : Fin r, h *ᵥ ee k r a = ee k r a := fun a => (hfix a).1
  have hms : ∀ a : Fin r, h *ᵥ es k r a = es k r a := fun a => (hfix a).2
  have hWx : ∀ x, inWb k r (Wb x) := by
    intro x i hi
    simp only [Wb]
    rw [if_neg (by omega)]
  have hA : ∀ a, h *ᵥ (C2.mX k r vX *ᵥ ee k r a) = C2.mX k r vX *ᵥ ee k r a :=
    fun a => fix_supX hme (mX_supX vX a)
  have hB : ∀ a, h *ᵥ (C2.mX k r vX *ᵥ es k r a) = C2.mX k r vX *ᵥ es k r a :=
    fun a => fix_supXs hms (mX_supXs vX a)
  apply mat_ext_mulVec
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, decomp x]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, hme, hms, hA, hB,
    mX_Wb vX (hWx x), mX_Wb vX (m0_mulVec_mem_orthogonal h hU hme hms (hWx x))]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.A
