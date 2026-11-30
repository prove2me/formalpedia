-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC.permutationMatrix_mul_lowerUnipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:49:22.119665+00:00
-- url     : https://prove2.me/submissions/4659e7a0-75c7-4c56-a093-a11f625497f5

import Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
import Definitions.hex_6c.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InverseSplitting
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Theorems.hex_8a.hex_5f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_permutationMatrix_mul_apply
import Theorems.hex_32.hex_c9.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_mul_wP_apply
import Theorems.hex_ef.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lowW_apply
import Theorems.hex_0e.hex_5f.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_UC_lowerUnipotent_symm_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c9.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux2_lowW_apply
import Theorems.hex_51.hex_1a.Thm_Formalism_FourierDecayAlt_P_Ux2_mul_wP_apply
import Theorems.hex_9d.hex_fd.Thm_Formalism_FourierDecayAlt_P_Ux2_permutationMatrix_mul_apply
import Theorems.hex_c4.hex_8b.Thm_Formalism_FourierDecayAlt_P_Ux5_permutationMatrix_mul_apply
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {m : ℕ} (σ : Equiv.Perm (Fin m))
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
theorem _root_.solution (y : C2.LPidx σ.symm → ℂ) :
    U.wP σ * U.lowW σ (fun l => y ((iota σ).symm l)) = lowP σ.symm y * U.wP σ := by
  ext i j
  rw [permutationMatrix_mul_apply, mul_wP_apply, lowW_apply, lowerUnipotent_symm_apply]
  congr 1
  · simp only [Matrix.one_apply, Equiv.eq_symm_apply]
  · by_cases h : j < σ i ∧ σ.symm j < σ.symm (σ i)
    · rw [dif_pos h, dif_pos ⟨by simpa using h.2, by simpa using h.1⟩]
      congr 1
      apply Subtype.ext
      simp [iota]
    · rw [dif_neg h, dif_neg]
      rintro ⟨h1, h2⟩
      exact h ⟨by simpa using h2, by simpa using h1⟩
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.UC
