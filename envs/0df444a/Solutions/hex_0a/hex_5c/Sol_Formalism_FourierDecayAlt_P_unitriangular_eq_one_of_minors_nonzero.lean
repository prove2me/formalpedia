-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.unitriangular_eq_one_of_minors_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:52:37.969482+00:00
-- url     : https://prove2.me/submissions/e33de015-4a71-43f0-acb1-423061e42ace

import Definitions.hex_aa.hex_60.Def_Formalism_HermitianCurvature_LemmaDensOfSteps
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitriangularEqOneOfMinorsNonzero
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_82.hex_0b.Thm_Formalism_FourierDecayAlt_P_S3x7_ldu_exists
import Theorems.hex_73.hex_cd.Thm_Formalism_FourierDecayAlt_P_S3x7_ldu_unique
import Theorems.hex_82.hex_fa.Thm_Formalism_FourierDecayAlt_P_S3x7_mk_low
import Theorems.hex_38.hex_72.Thm_Formalism_FourierDecayAlt_P_S3x7_mk_up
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
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni isUpUni_mul isLowUni_mul isLowUni_det)
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution {m : ℕ} {Z u u' : Matrix (Fin m) (Fin m) ℂ} (hu : u ∈ C2.UTset m) (hu' : u' ∈ C2.UTset m)
    (h : uᴴ * Z * u' = Z)
    (hZ : ∀ (l : ℕ) (hl : l ≤ m), (Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det ≠ 0) : u = 1 := by
  obtain ⟨L, U, d, hL, hU, e⟩ := S3x7.ldu_exists m Z (fun l hl => isUnit_iff_ne_zero.mpr (hZ l hl.le))
  have hUp : IsUpUni u' := S3x7.mk_up (fun i j hij => hu'.1 i j hij) hu'.2
  have hLow : IsLowUni uᴴ := S3x7.mk_low (fun i j hij => by simp [Matrix.conjTranspose_apply, hu.1 j i hij])
    (fun i => by simp [Matrix.conjTranspose_apply, hu.2 i])
  have e2 : L * diagonal d * U = (uᴴ * L) * diagonal d * (U * u') := by
    calc L * diagonal d * U = Z := e.symm
      _ = uᴴ * Z * u' := h.symm
      _ = _ := by rw [e]; simp only [Matrix.mul_assoc]
  have hd : S3.lead (L * diagonal d * U) m le_rfl ∈ nonZeroDivisors ℂ := by
    rw [← e]; exact mem_nonZeroDivisors_of_ne_zero (hZ m le_rfl)
  obtain ⟨hLL, -, -⟩ := S3x7.ldu_unique hL hU (isLowUni_mul ℂ hLow hL) (isUpUni_mul ℂ hU hUp) hd e2
  have hLu : IsUnit L.det := by rw [isLowUni_det ℂ hL]; exact isUnit_one
  have hu1 : uᴴ = 1 := by
    have h1 := congrArg (· * L⁻¹) hLL
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hLu, Matrix.mul_one] at h1
    exact h1.symm
  have := congrArg Matrix.conjTranspose hu1
  simpa using this
end Formalism.FourierDecayAlt.P
