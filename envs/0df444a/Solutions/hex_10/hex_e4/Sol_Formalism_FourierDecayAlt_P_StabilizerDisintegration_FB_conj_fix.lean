-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB.conj_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:29:15.180298+00:00
-- url     : https://prove2.me/submissions/1e5f6b20-fd93-4812-90b6-a72cc1ab77f8

import Definitions.hex_ae.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatExtMulVec
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_7f.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCharacterOneOfProduct
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_73.hex_0f.Thm_Formalism_FourierDecayAlt_P_C2x5_colEq
import Theorems.hex_81.hex_15.Thm_Formalism_FourierDecayAlt_P_C2x5_uMap_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_de.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_isUnit_N
import Theorems.hex_a3.hex_24.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_A_tau_N
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_5f.hex_e5.Thm_Formalism_QuantumDeterminants_S_F
import Theorems.hex_27.hex_be.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_inv
import Theorems.hex_a9.hex_31.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_6e.hex_61.Thm_PI_StabPairsW_uMap_eq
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StabilizerDisintegration Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hv : v ∈ C2.UTset (r + 1)) {n : B.Mat k r} (hn : n ∈ Nset k r) (hu : C2.uMap k r z n = 1) :
    C2.tauM k r z v * n * (C2.tauM k r z v)⁻¹ ∈ Nset k r ∧
      ∀ b, (C2.tauM k r z v * n * (C2.tauM k r z v)⁻¹) *ᵥ fvec k r z b = fvec k r z b := by
  set τ := C2.tauM k r z v with hτdef
  have hτN : τ ∈ Nset k r := Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.tau_N hz hv
  have hτdet : IsUnit τ.det := Formalism.FourierDecayAlt.P.StabilizerDisintegration.A.isUnit_N hτN
  refine ⟨Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_mul (Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_mul hτN hn) (Formalism.QuantumDeterminants.WeylGroupFacts.mem_n_inv hτN), ?_⟩

  have h1W : (1 : B.Mat k r) ∈ UWset k r z := by
    refine ⟨?_, fun a => ⟨?_, ?_⟩, ?_⟩
    · show (1 : B.Mat k r)ᴴ * Hpk k r * 1 = Hpk k r
      simp
    all_goals simp
  have hS : ∀ s ∈ Nset k r, s ∈ Sset k r z := fun s hs => ⟨1, h1W, s, hs, (Matrix.one_mul s).symm⟩

  obtain ⟨Un, -, -, hUn⟩ := Formalism.QuantumDeterminants.S_F hz.1 (hS n hn)
  have hUn1 : Un = 1 := by
    rw [← hu]
    exact (Formalism.FourierDecayAlt.P.C2x5.uMap_eq hz n Un (Formalism.FourierDecayAlt.P.C2x5.colEq hUn)).symm
  rw [hUn1, Matrix.mul_one] at hUn

  obtain ⟨Ut, hlow, hdiag, hUt⟩ := Formalism.QuantumDeterminants.S_F hz.1 (hS τ hτN)
  have hUdet : IsUnit Ut.det := by
    rw [Matrix.det_of_upperTriangular (fun i j hij => hlow i j hij)]
    simp [hdiag]
  have hinv : τ⁻¹ * Fm k r z = Fm k r z * Ut⁻¹ := by
    calc τ⁻¹ * Fm k r z = τ⁻¹ * (Fm k r z * Ut * Ut⁻¹) := by
          rw [Matrix.mul_assoc (Fm k r z), Matrix.mul_nonsing_inv _ hUdet, Matrix.mul_one]
      _ = τ⁻¹ * (τ * Fm k r z) * Ut⁻¹ := by rw [← hUt]; simp only [Matrix.mul_assoc]
      _ = Fm k r z * Ut⁻¹ := by
          rw [← Matrix.mul_assoc τ⁻¹, Matrix.nonsing_inv_mul _ hτdet, Matrix.one_mul]
  have hM : τ * n * τ⁻¹ * Fm k r z = Fm k r z * (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by
    calc τ * n * τ⁻¹ * Fm k r z = τ * (n * Fm k r z) * Ut⁻¹ := by
          rw [Matrix.mul_assoc (τ * n), hinv]; simp only [Matrix.mul_assoc]
      _ = Fm k r z * (Ut * Ut⁻¹) := by rw [hUn, hUt, Matrix.mul_assoc]
      _ = Fm k r z * (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) := by rw [Matrix.mul_nonsing_inv _ hUdet]
  intro b
  rw [Formalism.FourierDecayAlt.P.C2x5.colEq hM b]
  simp [Matrix.one_apply]
end Formalism.FourierDecayAlt.P.StabilizerDisintegration.FB
