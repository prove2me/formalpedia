-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.logBound_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:58:40.668941+00:00
-- url     : https://prove2.me/submissions/cb8cdc0f-bcc8-40a5-b45a-62a0bab44123

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_fa.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodMatrixLocalTrivialization
import Definitions.hex_b4.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SubframeDetLogGrowth
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_7d.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PAnalyticDerivBound
import Definitions.hex_00.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PGramEntryDeriv
import Definitions.hex_f5.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_PInvEntryBound
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {g m : ℕ} (u : Fin m → Fin g → ℂ) (H A W : Matrix (Fin g) (Fin g) ℂ)
    (hA : A.det ≠ 0) (hW : A * H * Aᴴ = W) (p q : Fin m) :
    u q ⬝ᵥ H *ᵥ star (u p) =
      (((Matrix.of u * A⁻¹)ᵀ)ᴴ * Wᵀ * (Matrix.of u * A⁻¹)ᵀ) p q := by
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hinv1 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hAu
  have hinv2 : Aᴴ * (A⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hinv1, Matrix.conjTranspose_one]
  have hH : Matrix.of u * H * (Matrix.of u)ᴴ =
      (Matrix.of u * A⁻¹) * W * (Matrix.of u * A⁻¹)ᴴ := by
    rw [← hW, Matrix.conjTranspose_mul]
    have e : Matrix.of u * A⁻¹ * (A * H * Aᴴ) * ((A⁻¹)ᴴ * (Matrix.of u)ᴴ) =
        Matrix.of u * (A⁻¹ * A) * H * (Aᴴ * (A⁻¹)ᴴ) * (Matrix.of u)ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [e, hinv1, hinv2]
    simp
  have e : ∀ G : Matrix (Fin m) (Fin g) ℂ, Gᵀᴴ * Wᵀ * Gᵀ = (G * W * Gᴴ)ᵀ := by
    intro G
    have : Gᵀᴴ = Gᴴᵀ := by
      ext i j
      simp
    rw [this, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [e, ← hH, Matrix.transpose_apply, Matrix.mul_assoc]
  rfl
end GlobalTheory.CompanionTheory.Ar.Cusp
