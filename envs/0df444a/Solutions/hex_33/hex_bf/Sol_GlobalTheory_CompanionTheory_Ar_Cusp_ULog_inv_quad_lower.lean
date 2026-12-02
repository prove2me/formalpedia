-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.inv_quad_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:28.759765+00:00
-- url     : https://prove2.me/submissions/159efe77-8214-4a27-912a-49c78b49e57b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) {t : ℝ} (ht : 0 < t)
    (hle : (t • (1 : Matrix (Fin g) (Fin g) ℝ) - Y).PosSemidef) (α : Fin g → ℝ) :
    t⁻¹ * (α ⬝ᵥ α) ≤ α ⬝ᵥ Y⁻¹ *ᵥ α := by
  have hu : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det _).1 hY.isUnit
  have hYs : Yᵀ = Y := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hY.isHermitian
  obtain ⟨u, hu_def⟩ : ∃ u, u = Y⁻¹ *ᵥ α := ⟨_, rfl⟩
  have hYu : Y *ᵥ u = α := by
    rw [hu_def, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec]
  have hsw : ∀ p q : Fin g → ℝ, p ⬝ᵥ Y *ᵥ q = q ⬝ᵥ Y *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, ← mulVec_transpose, hYs, dotProduct_comm]
  have h1 : 0 ≤ (u - t⁻¹ • α) ⬝ᵥ Y *ᵥ (u - t⁻¹ • α) := by
    have := hY.posSemidef.dotProduct_mulVec_nonneg (u - t⁻¹ • α)
    simpa using this
  have h2 : 0 ≤ α ⬝ᵥ (t • (1 : Matrix (Fin g) (Fin g) ℝ) - Y) *ᵥ α := by
    have := hle.dotProduct_mulVec_nonneg α
    simpa using this
  have e2 : α ⬝ᵥ (t • (1 : Matrix (Fin g) (Fin g) ℝ) - Y) *ᵥ α = t * (α ⬝ᵥ α) - α ⬝ᵥ Y *ᵥ α := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have e3 : u ⬝ᵥ Y *ᵥ α = α ⬝ᵥ α := by rw [hsw, hYu]
  have e1 : (u - t⁻¹ • α) ⬝ᵥ Y *ᵥ (u - t⁻¹ • α) =
      u ⬝ᵥ α - 2 * t⁻¹ * (α ⬝ᵥ α) + t⁻¹ ^ 2 * (α ⬝ᵥ Y *ᵥ α) := by
    rw [mulVec_sub, mulVec_smul, hYu, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, e3]
    simp only [smul_eq_mul]
    ring
  have e4 : u ⬝ᵥ α = α ⬝ᵥ Y⁻¹ *ᵥ α := by rw [hu_def, dotProduct_comm]
  rw [← e4]
  rw [e1] at h1
  rw [e2] at h2
  have ht' : 0 < t⁻¹ := inv_pos.2 ht
  have h3 : t⁻¹ ^ 2 * (α ⬝ᵥ Y *ᵥ α) ≤ t⁻¹ * (α ⬝ᵥ α) := by
    have : t⁻¹ ^ 2 * (α ⬝ᵥ Y *ᵥ α) ≤ t⁻¹ ^ 2 * (t * (α ⬝ᵥ α)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
  linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
