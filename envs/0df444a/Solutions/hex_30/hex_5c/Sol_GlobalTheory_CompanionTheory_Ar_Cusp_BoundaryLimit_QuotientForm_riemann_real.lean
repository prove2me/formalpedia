-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm.riemann_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:06.903137+00:00
-- url     : https://prove2.me/submissions/8928875a-7acc-4c58-a912-cad76c683e8f

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_56.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodLimit
import Definitions.hex_e9.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIsChart
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_be.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIntPreimageOfOrthogonalKernelStatement
import Definitions.hex_a5.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RiemannFormHermitianLatticeStatement
import Definitions.hex_f4.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartQContinuousAtAndLocalSolution
import Theorems.hex_23.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BoundaryLimit_QuotientForm_cst_single
import Theorems.hex_64.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_RiemannLimit_cst_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory.CompanionTheory.Ar.RiemannLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
local notation "κ[" R "]" => Matrix.map R (fun x : ℝ => (x : ℂ))
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
theorem _root_.solution (τ G : Matrix (Fin g) (Fin g) ℂ)
    (hrel : ∀ u u' v v' : Fin g → ℤ, ((cst u + τ *ᵥ cst v) ⬝ᵥ G *ᵥ star (cst u' + τ *ᵥ cst v')).im =
      ((v ⬝ᵥ u' - u ⬝ᵥ v' : ℤ) : ℝ)) :
    ∃ R : Matrix (Fin g) (Fin g) ℝ, G = κ[R] ∧ R * τ.map Complex.im = 1 := by
  have h1 : ∀ i j, (G i j).im = 0 := by
    intro i j
    have h := hrel (Pi.single i 1) (Pi.single j 1) 0 0
    simpa [cst_single, cst_zero] using h
  have h2 : ∀ i j, ∑ k, (G i k).re * (τ k j).im = if i = j then 1 else 0 := by
    intro i j
    have h := hrel (Pi.single i 1) 0 0 (Pi.single j 1)
    simp only [cst_single, cst_zero, mulVec_zero, add_zero, zero_add] at h
    have e : star (τ *ᵥ (Pi.single j 1 : Fin g → ℂ)) = fun k => star (τ k j) := by
      funext k
      simp
    have e2 : ((Pi.single i 1 : Fin g → ℤ) ⬝ᵥ (Pi.single j 1 : Fin g → ℤ)) = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Pi.single_apply, Ne.symm hij]
    have e3 : ∀ k, (G i k * star (τ k j)).im = -((G i k).re * (τ k j).im) := by
      intro k
      simp [Complex.mul_im, h1]
    rw [e, e2, zero_dotProduct, zero_sub, single_one_dotProduct] at h
    simp only [mulVec, dotProduct, Complex.im_sum, e3, Finset.sum_neg_distrib] at h
    split_ifs at h ⊢ with hij
    · simpa using h
    · simpa using h
  refine ⟨G.map Complex.re, ?_, ?_⟩
  · ext i j
    apply Complex.ext <;> simp [h1]
  · ext i j
    simp [Matrix.mul_apply, h2, Matrix.one_apply]
end GlobalTheory.CompanionTheory.Ar.Cusp.BoundaryLimit.QuotientForm
