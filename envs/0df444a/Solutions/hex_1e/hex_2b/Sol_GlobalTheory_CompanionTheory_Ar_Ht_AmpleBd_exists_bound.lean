-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:11:33.814023+00:00
-- url     : https://prove2.me/submissions/1a843bbb-a427-49d9-bea9-26e2e2ef6d71

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_37.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_continuous_bnorm
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
theorem _root_.solution (B : HermLine ι) (hB : IsSmoothHerm B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      |Real.log (B.h z) - ∑ k, (B.a k : ℝ) * Real.log (bnorm z k)| ≤ C := by
  set S : Set ((Σ k, ι k) → ℂ) := {z | ∀ k, bnorm z k = 1} with hS
  have hcl : IsClosed S := by
    simp only [hS, Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_eq (continuous_bnorm k) continuous_const
  have hsub : S ⊆ Metric.closedBall 0 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    rintro ⟨k, i⟩
    exact (norm_le_bnorm z k i).trans (hz k).le
  have hcpt : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hcl hsub
  have hmc : ∀ z ∈ S, ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 := by
    intro z hz k
    by_contra hn
    push_neg at hn
    have := hz k
    simp [bnorm, hn] at this
  have hcont : ContinuousOn (fun z => Real.log (B.h z)) S :=
    (ContDiffOn.continuousOn hB |>.mono fun z hz => hmc z hz).log fun z hz => (B.pos z (hmc z hz)).ne'
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have hb : ∀ k, 0 < bnorm z k := fun k => bnorm_pos (hz k)
  set c : K → ℂ := fun k => (((bnorm z k)⁻¹ : ℝ) : ℂ) with hc
  have hcn : ∀ k, ‖c k‖ = (bnorm z k)⁻¹ := fun k => by
    simp only [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hb k))]
  have hc0 : ∀ k, c k ≠ 0 := fun k => by
    rw [← norm_pos_iff, hcn]
    exact inv_pos.2 (hb k)
  have hz' : (fun p => c p.1 * z p) ∈ S := fun k => by
    rw [bnorm_smul, hcn, inv_mul_cancel₀ (hb k).ne']
  have h1 := hC _ hz'
  rw [B.smul c z hc0, Real.norm_eq_abs] at h1
  have hprod : (∏ k, ‖c k‖ ^ B.a k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hc0 k))
  have hzpos := B.pos z hz
  rw [Real.log_mul hprod hzpos.ne',
    Real.log_prod fun k _ => zpow_ne_zero _ (norm_ne_zero_iff.2 (hc0 k))] at h1
  have h2 : ∑ k, Real.log (‖c k‖ ^ B.a k) = -∑ k, (B.a k : ℝ) * Real.log (bnorm z k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.log_zpow, hcn, Real.log_inv]
    ring
  rw [h2] at h1
  rw [show Real.log (B.h z) - ∑ k, (B.a k : ℝ) * Real.log (bnorm z k) =
    -∑ k, (B.a k : ℝ) * Real.log (bnorm z k) + Real.log (B.h z) by ring]
  exact h1.trans (le_max_left _ _)
end GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
