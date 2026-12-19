-- Prove2me | solution 1 for CVQKD.Amplitude.actualCanonical_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:46.124421+00:00
-- url     : https://prove2.me/submissions/0aa05f5c-ee0c-4244-be8f-0f1db752019d

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_86.hex_33.Def_CVQKD_Operator_RadialPushforward
import Definitions.hex_62.hex_1a.Def_CVQKD_Operator_SectorDefect
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Theorems.hex_34.hex_ef.Thm_CVQKD_Amplitude_finiteFrame_reconstruction
import Theorems.hex_eb.hex_ea.Thm_CVQKD_Amplitude_gaussianCoefficient_pos
import Theorems.hex_e5.hex_0e.Thm_CVQKD_Invariant_fixed_vector_mem_pairCutoff
import Theorems.hex_0a.hex_0e.Thm_CVQKD_Operator_normalizedGaussianDomination
import Theorems.hex_47.hex_c4.Thm_CVQKD_Operator_normalizedOperator_eq_full_mixture
import Theorems.hex_ba.hex_e5.Thm_CVQKD_Operator_truncatedOperator_cutoff_commutation
import Theorems.hex_f8.hex_28.Thm_CVQKD_Purification_canonicalVector_fixed
import Theorems.hex_d3.hex_ff.Thm_CVQKD_Purification_canonicalVector_total_support
import Theorems.hex_f9.hex_a0.Thm_CVQKD_Purification_inputCanonical_norm_sq
import Theorems.hex_1c.hex_4c.Thm_CVQKD_VirtualSymmetry_normalizedMeasure_probability

noncomputable section

section
/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution

private theorem normalizedOperator_cutoff_commutation (n : ℕ) (hn : 4 ≤ n)
    (K : ℕ) {η : ℝ} (hη1 : η < 1) :
    normalizedOperator n η ∘L pairCutoffProjection n K =
      pairCutoffProjection n K ∘L normalizedOperator n η := by
  simp only [normalizedOperator, smul_comp, comp_smul]
  rw [truncatedOperator_cutoff_commutation n hn K hη1]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
end CVQKD.Amplitude
end

/-! Finite-frame reconstruction for the actual flagged-twirl canonical
purification and the original full normalized Gaussian family. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace ContinuousLinearMap
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant CVQKD.Fock CVQKD.Resolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (hn : 4 ≤ n) (K : ℕ) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (herr : errorBound n K η < 1)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (ht : (trace ρ).re ≤ 1) :
    ∃ h : PhysicalSpace n, h ∈ pairCutoff n K ∧
      normalizedOperator n η h = canonicalVector n K (inputMarginal n K ρ) ∧
      MemLp (fun Λ => inner ℂ (normalizedCoherent n Λ) h) 2 (normalizedMeasure n η) ∧
      Integrable (fun Λ => inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ)
        (normalizedMeasure n η) ∧
      (∫ Λ, inner ℂ (normalizedCoherent n Λ) h • normalizedCoherent n Λ
        ∂normalizedMeasure n η) = canonicalVector n K (inputMarginal n K ρ) ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) =
        (inner ℂ h (normalizedOperator n η h)).re ∧
      (∫ Λ, ‖inner ℂ (normalizedCoherent n Λ) h‖ ^ 2 ∂normalizedMeasure n η) ≤
        deFinettiCoefficient n K η := by
  let := normalizedMeasure_probability n hn hη0 hη1
  have hm := aestronglyMeasurable_fullCoherent n hn hη1
  have hψ := fixed_vector_mem_pairCutoff n (by omega) K
    (canonicalVector n K (inputMarginal n K ρ))
    (canonicalVector_fixed n K (inputMarginal_positive n K ρ hρ))
    (canonicalVector_total_support n K _)
  have hdom := (normalizedGaussianDomination n hn K hη0 hη1 herr).2.2.2.2.2.1
  obtain ⟨h, hmem, he, _hnorm, _hai, hasi, hvi, hre, hen, hbound⟩ :=
    finiteFrame_reconstruction (pairCutoff n K) (normalizedCoherent n) hm
      (ae_norm_fullCoherent n hn hη1) (normalizedOperator n η)
      (normalizedOperator_eq_full_mixture n hn hη0 hη1)
      (gaussianCoefficient_pos n hn K hη0 hη1 herr)
      (normalizedOperator_cutoff_commutation n hn K hη1) hdom hψ
  refine ⟨h, hmem, he, (memLp_two_iff_integrable_sq_norm (hm.inner aestronglyMeasurable_const)).mpr hasi,
    hvi, hre, hen, ?_⟩
  rw [inputCanonical_norm_sq n K ρ hρ hs] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left ht
    (gaussianCoefficient_pos n hn K hη0 hη1 herr).le).trans_eq (mul_one _))
