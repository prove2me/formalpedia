-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.densityIntegral_sub_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:37.531438+00:00
-- url     : https://prove2.me/submissions/42bdd8d2-9eb5-4a9b-a194-e2133286909a

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_d2.hex_76.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_comp
import Theorems.hex_dc.hex_72.Thm_CVQKD_TraceClass_HermitianTC_finiteCompressionNorms_nonempty
import Theorems.hex_53.hex_f8.Thm_CVQKD_TraceClass_HermitianTC_matrixOf_traceNorm
import Theorems.hex_9c.hex_8b.Thm_CVQKD_TraceClass_HermitianTC_norm_eq_sSup_finiteCompressionNorms
import Theorems.hex_1c.hex_d4.Thm_CVQKD_TraceClass_HermitianTC_sandwich_densityIntegral

noncomputable section

/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution {f g : X → HermitianTC E}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) :
    ‖densityIntegral f μ - densityIntegral g μ‖ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [norm_eq_sSup_finiteCompressionNorms]
  apply csSup_le (finiteCompressionNorms_nonempty _)
  rintro r ⟨m, J, rfl⟩
  let : CompleteSpace (HermitianTC (EuclideanSpace ℂ (Fin m))) :=
    FiniteDimensional.complete ℝ _
  let B := J.toContinuousLinearMap.adjoint
  let Φ := sandwichCLM B
  have hfi : Integrable (fun x => Φ (f x)) μ := Φ.integrable_comp hf
  have hgi : Integrable (fun x => Φ (g x)) μ := Φ.integrable_comp hg
  have hpf : ∀ᵐ x ∂μ, Positive (Φ (f x)) :=
    hfp.mono fun _ h => sandwichMap_positive B h
  have hpg : ∀ᵐ x ∂μ, Positive (Φ (g x)) :=
    hgp.mono fun _ h => sandwichMap_positive B h
  have he (h : X → HermitianTC E) (hi : Integrable h μ)
      (hp : ∀ᵐ x ∂μ, Positive (h x)) :
      sandwichMap B (densityIntegral h μ) = ∫ x, Φ (h x) ∂μ := by
    rw [sandwich_densityIntegral B hi hp]
    exact densityIntegral_comp (ContinuousLinearMap.id ℝ _) (Φ.integrable_comp hi)
      (hp.mono fun _ h => sandwichMap_positive B h)
  change (matrixOf (sandwichMap B (densityIntegral f μ - densityIntegral g μ))).traceNorm ≤ _
  rw [matrixOf_traceNorm, map_sub, he f hf hfp, he g hg hgp,
    ← integral_sub hfi hgi]
  calc
    _ ≤ ∫ x, ‖Φ (f x) - Φ (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      apply integral_mono (hfi.sub hgi).norm (hf.sub hg).norm
      intro x
      change ‖Φ (f x) - Φ (g x)‖ ≤ ‖f x - g x‖
      rw [← map_sub]
      exact sandwichMap_contraction B (by simpa [B] using isometry_norm_le J) _
