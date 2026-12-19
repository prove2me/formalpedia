-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.selectedDensity_marginal_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:42.590225+00:00
-- url     : https://prove2.me/submissions/7d2d2e1e-d090-40c7-b0a9-9481199005b5

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_70.hex_64.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_operator_mono
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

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

theorem solution {a : X → ℝ} {f : X → HermitianTC E}
    (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) :
    operator (densityIntegral (selectedDensity a f) μ) ≤ operator (densityIntegral f μ) := by
  apply densityIntegral_operator_mono
    (selectedDensity_integrable ha ha0 ha1 hf) hf (selectedDensity_positive ha0 hfp) hfp
  filter_upwards [ha0, ha1, hfp] with x h0 h1 hp
  rw [operator_le_iff_positive_sub]
  change Positive (f x - a x • f x)
  simpa only [sub_smul, one_smul] using hp.smul (sub_nonneg.mpr h1)
