-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.densityIntegral_fiber_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:43.25795+00:00
-- url     : https://prove2.me/submissions/6f190218-e82c-45f7-b432-b33ab8fc96ae

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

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

theorem solution [SFinite μ] [SFinite ν]
    {f : X × Y → HermitianTC E} (hf : Integrable f (μ.prod ν))
    (hp : ∀ᵐ p ∂μ.prod ν, Positive (f p)) :
    Integrable (fun x => densityIntegral (fun y => f (x,y)) ν) μ := by
  have hpp := Measure.ae_ae_of_ae_prod hp
  have hm := aestronglyMeasurable_densityIntegral_right hf.aestronglyMeasurable
    hf.prod_right_ae hpp
  apply hf.norm.integral_prod_left.mono' hm
  filter_upwards [hf.prod_right_ae, hpp] with x hx hpx
  rw [densityIntegral_norm hx hpx]
