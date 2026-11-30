-- Prove2me | solution 1 for hasDerivAt_integral_of_continuousOn_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:24.186584+00:00
-- url     : https://prove2.me/submissions/29bb4ca5-9004-4774-a0a7-1a1d4d9903e9

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory Set
open scoped Topology
variable {α E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution
    [TopologicalSpace α] [BorelSpace α] [T2Space α]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] {K : Set α} (hK : IsCompact K)
    {U : Set ℂ} (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    {F F' : ℂ → α → E}
    (hF : ContinuousOn (fun p : ℂ × α => F p.1 p.2) (U ×ˢ K))
    (hF' : ContinuousOn (fun p : ℂ × α => F' p.1 p.2) (U ×ˢ K))
    (hd : ∀ z ∈ U, ∀ a ∈ K, HasDerivAt (fun w => F w a) (F' z a) z) :
    HasDerivAt (fun z => ∫ a in K, F z a ∂μ) (∫ a in K, F' x a ∂μ) x := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hc : IsCompact (Metric.closedBall x r ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hcont := hF'.mono (Set.prod_mono hball Subset.rfl)
  obtain ⟨M, hM⟩ := hc.bddAbove_image hcont.norm
  have hslice {z : ℂ} (hz : z ∈ U) : ContinuousOn (F z) K :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha => ⟨hz, ha⟩)
  have hslice' {z : ℂ} (hz : z ∈ U) : ContinuousOn (F' z) K :=
    hF'.comp (continuous_const.prodMk continuous_id).continuousOn (fun a ha => ⟨hz, ha⟩)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ.restrict K) (F := F) (F' := F') (bound := fun _ => M)
    (Metric.closedBall_mem_nhds x hr) ?_ ((hslice hx).integrableOn_compact hK)
    ((hslice' hx).integrableOn_compact hK).aestronglyMeasurable ?_
    (integrableOn_const hK.measure_ne_top) ?_).2
  · filter_upwards [hU.eventually_mem hx] with z hz
    exact ((hslice hz).integrableOn_compact hK).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    intro z hz
    exact hM (mem_image_of_mem (fun p : ℂ × α => ‖F' p.1 p.2‖)
      (show (z, a) ∈ Metric.closedBall x r ×ˢ K from ⟨hz, ha⟩))
  · filter_upwards [ae_restrict_mem hK.measurableSet] with a ha
    intro z hz
    exact hd z (hball hz) a ha
