-- Prove2me | solution 1 for FiniteEnergyPlane.Lp_ae_eq_of_tendsto_of_ae_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:08:13.060937+00:00
-- url     : https://prove2.me/submissions/c11d88e0-12e0-41a2-826c-18ce3440bfa9

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Filter Topology
open scoped ENNReal

/-- An `L^p` limit agrees a.e. with the a.e. pointwise limit of representatives. -/
theorem solution {α X ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [NormedAddCommGroup X] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] (F : ι → Lp X p μ) (y : Lp X p μ) (f : ι → α → X) (h : α → X)
    (hF : Tendsto F l (𝓝 y)) (hFf : ∀ᶠ i in l, (F i : α → X) =ᵐ[μ] f i)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => f i a) l (𝓝 (h a))) : (y : α → X) =ᵐ[μ] h := by
  have hm : TendstoInMeasure μ f l (y : α → X) :=
    (tendstoInMeasure_of_tendsto_Lp hF).congr' hFf EventuallyEq.rfl
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae'
  filter_upwards [hae, hlim] with a h1 h2
  exact tendsto_nhds_unique h1 (h2.comp hns)


