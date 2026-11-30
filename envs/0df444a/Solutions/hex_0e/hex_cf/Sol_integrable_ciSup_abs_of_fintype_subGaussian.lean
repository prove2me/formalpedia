-- Prove2me | solution 1 for integrable_ciSup_abs_of_fintype_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:17.674671+00:00
-- url     : https://prove2.me/submissions/bc5030bd-57e2-4a31-8aab-c89fc7e49877

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable
import Theorems.hex_4f.hex_6e.Thm_integrable_ciSup_abs_of_fintype

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {Y : ι → Ω → ℝ} {σ_sq : ι → ℝ} {μ : Measure Ω} [IsFiniteMeasure μ]
    (h_sg : ∀ i, IsSubGaussian (Y i) (σ_sq i) μ) :
    Integrable (fun x => ⨆ i, |Y i x|) μ :=
  integrable_ciSup_abs_of_fintype (fun i => (h_sg i).integrable)
