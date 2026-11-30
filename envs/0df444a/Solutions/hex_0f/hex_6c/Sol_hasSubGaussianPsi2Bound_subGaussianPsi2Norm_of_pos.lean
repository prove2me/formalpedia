-- Prove2me | solution 1 for hasSubGaussianPsi2Bound_subGaussianPsi2Norm_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:12.758021+00:00
-- url     : https://prove2.me/submissions/605e4042-4778-4d7b-8ef1-ea1571882c1c

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_60.hex_c1.Thm_hasSubgaussianMGF_of_subGaussianPsi2Norm_le

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hfin : HasFiniteSubGaussianPsi2Norm X μ)
    (hpos : 0 < subGaussianPsi2Norm X μ) :
    HasSubGaussianPsi2Bound X μ (subGaussianPsi2Norm X μ) :=
  ⟨hpos, hasSubgaussianMGF_of_subGaussianPsi2Norm_le hfin le_rfl⟩
