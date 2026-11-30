-- Prove2me | solution 1 for subGaussianPsi2Norm_le_maxSubGaussianPsi2Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:43:12.225166+00:00
-- url     : https://prove2.me/submissions/7a38513f-b5a0-4188-a0cf-3c0ac238dca4

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} {X : Fin n → Ω → ℝ} {μ : Measure Ω}
    (i : Fin n) :
    subGaussianPsi2Norm (X i) μ ≤ maxSubGaussianPsi2Norm X μ := by
  classical
  unfold maxSubGaussianPsi2Norm
  rw [dif_pos (show (Finset.univ : Finset (Fin n)).Nonempty from
    ⟨i, Finset.mem_univ i⟩)]
  exact Finset.le_sup' (f := fun i => subGaussianPsi2Norm (X i) μ) (Finset.mem_univ i)
