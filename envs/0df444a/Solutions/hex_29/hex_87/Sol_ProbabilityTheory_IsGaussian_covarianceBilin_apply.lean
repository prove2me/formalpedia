-- Prove2me | solution 1 for ProbabilityTheory.IsGaussian.covarianceBilin_apply
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:40:04.758301+00:00
-- url     : https://prove2.me/submissions/a423702b-2a59-44a5-b666-b80e114687e0

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.Topology.MetricSpace.MetricSeparated

open MeasureTheory InnerProductSpace NormedSpace WithLp
open scoped ENNReal NNReal Matrix ProbabilityTheory InnerProductSpace MeasureTheory

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

nonrec
theorem solution [IsGaussian μ] [SecondCountableTopology E] [CompleteSpace E]
    (x y : E) :
    covarianceBilin μ x y = ∫ z, ⟪x, z - μ[id]⟫_ℝ * ⟪y, z - μ[id]⟫_ℝ ∂μ := by
  exact covarianceBilin_apply (IsGaussian.memLp_two_id) x y
