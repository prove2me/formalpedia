-- Prove2me | Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011
-- name    : OAIQ533NLSB011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:13.393149+00:00
-- url     : https://prove2.me/theorems/d666f11e-c9f3-5243-8449-2c7b864ec4c0
-- title:
--   Definitions bundle OAIQ533NLSB011 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 15 declarations of OpenAI's Lean: 12 definitions and 3 theorems. The definitions and types are `OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil`, `OAI.DefocusingNLS.SpectralPenaltyFamily.observedComplexLimit`, `OAI.DefocusingNLS.SpectralPenaltyFamily.observedRieszLimit`, `OAI.DefocusingNLS.boundedCircularSource`, `OAI.DefocusingNLS.circularCorrectionResolvent`, `OAI.DefocusingNLS.circularFieldBounded`, `OAI.DefocusingNLS.circularFieldOperator`, `OAI.DefocusingNLS.circularFieldParameterSlope`, `OAI.DefocusingNLS.circularInverseCorrection`, `OAI.DefocusingNLS.circularPicard`, `OAI.DefocusingNLS.circularResolvedCorrection`, `OAI.DefocusingNLS.radialMatchedFreePencil`.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: [`DefocusingNLS_Profile_RadialMatchedSimpleKernel`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Profile/RadialMatchedSimpleKernel.lean), [`DefocusingNLS_Spectrum_SpectralAnalyticCorrection`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralAnalyticCorrection.lean), [`DefocusingNLS_Spectrum_SpectralCircularPicard`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCircularPicard.lean), [`DefocusingNLS_Spectrum_SpectralCircularSource`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCircularSource.lean), [`DefocusingNLS_Spectrum_SpectralCompactPencil`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCompactPencil.lean), [`DefocusingNLS_Spectrum_SpectralCorrectionParameter`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCorrectionParameter.lean), [`DefocusingNLS_Spectrum_SpectralFieldOperator`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralFieldOperator.lean), [`DefocusingNLS_Spectrum_SpectralInverseOutgoing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralInverseOutgoing.lean), [`DefocusingNLS_Spectrum_SpectralObservedComplexLimit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralObservedComplexLimit.lean), [`DefocusingNLS_Spectrum_SpectralPenaltyNormLimit`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralPenaltyNormLimit.lean), [`DefocusingNLS_Spectrum_SpectralResolventAnalytic`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralResolventAnalytic.lean).
--
--   **Imports.** It imports the bundles `OAIQ533NLSB009` and `OAIQ533NLSB010` of this split.
--
--   **Imported by** (directly, in this split): the statements `OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_locallyUniform`, `OAI.DefocusingNLS.radialMatchedFreePencil_chain_lift`, `OAI.DefocusingNLS.radialMatchedFreePencil_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedFreePencil_kernel_line` and `OAI.DefocusingNLS.radialMatchedLimit_kernel_slowDeterminant_of_boundary`; the proofs of `OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift`, `OAI.DefocusingNLS.radialMatchedCanonicalBoundary_with_det`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_eventually_simple`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_locallyUniform`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting`, `OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto`, `OAI.DefocusingNLS.radialMatchedCanonical_analytic_neighborhood`, `OAI.DefocusingNLS.radialMatchedCanonical_exclusion_with_det`, `OAI.DefocusingNLS.radialMatchedFreePencil_chain_lift`, `OAI.DefocusingNLS.radialMatchedFreePencil_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedFreePencil_kernel_line`, `OAI.DefocusingNLS.radialMatchedLimit_kernel_slowDeterminant_of_boundary`, `OAI.DefocusingNLS.radialMatchedSpectralMode_compact_classification`, `OAI.DefocusingNLS.radialMatchedSpectralMode_re_lt_four`, `OAI.DefocusingNLS.radialMatched_eventually_mode_line`, `OAI.DefocusingNLS.radialMatched_no_jordan_compact`, `OAI.DefocusingNLS.radialMatched_source_canonical_robin` and `OAI.DefocusingNLS.spectralRemote_matched_state_symbol`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_6e.hex_47.Def_OAIQ533NLSB009
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyNormLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-penalized inverse converges in norm after compact observation,
as required by the constrained compact pencil. -/

open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace DefocusingNLS
namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem observedInverse_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) :
    Tendsto (s.observedInverse ell (hl.trans hlR)) atTop
      (𝓝 (s.observedLimitInverse ell (hl.trans hlR))) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (SpectralHarmonicPair ell R) :=
    spectralHarmonicPair_separable ell R
  refine spectralOperatorNorm_criterion (E := StrongDual ℝ (SpectralHarmonicPair ell R))
    (Z := SpectralRadialObservationSpace R)
    (s.observedInverse ell (hl.trans hlR)) (s.observedLimitInverse ell (hl.trans hlR)) ?_ ?_ ?_
  · intro F hF
    obtain ⟨F₀,_,φ,hφ,hw⟩ := spectralRealHilbert_dual_weak_subsequence F 1 hF
    exact ⟨F₀,φ,hφ,hw⟩
  · intro ns hns F F₀ hF hw
    exact (s.reindex ns hns).observation_tendsto ell hl hlR F F₀ 1 hF
      (fun v => hw (ContinuousLinearMap.apply ℝ ℝ v))
  · intro F F₀ hF hw
    exact spectralHarmonicCoreInverse_weak_input ell R l (hl.trans hlR)
      s.limitWeight s.lower s.lower_pos s.limit_radial_lower s.limit_angular_lower
      F F₀ 1 hF hw

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservedComplexLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex observation operators for the compact-pencil construction. -/

open Set Filter Topology InnerProductSpace
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def observedRieszLimit (s : SpectralPenaltyFamily R l) (ell : ℕ) (hR : 0 < R) :
    SpectralHarmonicPair ell R →L[ℝ] SpectralRadialObservationSpace R :=
  (s.observedLimitInverse ell hR).comp
    (spectralRealRiesz (SpectralHarmonicPair ell R))

theorem observedComplexInverse_pointwise (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) (u : SpectralHarmonicPair ell R) :
    Tendsto (fun n => s.observedComplexInverse ell (hl.trans hlR) n u) atTop
      (𝓝 (s.observedRieszLimit ell (hl.trans hlR) u)) := by
  exact spectralRieszObservation_pointwise (E := SpectralHarmonicPair ell R)
    (Z := SpectralRadialObservationSpace R) _ _ (s.observedInverse_tendsto ell hl hlR) u

noncomputable def observedComplexLimit (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) : SpectralHarmonicPair ell R →L[ℂ] SpectralRadialObservationSpace R :=
  spectralComplexLimit (E := SpectralHarmonicPair ell R)
    (F := SpectralRadialObservationSpace R) (s.observedComplexInverse ell (hl.trans hlR))
    (s.observedRieszLimit ell (hl.trans hlR)) (s.observedComplexInverse_pointwise ell hl hlR)

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencil
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact analytic pencil produced by the weighted pressure inverse. -/

open Filter Topology
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def limitPencil (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R :=
  (s.observedComplexLimit ell hl hlR).comp K

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coupled source fields for the two circular tail equations. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def boundedCircularSource (L C : ℝ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) : CircularTailSpace :=
  let hcont := hN.comp (continuous_id.prodMk (circularTailEvaluation_continuous v))
  (BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (N t (circularTailEvaluation v t)).1)
    hcont.fst (L*‖v‖+C)
    (fun t => (norm_fst_le _).trans (circularSource_bound L C hL N hN0 hLip v t)),
   BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (N t (circularTailEvaluation v t)).2)
    hcont.snd (L*‖v‖+C)
    (fun t => (norm_snd_le _).trans (circularSource_bound L C hL N hN0 hLip v t)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularPicard
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coupled circular tail equation has a unique bounded weighted solution. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularPicard (κ L C : ℝ) (hκ : 0 < κ) (hL : 0 ≤ L)
    (N : ℝ → E₄ → E₄) (hN : Continuous (Function.uncurry N))
    (hN0 : ∀ t, ‖N t 0‖ ≤ C) (hLip : ∀ t z w, ‖N t z-N t w‖ ≤ L*‖z-w‖)
    (v : CircularTailSpace) : CircularTailSpace :=
  circularTail κ hκ (boundedCircularSource L C hL N hN hN0 hLip v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSimpleKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The concrete free compact pencil has a quantitative lower bound on every
fixed complement of a nonzero kernel vector. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedFreePencil (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (s : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z)))
    (ζ : ℂ) : SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R :=
  s.limitPencil ell (radialMatchedCore_radius_pos z) hLR
    (radialMatchedLimitWeakOperator ell z hc R ((radialMatchedCore_radius_pos z).trans hLR)
      ζ (radialMatchedFreeBoundary ell z R ζ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex-linear coefficient operators and their polynomial dependence on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularFieldBounded (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (v : CircularTailSpace) : CircularTailSpace :=
  boundedCircularSource (circularFieldBound νp νm η m ‖q‖) 0
    (circularFieldBound_nonneg νp νm η m ‖q‖)
    (fun t z => circularBoundedField νp νm η m (q t) z)
    ((circularBoundedField_continuous νp νm η m).comp
      ((q.continuous.comp continuous_fst).prodMk continuous_snd))
    (fun t => by rw [circularBoundedField_zero,norm_zero])
    (fun t z w => circularBoundedField_difference νp νm η m hm ‖q‖ (q t)
      (q.norm_coe_le_norm t) z w) v

theorem circularFieldBounded_norm (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (v : CircularTailSpace) :
    ‖circularFieldBounded νp νm η m hm q v‖ ≤ circularFieldBound νp νm η m ‖q‖*‖v‖ := by
  apply max_le
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (circularFieldBound_nonneg νp νm η m ‖q‖) (norm_nonneg v))).2
    intro t
    exact (norm_fst_le _).trans ((circularBoundedField_norm νp νm η m hm ‖q‖ (q t)
      (q.norm_coe_le_norm t) _).trans (mul_le_mul_of_nonneg_left
      (circularTailEvaluation_norm v t) (circularFieldBound_nonneg νp νm η m ‖q‖)))
  · apply (BoundedContinuousFunction.norm_le (mul_nonneg (circularFieldBound_nonneg νp νm η m ‖q‖) (norm_nonneg v))).2
    intro t
    exact (norm_snd_le _).trans ((circularBoundedField_norm νp νm η m hm ‖q‖ (q t)
      (q.norm_coe_le_norm t) _).trans (mul_le_mul_of_nonneg_left
      (circularTailEvaluation_norm v t) (circularFieldBound_nonneg νp νm η m ‖q‖)))

noncomputable def circularFieldOperator (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) : CircularTailSpace →L[ℂ] CircularTailSpace :=
  LinearMap.mkContinuous
    { toFun := circularFieldBounded νp νm η m hm q
      map_add' := by
        intro v w
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro t
          exact congrArg Prod.fst (circularBoundedField_add νp νm η m (q t)
            (circularTailEvaluation v t) (circularTailEvaluation w t))
        · apply BoundedContinuousFunction.ext
          intro t
          exact congrArg Prod.snd (circularBoundedField_add νp νm η m (q t)
            (circularTailEvaluation v t) (circularTailEvaluation w t))
      map_smul' := by
        intro a v
        apply Prod.ext
        · apply BoundedContinuousFunction.ext
          intro t
          exact congrArg Prod.fst (circularBoundedField_smul νp νm η m (q t) a
            (circularTailEvaluation v t))
        · apply BoundedContinuousFunction.ext
          intro t
          exact congrArg Prod.snd (circularBoundedField_smul νp νm η m (q t) a
            (circularTailEvaluation v t)) }
    (circularFieldBound νp νm η m ‖q‖) (circularFieldBounded_norm νp νm η m hm q)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResolventAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted spectral correction resolvent is holomorphic wherever the tail contracts. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularCorrectionResolvent (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (lam : ℂ) :
    CircularTailSpace →L[ℂ] CircularTailSpace :=
  Ring.inverse (1-circularTailCLM κ hκ*
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic forcing gives the actual bounded spectral correction, with its equation and estimate. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularResolvedCorrection (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (lam : ℂ) : CircularTailSpace :=
  circularCorrectionResolvent κ hκ νp νm η m hm q lam (circularTailCLM κ hκ (r lam))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCorrectionParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the actual outgoing correction in its weighted Banach
space. This retains the source term needed for generalized eigenvectors. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace_1_r59376f_1 : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))
noncomputable def circularFieldParameterSlope (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) : CircularTailSpace →L[ℂ] CircularTailSpace :=
  (1 / 2 : ℂ) • (circularFieldOperator (νp - 2) (νm - 2) η m hm q -
      circularFieldOperator (νp + 2) (νm + 2) η m hm q) +
    z • (circularFieldOperator (νp - 2) (νm - 2) η m hm q +
      circularFieldOperator (νp + 2) (νm + 2) η m hm q -
      (2 : ℂ) • circularFieldOperator νp νm η m hm q)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInverseOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The inverse-defined corrections are actual outgoing ODE solutions; their
norm convergence gives convergence of the complete columns. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def circularInverseCorrection (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (r : CircularTailSpace) :
    CircularTailSpace :=
  Ring.inverse (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q)
    (circularTailCLM κ hκ r)

end DefocusingNLS

end OAI
end


