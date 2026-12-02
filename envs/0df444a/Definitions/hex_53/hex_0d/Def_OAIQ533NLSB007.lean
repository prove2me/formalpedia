-- Prove2me | Definitions.hex_53.hex_0d.Def_OAIQ533NLSB007
-- name    : OAIQ533NLSB007
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:37:33.530332+00:00
-- url     : https://prove2.me/theorems/530d87dd-a056-52db-b526-89ab5b1d1d1f
-- title:
--   Definitions bundle OAIQ533NLSB007 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 46 declarations of OpenAI's Lean: 25 definitions, 1 inductive type or structure and 20 theorems. The definitions and types are `OAI.DefocusingNLS.RadialModeLine`, `OAI.DefocusingNLS.SpectralPenaltyFamily.coefficientSpaceNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.compactDerivativeCoefficientNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil`, `OAI.DefocusingNLS.SpectralPenaltyFamily.observedComplexInverse`, `OAI.DefocusingNLS.SpectralPenaltyFamily.reindex`, `OAI.DefocusingNLS.SpectralPhysicalGaugeLift`, `OAI.DefocusingNLS.cutoffSampledMode`, `OAI.DefocusingNLS.radialMatchedTransportFunction`, `OAI.DefocusingNLS.radialMatchedWeakOperator`, `OAI.DefocusingNLS.radialMatchingMap`, `OAI.DefocusingNLS.radialMatchingTransform`, `OAI.DefocusingNLS.spectralCollarDerivativeWeight`, `OAI.DefocusingNLS.spectralCollarWeight`, `OAI.DefocusingNLS.spectralContinuousCoefficient`, `OAI.DefocusingNLS.spectralContinuousWeight`, `OAI.DefocusingNLS.spectralHarmonicForm`, `OAI.DefocusingNLS.spectralHarmonicJetMultiplier`, `OAI.DefocusingNLS.spectralHarmonicPairDerivatives`, `OAI.DefocusingNLS.spectralHarmonicPairForm`, `OAI.DefocusingNLS.spectralHarmonicPairTraces`, `OAI.DefocusingNLS.spectralHarmonicPairValues`, `OAI.DefocusingNLS.spectralHarmonicPenaltyInverseComplex`, `OAI.DefocusingNLS.spectralLowerOrderOperator`, `OAI.DefocusingNLS.spectralRadialCutoffError`, `OAI.DefocusingNLS.spectralRadialWeightMultiplier`.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Nonlinear_CutoffApproximateMode`, `DefocusingNLS_Nonlinear_CutoffFourierDefect`, `DefocusingNLS_Profile_RadialFreeMatchingWronskian`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialMatchedMultiplierLimit`, `DefocusingNLS_Profile_RadialMatchedWeakOperator`, `DefocusingNLS_Profile_RadialMatchingMap`, `DefocusingNLS_Profile_RadialModeLine`, `DefocusingNLS_Profile_RadialPhysicalPencilLift`, `DefocusingNLS_Profile_RadialProfileSplice`, `DefocusingNLS_Spectrum_SpectralCircularTail`, `DefocusingNLS_Spectrum_SpectralCompactPencil`, `DefocusingNLS_Spectrum_SpectralCompactPencilDerivative`, `DefocusingNLS_Spectrum_SpectralComplexMultiplierLimit`, `DefocusingNLS_Spectrum_SpectralContinuousMultiplier`, `DefocusingNLS_Spectrum_SpectralContinuousWeight`, `DefocusingNLS_Spectrum_SpectralCutoffDerivativeLimit`, `DefocusingNLS_Spectrum_SpectralCutoffWeights`, `DefocusingNLS_Spectrum_SpectralHarmonicForm`, `DefocusingNLS_Spectrum_SpectralHarmonicJetMultiplier`, `DefocusingNLS_Spectrum_SpectralHarmonicPenalty`, `DefocusingNLS_Spectrum_SpectralHarmonicPhase`, `DefocusingNLS_Spectrum_SpectralHarmonicWeightDifference`, `DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier`, `DefocusingNLS_Spectrum_SpectralLowerOrderOperator`, `DefocusingNLS_Spectrum_SpectralObservedComplexLimit`, `DefocusingNLS_Spectrum_SpectralPenaltyComplex`, `DefocusingNLS_Spectrum_SpectralPenaltyFamily`, `DefocusingNLS_Spectrum_SpectralPencilLimit`, `DefocusingNLS_Spectrum_SpectralSmoothCutoff`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`; the bundles `OAIQ533NLSB004` and `OAIQ533NLSB005` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB009` and `OAIQ533NLSB010`; the statements `OAI.DefocusingNLS.radialMatchedCanonicalBoundary_with_det`, `OAI.DefocusingNLS.radialMatchedCanonical_exclusion_with_det`, `OAI.DefocusingNLS.radialMatchedCanonical_no_generalized_mode`, `OAI.DefocusingNLS.radialMatchedClassical_pencil`, `OAI.DefocusingNLS.radialMatchedPhysical_pencil`, `OAI.DefocusingNLS.radialMatchedPhysical_pencil_lift`, `OAI.DefocusingNLS.radialMatchedPhysical_source_pencil`, `OAI.DefocusingNLS.radialMatchedSpectralMode_compact_classification`, `OAI.DefocusingNLS.radialMatchedSpectralMode_re_lt_four`, `OAI.DefocusingNLS.radialMatched_contour_spectral_stability`, `OAI.DefocusingNLS.radialMatched_contour_symmetry_dimensions`, `OAI.DefocusingNLS.radialMatched_eventually_mode_line`, `OAI.DefocusingNLS.radialMatched_no_jordan_compact`, `OAI.DefocusingNLS.radialSpectralMode_physical_source_chain`, `OAI.DefocusingNLS.spectralMatched_caseI`, `OAI.DefocusingNLS.spectralMatched_caseII_boundary_from_flux`, `OAI.DefocusingNLS.spectralMatched_caseII_good_point`, `OAI.DefocusingNLS.spectralMatched_caseII_normalized_boundary`, `OAI.DefocusingNLS.spectralMatched_caseII_oscillatory_bound`, `OAI.DefocusingNLS.spectralMatched_uniform_shell_vanishing`, `OAI.DefocusingNLS.spectralRemote_matched_state_symbol` and `OAI.DefocusingNLS.spectralWeakEquation_robin_C1`; the proofs of `OAI.DefocusingNLS.radialSpectralMode_physical_source_chain`, `OAI.DefocusingNLS.spectralMatched_caseII_boundary_from_flux` and `OAI.DefocusingNLS.spectralMatched_caseII_good_point`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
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
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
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
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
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
import Mathlib.MeasureTheory.Integral.Prod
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
import Mathlib.Order.Interval.Set.Infinite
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
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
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
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFourierDefect
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier transform of the normalized cutoff defect -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem cutoffVelocitySchwartz_apply (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (R : ℝ) (x : E) :
    cutoffVelocitySchwartz χ hχ Q hQ R x = χ x * fderiv ℝ Q (R • x) ((R / 2) • x) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffApproximateMode
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual sampled cutoff profile satisfies the forced mode equation

The smooth stationary-profile premise is explicit. The forcing is the already
constructed three-term cutoff residual, with the same physical normalization.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffSampledMode (L : ℝ) (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (n : frequencyLattice) (t : ℝ) : ℂ :=
  physicalSchwartzCoefficient 1 n (compactDilationFamily χ hχ Q hQ (expandingRadius L t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeMatchingWronskian
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact free logarithmic mismatch at the fixed matching radius. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radialShootingRaw_ne_zero (w : RadialShootingDisk) (r : ℝ)
    (hr : radialShootingR w ≤ r) : radialFreeRaw (radialShootingB w) r ≠ 0 := by
  have hR := (radialShooting_geometry w).2.1
  have hz : 0 ≤ radialShootingZ w := by
    have hh := (ProfileCertificate.disk_coordinates w).2
    dsimp [radialShootingZ]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith [(abs_le.mp hh).1]
  have he : (radialShootingR w)^2/4=radialShootingZ w := freeProfileRadius_sq hz
  exact (ProfileCertificate.disk_free_exterior w (r^2/4) (by
    change radialShootingZ w ≤ r^2/4
    nlinarith)).1

theorem radialFreeMatchingFactor_ne_zero (w : RadialShootingDisk) :
    radialFreeMatchingFactor w ≠ 0 := by
  have hR : (radialShootingR w : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [(radialShooting_geometry w).2.1])
  have hB : (innerBoundaryRadius : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [innerBoundaryRadius_bounds.1])
  have hRawR := radialShootingRaw_ne_zero w (radialShootingR w) le_rfl
  have hRawB := radialShootingRaw_ne_zero w innerBoundaryRadius (radialShooting_geometry w).2.2.2.1
  unfold radialFreeMatchingFactor
  push_cast
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hR))
      (Complex.exp_ne_zero _)) (mul_ne_zero Complex.I_ne_zero (div_ne_zero hR (by norm_num)))) hRawR)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB) (Complex.exp_ne_zero _))
      (radialFreeInner_boundary_ne_zero w)) hRawB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchingMap
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The simultaneous nonlinear boundary-value and logarithmic-slope matching map. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchingTransform (z : ProfileMatchingBall) (e : ℝ)
    (I E : ℂ × ℂ) : ℂ × ℂ :=
  (100*(Complex.exp (radialMatchingNu z e*(Real.log innerBoundaryRadius : ℂ))*E.1-I.1),
    (I.2/I.1-(radialMatchingNu z e*E.1+E.2)/((innerBoundaryRadius : ℂ)*E.1))/
      radialFreeMatchingFactor (profileMatchingParameter z))

noncomputable def radialMatchingMap (n : ℕ) (z : ProfileMatchingBall) : ℂ × ℂ :=
  radialMatchingTransform z (1/((n+radialInnerShootingThreshold : ℕ) : ℝ))
    (radialShootingInnerBoundary n (profileMatchingParameter z))
    (radialShootingExteriorJet (n+radialInnerShootingThreshold) z)

theorem radialMatchingNu_eq (n : ℕ) (z : ProfileMatchingBall) :
    radialMatchingNu z (1/((n+radialInnerShootingThreshold : ℕ) : ℝ))=
      radialShootingNu (n+radialInnerShootingThreshold) z := by
  unfold radialMatchingNu radialShootingNu radialShootingQ
  push_cast
  ring

theorem radialShootingInnerBoundary_ne_zero (n : ℕ) (w : RadialShootingDisk) :
    (radialShootingInnerBoundary n w).1 ≠ 0 := by
  have hi := (radialShootingInnerAmplitude_spec n w).2.2.2.2.1
    innerBoundaryRadius (by rw [radialShootingInnerData_R]; exact ⟨by
      linarith [innerBoundaryRadius_bounds.1],le_rfl⟩)
  have hp : 0 < radialShootingInnerAmplitude n w innerBoundaryRadius := by
    linarith [(radialShootingInnerData n w).lo_lower,hi.1.1]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical inner and outer boundary values and derivatives agree. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchingMap_zero_boundary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    radialShootingExteriorProfile n z innerBoundaryRadius=
      radialShootingInnerComplex n (profileMatchingParameter z) innerBoundaryRadius ∧
    deriv (radialShootingExteriorProfile n z) innerBoundaryRadius=
      deriv (radialShootingInnerComplex n (profileMatchingParameter z)) innerBoundaryRadius := by
  let I := radialShootingInnerBoundary n (profileMatchingParameter z)
  let E := radialShootingExteriorJet (n+radialInnerShootingThreshold) z
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let A := Complex.exp (ν*(Real.log innerBoundaryRadius : ℂ))
  have hI : I.1 ≠ 0 := radialShootingInnerBoundary_ne_zero n (profileMatchingParameter z)
  have hE : E.1 ≠ 0 :=
    ((radialExteriorCanonical_spec hX).2.2 (Real.log innerBoundaryRadius) le_rfl).1
  have hB : (innerBoundaryRadius : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [innerBoundaryRadius_bounds.1])
  have hA : A ≠ 0 := Complex.exp_ne_zero _
  have hv := congrArg Prod.fst hz
  have hd := congrArg Prod.snd hz
  change 100*(Complex.exp (radialMatchingNu z _*(Real.log innerBoundaryRadius : ℂ))*E.1-I.1)=0 at hv
  rw [radialMatchingNu_eq] at hv
  change 100*(A*E.1-I.1)=0 at hv
  have hv' : A*E.1=I.1 := sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (by norm_num))
  change (I.2/I.1-(radialMatchingNu z _*E.1+E.2)/((innerBoundaryRadius : ℂ)*E.1))/
    radialFreeMatchingFactor (profileMatchingParameter z)=0 at hd
  rw [radialMatchingNu_eq] at hd
  have hd' : I.2/I.1=(ν*E.1+E.2)/((innerBoundaryRadius : ℂ)*E.1) :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right (radialFreeMatchingFactor_ne_zero _))
  have hratio : (A/(innerBoundaryRadius : ℂ)*(ν*E.1+E.2))/(A*E.1)=
      (ν*E.1+E.2)/((innerBoundaryRadius : ℂ)*E.1) := by
    field_simp [hA,hB,hE]
  rw [← hratio,hv'] at hd'
  have hd'' : A/(innerBoundaryRadius : ℂ)*(ν*E.1+E.2)=I.2 :=
    (mul_right_cancel₀ (inv_ne_zero hI) hd').symm
  have hder := (radialPhysicalExterior_hasDerivAt ν (n+radialInnerShootingThreshold) _
    innerBoundaryRadius (by linarith [innerBoundaryRadius_bounds.1])
      ((radialExteriorCanonical_spec hX).2.2 (Real.log innerBoundaryRadius) le_rfl).2).deriv
  exact ⟨hv',hder.trans hd''⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialProfileSplice
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A globally differentiable, nonvanishing radial profile from actual matched boundary data. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_differentiable (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : Differentiable ℝ (radialMatchedProfile n z) := by
  obtain ⟨hv,hd⟩ := radialMatchingMap_zero_boundary n z hX hz
  intro r
  rcases lt_trichotomy r innerBoundaryRadius with hr | rfl | hr
  · apply HasDerivAt.differentiableAt
    apply ((radialShootingInner_differentiable n (profileMatchingParameter z) r).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with t ht
    exact ite_eq_left ht.le
  · have hI := (radialShootingInner_differentiable n (profileMatchingParameter z) innerBoundaryRadius).hasDerivAt
    have hE := (radialShootingExteriorProfile_differentiableAt n z hX innerBoundaryRadius le_rfl).hasDerivAt
    rw [hd] at hE
    have hleft : HasDerivWithinAt (radialMatchedProfile n z)
        (deriv (radialShootingInnerComplex n (profileMatchingParameter z)) innerBoundaryRadius)
        (Iic innerBoundaryRadius) innerBoundaryRadius := by
      apply hI.hasDerivWithinAt.congr
      · intro t ht
        exact ite_eq_left ht
      · exact ite_eq_left le_rfl
    have hright : HasDerivWithinAt (radialMatchedProfile n z)
        (deriv (radialShootingInnerComplex n (profileMatchingParameter z)) innerBoundaryRadius)
        (Ici innerBoundaryRadius) innerBoundaryRadius := by
      apply hE.hasDerivWithinAt.congr
      · intro t ht
        rcases (show innerBoundaryRadius ≤ t from ht).eq_or_lt with rfl | ht
        · simpa only [radialMatchedProfile,ite_eq_left le_rfl] using hv.symm
        · exact ite_eq_right ht.not_ge
      · simpa only [radialMatchedProfile,ite_eq_left le_rfl] using hv.symm
    have hh := hleft.union hright
    rw [Iic_union_Ici] at hh
    exact (hh.hasDerivAt (by simp)).differentiableAt
  · apply HasDerivAt.differentiableAt
    apply ((radialShootingExteriorProfile_differentiableAt n z hX r hr.le).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact ite_eq_right ht.not_ge

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted base form, including the harmonic angular derivative. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralHarmonicForm (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R) :
    SpectralHarmonicEnergy ell R →L[ℝ] SpectralHarmonicEnergy ell R →L[ℝ] ℝ :=
  let P := spectralL2Multiplier (radialPressureMeasure R) w.density w.radial_measurable
    w.bound w.radial_bound
  let A := spectralL2Multiplier (spectralAngularMeasure R) w.density w.angular_measurable
    w.bound w.angular_bound
  let V := spectralHarmonicValue ell R
  let D := spectralHarmonicDerivative ell R
  let G := (spectralHarmonicAngularValue ell R).restrictScalars ℝ
  (innerSL ℝ).bilinearComp (P.comp V) V +
    (innerSL ℝ).bilinearComp (P.comp D) D + (innerSL ℝ).bilinearComp (A.comp G) G

theorem spectralHarmonicForm_lower (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (c : ℝ) (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (u : SpectralHarmonicEnergy ell R) : c*‖u‖^2 ≤ spectralHarmonicForm ell R w u u := by
  have hv := spectralL2Multiplier_lower (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound c hcr (spectralHarmonicValue ell R u)
  have hd := spectralL2Multiplier_lower (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound c hcr (spectralHarmonicDerivative ell R u)
  have ha := spectralL2Multiplier_lower (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound c hca (spectralHarmonicAngularValue ell R u)
  rw [spectralHarmonicEnergy_norm_sq,spectralRadialEnergy_norm_sq]
  let P := spectralL2Multiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let A := spectralL2Multiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  change _ ≤ inner ℝ (P (spectralHarmonicValue ell R u)) (spectralHarmonicValue ell R u)+
    inner ℝ (P (spectralHarmonicDerivative ell R u)) (spectralHarmonicDerivative ell R u)+
    inner ℝ (A (spectralHarmonicAngularValue ell R u)) (spectralHarmonicAngularValue ell R u)
  change c*‖spectralRadialValue R (spectralHarmonicRadialForget ell R u)‖^2 ≤ _ at hv
  change c*‖spectralRadialDerivative R (spectralHarmonicRadialForget ell R u)‖^2 ≤ _ at hd
  nlinarith

noncomputable def spectralHarmonicPairForm (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R) :
    SpectralHarmonicPair ell R →L[ℝ] SpectralHarmonicPair ell R →L[ℝ] ℝ :=
  let F := (WithLp.fstL 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)).restrictScalars ℝ
  let S := (WithLp.sndL 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)).restrictScalars ℝ
  (spectralHarmonicForm ell R w).bilinearComp F F +
    (spectralHarmonicForm ell R w).bilinearComp S S

theorem spectralHarmonicPairForm_lower (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (c : ℝ) (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (u : SpectralHarmonicPair ell R) : c*‖u‖^2 ≤ spectralHarmonicPairForm ell R w u u := by
  have hf := spectralHarmonicForm_lower ell R w c hcr hca u.fst
  have hs := spectralHarmonicForm_lower ell R w c hcr hca u.snd
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ ≤ spectralHarmonicForm ell R w u.fst u.fst+spectralHarmonicForm ell R w u.snd u.snd
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralContinuousWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive mass densities yield the coefficients of the harmonic form. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralContinuousWeight (R : ℝ) (q : ℝ → ℝ) (hq : Continuous q)
    (M : ℝ) (hM : ∀ r ∈ Icc 0 R, ‖q r‖ ≤ M) : SpectralHarmonicWeight R where
  density := q
  bound := M
  radial_measurable := hq.aestronglyMeasurable
  angular_measurable := hq.aestronglyMeasurable
  radial_bound := radialPressureMeasure_bound R M q hM
  angular_bound := angular_bound R M q hM

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex linearity of bounded real multiplication, used to preserve the smooth-jet closure. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralL2ComplexMultiplier_ae (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (u : Lp ℂ 2 μ) :
    spectralL2ComplexMultiplier μ q hq M hb u =ᵐ[μ] fun r => q r • u r :=
  spectralL2Weight_ae μ q hq M hb u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexMultiplierLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform radial coefficient convergence gives complex operator-norm
convergence of the multipliers used in the lower-order pencil. -/

open MeasureTheory Set Filter Topology
namespace DefocusingNLS

noncomputable def spectralRadialWeightMultiplier (R : ℝ) (w : SpectralHarmonicWeight R) :
    SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R :=
  spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralContinuousMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous coefficients on the fixed ball, with their actual L²
multipliers and the operator-norm consequence of uniform convergence. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

noncomputable def spectralContinuousCoefficient (R : ℝ) (q : ℝ → ℝ)
    (hq : Continuous q) : SpectralHarmonicWeight R :=
  let hb := isCompact_Icc.bddAbove_image hq.norm.continuousOn
  spectralContinuousWeight R q hq (Classical.choose hb)
    (fun _r hr => Classical.choose_spec hb (mem_image_of_mem _ hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedMultiplierLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass and transport multipliers of the actual matched family. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedTransportFunction (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  (6-2*radialShootingA n)*(r*radialAverage (radialMatchedMassFunction n z) r)

theorem radialMatchedMassFunction_continuous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) : Continuous (radialMatchedMassFunction n z) :=
  (radialMatchedProfile_differentiable n z hX hm).continuous.norm.pow 2

theorem radialMatchedTransportFunction_continuous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) : Continuous (radialMatchedTransportFunction n z) :=
  continuous_const.mul (continuous_id.mul
    (continuous_radialAverage _ (radialMatchedMassFunction_continuous n z hX hm)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPhase
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compatibility of the complete harmonic form with multiplication by i. -/

namespace DefocusingNLS

theorem spectralHarmonicForm_I (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u v : SpectralHarmonicEnergy ell R) :
    spectralHarmonicForm ell R w (Complex.I • u) v =
      -spectralHarmonicForm ell R w u (Complex.I • v) := by
  let V := (spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)
  let D := (spectralRadialDerivative R).comp (spectralHarmonicRadialForget ell R)
  let G := spectralHarmonicAngularValue ell R
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  change inner ℝ (P (V (Complex.I • u))) (V v)+
      inner ℝ (P (D (Complex.I • u))) (D v)+inner ℝ (A (G (Complex.I • u))) (G v)=
    -(inner ℝ (P (V u)) (V (Complex.I • v))+
      inner ℝ (P (D u)) (D (Complex.I • v))+inner ℝ (A (G u)) (G (Complex.I • v)))
  simp only [map_smul,spectralCompatibleInner_I]
  ring

theorem spectralHarmonicPairForm_I (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u v : SpectralHarmonicPair ell R) :
    spectralHarmonicPairForm ell R w (Complex.I • u) v =
      -spectralHarmonicPairForm ell R w u (Complex.I • v) := by
  change spectralHarmonicForm ell R w (Complex.I • u.fst) v.fst+
      spectralHarmonicForm ell R w (Complex.I • u.snd) v.snd=
    -(spectralHarmonicForm ell R w u.fst (Complex.I • v.fst)+
      spectralHarmonicForm ell R w u.snd (Complex.I • v.snd))
  rw [spectralHarmonicForm_I,spectralHarmonicForm_I]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPenalty
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-penalized inverse for the weighted harmonic pair form. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

theorem spectralWeightedPressure_nonneg (R : ℝ) (w : SpectralHarmonicWeight R)
    (hw : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (u : SpectralRadialL2 R) :
    0 ≤ inner ℝ (spectralWeightedPressure R w p hpm hpb u) u := by
  have hn : ∀ᵐ r ∂radialPressureMeasure R, (0 : ℝ) ≤ w.density r*p r := by
    filter_upwards [hw,hpn] with r hwr hpr
    exact mul_nonneg hwr hpr
  simpa only [zero_mul,spectralWeightedPressure] using spectralL2Multiplier_lower (radialPressureMeasure R)
    (fun r => w.density r*p r) (w.radial_measurable.mul hpm) w.bound
    (weightedPressure_bound R w p hpb) 0 hn u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicJetMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Multiplication and the product rule on the ambient harmonic jet space. -/

namespace DefocusingNLS

noncomputable def spectralHarmonicJetMultiplier (R : ℝ) (w d : SpectralHarmonicWeight R) :
    SpectralHarmonicJet R →L[ℂ] SpectralHarmonicJet R :=
  let X := WithLp.fstL 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)
  let V := (WithLp.fstL 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).comp X
  let D := (WithLp.sndL 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).comp X
  let G := WithLp.sndL 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let Pd := spectralL2ComplexMultiplier (radialPressureMeasure R) d.density
    d.radial_measurable d.bound d.radial_bound
  let Pa := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  let J := (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialL2 R)
    (SpectralRadialL2 R)).symm.toContinuousLinearMap.comp
      ((P.comp V).prod ((Pd.comp V)+(P.comp D)))
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialJetSpace R)
    (SpectralAngularL2 R)).symm.toContinuousLinearMap.comp (J.prod (Pa.comp G))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSmoothCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Smooth cutoffs on Schwartz functions and their exact L² product identities. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSmoothCutoff_L2 (μ : Measure ℝ) [IsFiniteMeasure μ]
    (q : ℝ → ℝ) (hq : q.HasTemperateGrowth) (hqm : AEStronglyMeasurable q μ)
    (M : ℝ) (hqb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (f : 𝓢(ℝ,ℂ)) :
    spectralL2ComplexMultiplier μ q hqm M hqb
      (BoundedContinuousFunction.toLp 2 μ ℂ (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f))=
    BoundedContinuousFunction.toLp 2 μ ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ (spectralSmoothCutoff q f)) := by
  apply Lp.ext
  filter_upwards [spectralL2ComplexMultiplier_ae μ q hqm M hqb
      (BoundedContinuousFunction.toLp 2 μ ℂ (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f)),
    BoundedContinuousFunction.coeFn_toLp 2 μ ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f),
    BoundedContinuousFunction.coeFn_toLp 2 μ ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ (spectralSmoothCutoff q f))]
    with r hm hf hg
  rw [hm,hf,hg]
  change q r • f r = spectralSmoothCutoff q f r
  simpa only [Complex.real_smul] using (spectralSmoothCutoff_apply q hq f r).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffWeights
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The explicit collar cutoffs as bounded coefficients of the harmonic form. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

noncomputable def spectralCollarWeight (R l ε : ℝ) : SpectralHarmonicWeight R :=
  spectralContinuousWeight R (spectralCollarCutoff l ε)
    (spectralCollarCutoff_temperate l ε).1.continuous 1 (fun r _ => by
      rw [Real.norm_eq_abs,abs_of_nonneg (spectralCollarCutoff_bounds l ε r).1]
      exact (spectralCollarCutoff_bounds l ε r).2)

noncomputable def spectralCollarDerivativeWeight (R l ε : ℝ) (hε : 0 < ε) :
    SpectralHarmonicWeight R :=
  spectralContinuousWeight R (spectralCollarCutoffDerivative l ε)
    (spectralCollarCutoffDerivative_continuous l ε) (spectralTransitionBound/ε)
    (fun r _ => spectralCollarCutoffDerivative_bound spectralTransitionBound
      spectralTransitionBound_deriv l ε r hε)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCutoffDerivativeLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative-error coordinate of a shrinking smooth cutoff tends to zero. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

noncomputable def spectralRadialCutoffError (R l ε : ℝ) (hε : 0 < ε)
    (u : SpectralRadialEnergy R) : SpectralRadialL2 R :=
  let d := spectralCollarDerivativeWeight R l ε hε
  spectralL2ComplexMultiplier (radialPressureMeasure R) d.density d.radial_measurable
    d.bound d.radial_bound (spectralRadialValue R u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicWeightDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform mass-weight convergence controls the complete harmonic base form. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicCoordinate_norms (ell : ℕ) (R : ℝ) (u : SpectralHarmonicEnergy ell R) :
    ‖spectralHarmonicValue ell R u‖ ≤ ‖u‖ ∧
    ‖spectralHarmonicDerivative ell R u‖ ≤ ‖u‖ ∧
    ‖spectralHarmonicAngularValue ell R u‖ ≤ ‖u‖ := by
  have h := spectralHarmonicEnergy_norm_sq ell R u
  rw [spectralRadialEnergy_norm_sq] at h
  change ‖u‖^2=‖spectralHarmonicValue ell R u‖^2+
    ‖spectralHarmonicDerivative ell R u‖^2+‖spectralHarmonicAngularValue ell R u‖^2 at h
  constructor
  · nlinarith [norm_nonneg (spectralHarmonicValue ell R u),norm_nonneg u,
      sq_nonneg ‖spectralHarmonicDerivative ell R u‖,sq_nonneg ‖spectralHarmonicAngularValue ell R u‖]
  constructor
  · nlinarith [norm_nonneg (spectralHarmonicDerivative ell R u),norm_nonneg u,
      sq_nonneg ‖spectralHarmonicValue ell R u‖,sq_nonneg ‖spectralHarmonicAngularValue ell R u‖]
  · nlinarith [norm_nonneg (spectralHarmonicAngularValue ell R u),norm_nonneg u,
      sq_nonneg ‖spectralHarmonicValue ell R u‖,sq_nonneg ‖spectralHarmonicDerivative ell R u‖]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficient hypotheses for the singular pressure limit. All fields concern
the scalar coefficients; the inverse and its convergence are conclusions. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

namespace SpectralPenaltyFamily
variable {R l : ℝ}

def reindex (s : SpectralPenaltyFamily R l) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    SpectralPenaltyFamily R l where
  weight := s.weight ∘ φ
  limitWeight := s.limitWeight
  lower := s.lower
  lower_pos := s.lower_pos
  radial_lower n := s.radial_lower (φ n)
  angular_lower n := s.angular_lower (φ n)
  limit_radial_lower := s.limit_radial_lower
  limit_angular_lower := s.limit_angular_lower
  error := s.error ∘ φ
  error_nonneg n := s.error_nonneg (φ n)
  error_zero := s.error_zero.comp hφ
  radial_error n := s.radial_error (φ n)
  angular_error n := s.angular_error (φ n)
  pressure := s.pressure ∘ φ
  pressure_measurable n := s.pressure_measurable (φ n)
  pressure_bound n := s.pressure_bound (φ n)
  pressure_nonneg n := s.pressure_nonneg (φ n)
  scale := s.scale ∘ φ
  scale_pos n := s.scale_pos (φ n)
  scale_zero := s.scale_zero.comp hφ
  corePressure := s.corePressure
  corePressure_pos := s.corePressure_pos
  pressure_weak f hf := (s.pressure_weak f hf).comp hφ
  pressure_away d hd := by
    obtain ⟨η,hη,hη0,hηb⟩ := s.pressure_away d hd
    exact ⟨η ∘ φ,fun n => hη (φ n),hη0.comp hφ,fun n => hηb (φ n)⟩

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyComplex
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex linearity of the pressure inverse on Riesz-represented loads. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicPenaltyForm_I (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1) (a : ℝ)
    (u v : SpectralHarmonicPair ell R) :
    spectralCoercivePenaltyForm (spectralHarmonicPairForm ell R w)
      (spectralHarmonicFirstValue ell R) (spectralWeightedPressure R w p hpm hpb) a
        (Complex.I • u) v =
    -spectralCoercivePenaltyForm (spectralHarmonicPairForm ell R w)
      (spectralHarmonicFirstValue ell R) (spectralWeightedPressure R w p hpm hpb) a
        u (Complex.I • v) := by
  let V := ((spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)).comp
    (WithLp.fstL 2 ℂ (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R))
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R)
    (fun r => w.density r*p r) (w.radial_measurable.mul hpm) w.bound
    (weightedPressure_bound R w p hpb)
  change spectralHarmonicPairForm ell R w (Complex.I • u) v+
      a⁻¹*inner ℝ (P (V (Complex.I • u))) (V v)=
    -(spectralHarmonicPairForm ell R w u (Complex.I • v)+
      a⁻¹*inner ℝ (P (V u)) (V (Complex.I • v)))
  simp only [spectralHarmonicPairForm_I,map_smul,spectralCompatibleInner_I]
  ring

noncomputable def spectralHarmonicPenaltyInverseComplex (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (c : ℝ) (hc : 0 < c)
    (hcr : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (hca : ∀ᵐ r ∂spectralAngularMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (a : ℝ) (ha : 0 < a) :
    SpectralHarmonicPair ell R →L[ℂ] SpectralHarmonicPair ell R :=
  by
  let B := spectralCoercivePenaltyForm (spectralHarmonicPairForm ell R w)
    (spectralHarmonicFirstValue ell R) (spectralWeightedPressure R w p hpm hpb) a
  have hP := spectralWeightedPressure_nonneg R w
    (hcr.mono (fun _ h => hc.le.trans h)) p hpm hpb hpn
  have hB : IsCoercive B := spectralCoercivePenaltyForm_coercive
    (spectralHarmonicPairForm ell R w) c hc
    (spectralHarmonicPairForm_lower ell R w c hcr hca)
    (spectralHarmonicFirstValue ell R) (spectralWeightedPressure R w p hpm hpb) hP a ha
  exact spectralHermitianInverse (E := SpectralHarmonicPair ell R) B hB
    (spectralHarmonicPenaltyForm_I ell R w p hpm hpb a)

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

noncomputable def observedComplexInverse (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ) : SpectralHarmonicPair ell R →L[ℂ] SpectralRadialObservationSpace R :=
  (spectralHarmonicObservation ell R hR).comp
    (spectralHarmonicPenaltyInverseComplex ell R (s.weight n) s.lower s.lower_pos
      (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
      (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n))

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

noncomputable def compactPencil (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R :=
  (s.observedComplexInverse ell hR n).comp K

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The lower-order weak operator from volume and boundary observations.
The two real multipliers are the mass and weighted radial flux. The boundary
operator contains the outgoing Robin matrix and its transport correction. -/

open InnerProductSpace
namespace DefocusingNLS

noncomputable def spectralHarmonicPairValues (ell : ℕ) (R : ℝ) :
    SpectralHarmonicPair ell R →L[ℂ] SpectralRadialL2 R × SpectralRadialL2 R :=
  (spectralRadialPairValue R).comp (spectralHarmonicPairForget ell R)

noncomputable def spectralHarmonicPairDerivatives (ell : ℕ) (R : ℝ) :
    SpectralHarmonicPair ell R →L[ℂ] SpectralRadialL2 R × SpectralRadialL2 R :=
  (((spectralRadialDerivative R).comp
    (WithLp.fstL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R))).prod
  ((spectralRadialDerivative R).comp
    (WithLp.sndL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R)))).comp
      (spectralHarmonicPairForget ell R)

noncomputable def spectralHarmonicPairTraces (ell : ℕ) (R : ℝ) (hR : 0 < R) :
    SpectralHarmonicPair ell R →L[ℂ] ℂ × ℂ :=
  (spectralRadialPairTrace R hR).comp (spectralHarmonicPairForget ell R)

noncomputable def spectralLowerOrderOperator (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R :=
  spectralWeakOperator (E := SpectralHarmonicPair ell R) (F := SpectralRadialL2 R)
    (spectralHarmonicPairValues ell R) (spectralHarmonicPairDerivatives ell R)
    (spectralHarmonicPairTraces ell R hR) Q A c ζ B

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakOperator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual mass/transport coefficients in the weak spectral operator. The
remaining boundary input is a convergent outgoing Robin matrix. -/

open Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedWeakOperator (n ell : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R :=
  spectralLowerOrderOperator ell R hR
    (spectralRadialWeightMultiplier R (spectralContinuousCoefficient R
      (radialMatchedMassFunction n z) (radialMatchedMassFunction_continuous n z hX hm)))
    (spectralRadialWeightMultiplier R (spectralContinuousCoefficient R
      (radialMatchedTransportFunction n z) (radialMatchedTransportFunction_continuous n z hX hm)))
    ((6-2*radialShootingA n : ℝ) : ℂ) ζ B

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTailEvaluation_continuous (v : CircularTailSpace) :
    Continuous (circularTailEvaluation v) := v.1.continuous.prodMk v.2.continuous

theorem circularTailEvaluation_norm (v : CircularTailSpace) (t : ℝ) :
    ‖circularTailEvaluation v t‖ ≤ ‖v‖ := by
  exact max_le_max (v.1.norm_coe_le_norm t) (v.2.norm_coe_le_norm t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactness and holomorphy also hold for the constrained limiting pencil. -/

open Filter Topology
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable local instance coefficientSpaceNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalPencilLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact-pencil lifts retaining the actual physical radial functions -/

open Set MeasureTheory
open scoped ContDiff

namespace DefocusingNLS

open ProfileCertificate

structure SpectralPhysicalGaugeLift (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q F G : ℝ → ℂ) where
  first : ℝ → ℂ
  second : ℝ → ℂ
  first_c2 : ContDiff ℝ 2 first
  second_c2 : ContDiff ℝ 2 second
  vector : SpectralHarmonicPair ell R
  first_repr : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR vector.fst r = first r
  second_repr : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR vector.snd r = second r
  physical : ∀ r, (Q r * (first r + Complex.I * second r),
    star (Q r) * (first r - Complex.I * second r)) = (F r, G r)

attribute [local irreducible] SpectralPenaltyFamily.compactPencil
  radialMatchedWeakOperator spectralHarmonicObservation spectralFluxBoundary spectralGaugeRobin

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialModeLine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual radial mode lines along converging matched profiles -/

open Filter Topology Set

namespace DefocusingNLS
open ProfileCertificate

def RadialModeLine (n : ℕ) (z : ProfileMatchingBall) (ell N : ℕ) (lam : ℂ) : Prop :=
  ∀ u v : RadialSpectralMode (radialShootingA n)
    (radialShootingB (profileMatchingParameter z)) (n + radialInnerShootingThreshold) N
    (radialMatchedProfile n z) ((ell : ℂ) * (ell + 10)) lam,
    ∃ c : ℂ, ∀ r : ℝ, 0 < r → v.first r = c * u.first r ∧ v.second r = c * u.second r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencilDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter derivatives of finite-power compact pencils. -/

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable local instance compactDerivativeCoefficientNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end


