-- Prove2me | Definitions.hex_82.hex_4c.Def_OAIQ533NLS001
-- name    : OAIQ533NLS001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T04:54:15.194168+00:00
-- url     : https://prove2.me/theorems/824c0d25-9b5a-51c3-9497-cf94792eec13
-- title:
--   Definitions bundle OAIQ533NLS001 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 455 declarations of OpenAI's Lean: 119 definitions, 1 inductive type or structure and 335 theorems. The definitions and types are `OAI.DefocusingNLS.ExteriorCertificate.exteriorForm`, `OAI.DefocusingNLS.ExteriorCertificate.firstLeading`, `OAI.DefocusingNLS.ExteriorCertificate.inputS`, `OAI.DefocusingNLS.ExteriorCertificate.inputT`, `OAI.DefocusingNLS.ExteriorCertificate.marginPolynomial`, `OAI.DefocusingNLS.HasRadialExterior`, `OAI.DefocusingNLS.HasRadialOutgoingExpansion`, `OAI.DefocusingNLS.ProfileCertificate.ProfileMatchingBall`, `OAI.DefocusingNLS.ProfileCertificate.centerB`, `OAI.DefocusingNLS.ProfileCertificate.centerZ`, `OAI.DefocusingNLS.ProfileCertificate.profileMatchingParameter`, `OAI.DefocusingNLS.ProfileCertificate.radius`, `OAI.DefocusingNLS.RadialInnerData`, `OAI.DefocusingNLS.RadialInnerOutputSpec`, `OAI.DefocusingNLS.RadialShootingDisk`, `OAI.DefocusingNLS.annularCoefficientProduct`, `OAI.DefocusingNLS.backwardMatrix`, `OAI.DefocusingNLS.backwardProduct`, `OAI.DefocusingNLS.boundedRadialInitialPicard`, `OAI.DefocusingNLS.compactDilationFamily`, `OAI.DefocusingNLS.compactSmoothFamily`, `OAI.DefocusingNLS.coneForm`, `OAI.DefocusingNLS.cutoffGradientCoefficient`, `OAI.DefocusingNLS.cutoffLaplacianCoefficient`, `OAI.DefocusingNLS.cutoffPowerCoefficient`, `OAI.DefocusingNLS.cutoffResidualSchwartz`, `OAI.DefocusingNLS.forwardFormEntry`, `OAI.DefocusingNLS.forwardMatrix`, `OAI.DefocusingNLS.forwardProduct`, `OAI.DefocusingNLS.halfWeighted`, `OAI.DefocusingNLS.hermitianPairForm`, `OAI.DefocusingNLS.homogeneousFourierDilation`, `OAI.DefocusingNLS.innerBoundaryRadius`, `OAI.DefocusingNLS.laguerreCoefficient`, `OAI.DefocusingNLS.laguerreCoefficientIntegral`, `OAI.DefocusingNLS.laguerreIntegrand`, `OAI.DefocusingNLS.laguerreL2`, `OAI.DefocusingNLS.laguerreMoment`, `OAI.DefocusingNLS.laguerreOperator`, `OAI.DefocusingNLS.laguerrePolynomial` and 80 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_AnalyticMatchingColumn`, `DefocusingNLS_Certificates_ComplexPowerBound`, `DefocusingNLS_Certificates_ExteriorFormBounds`, `DefocusingNLS_Certificates_ExteriorFormDeterminant`, `DefocusingNLS_Certificates_ExteriorFormPolynomial`, `DefocusingNLS_Certificates_ExteriorForwardDeterminant`, `DefocusingNLS_Certificates_ExteriorHermitianDisk`, `DefocusingNLS_Certificates_ExteriorLeadingCoefficient`, `DefocusingNLS_Certificates_ExteriorPolynomial`, `DefocusingNLS_Certificates_ExteriorPolynomialDegree`, `DefocusingNLS_Certificates_ExteriorPolynomialInequalities`, `DefocusingNLS_Certificates_ExteriorPositiveEvaluation`, `DefocusingNLS_Certificates_ExteriorQuotientBounds`, `DefocusingNLS_Certificates_ExteriorSlowCone`, `DefocusingNLS_Certificates_ForwardConeTransport`, `DefocusingNLS_Certificates_ForwardHermitianForm`, `DefocusingNLS_Certificates_ForwardMatching`, `DefocusingNLS_Certificates_FreeMatching`, `DefocusingNLS_Certificates_HermitianBoundaryForm`, `DefocusingNLS_Certificates_HomotopyCone`, `DefocusingNLS_Certificates_LaguerreHilbert`, `DefocusingNLS_Certificates_LaguerreIntegral`, `DefocusingNLS_Certificates_LaguerreOrthogonality`, `DefocusingNLS_Certificates_LaguerrePolynomial`, `DefocusingNLS_Certificates_LaguerreProjection`, `DefocusingNLS_Certificates_MatchingBoundary`, `DefocusingNLS_Certificates_MatchingColumns`, `DefocusingNLS_Certificates_MatchingHomotopy`, `DefocusingNLS_Certificates_NormalizedMatchingColumns`, `DefocusingNLS_Certificates_NormalizedTailHolomorphy`, `DefocusingNLS_Certificates_PolynomialProjection`, `DefocusingNLS_Certificates_RegularizedSlowSolution`, `DefocusingNLS_Certificates_ShiftedSlowGrowth`, `DefocusingNLS_Certificates_ShiftedSlowSolution`, `DefocusingNLS_Certificates_TailCone`, `DefocusingNLS_Linear_HomogeneousAnnulusScaling`, `DefocusingNLS_Linear_HomogeneousDilation`, `DefocusingNLS_Linear_HomogeneousYLocalization`, `DefocusingNLS_Linear_LocalizationFatou`, `DefocusingNLS_Linear_LocalizationFourierEnergy`, `DefocusingNLS_Linear_LocalizationWeightComparison`, `DefocusingNLS_Linear_SchwartzAnnulusSampling`, `DefocusingNLS_Linear_SchwartzCompactContinuity`, `DefocusingNLS_Linear_SchwartzPeriodization`, `DefocusingNLS_Linear_SchwartzSamplingJetBound`, `DefocusingNLS_Linear_SchwartzSobolevLocalization`, `DefocusingNLS_Nonlinear_CutoffFamilyContinuity`, `DefocusingNLS_Nonlinear_CutoffFiniteJets`, `DefocusingNLS_Nonlinear_CutoffResidualCoefficients`, `DefocusingNLS_Nonlinear_CutoffResidualJets`, `DefocusingNLS_Nonlinear_CutoffResidualSampling`, `DefocusingNLS_Nonlinear_CutoffResidualScaling`, `DefocusingNLS_Nonlinear_OddPowerNonlinearity`, `DefocusingNLS_Profile_NormalizedSlowCone`, `DefocusingNLS_Profile_NormalizedSlowDerivative`, `DefocusingNLS_Profile_NormalizedSlowTail`, `DefocusingNLS_Profile_ProfileCertificateRecipe`, `DefocusingNLS_Profile_ProfileProductMatching`, `DefocusingNLS_Profile_ProfileQuotientContinuity`, `DefocusingNLS_Profile_RadialBoundaryGap`, `DefocusingNLS_Profile_RadialBoundaryGeometry`, `DefocusingNLS_Profile_RadialClampedPhase`, `DefocusingNLS_Profile_RadialDirichletEquation`, `DefocusingNLS_Profile_RadialDirichletKernel`, `DefocusingNLS_Profile_RadialDirichletLinearity`, `DefocusingNLS_Profile_RadialExteriorCanonical`, `DefocusingNLS_Profile_RadialExteriorErrorField`, `DefocusingNLS_Profile_RadialExteriorExpansion`, `DefocusingNLS_Profile_RadialExteriorExpansionEquation`, `DefocusingNLS_Profile_RadialExteriorJetLimit`, `DefocusingNLS_Profile_RadialExteriorOutgoing`, `DefocusingNLS_Profile_RadialExteriorPolynomial`, `DefocusingNLS_Profile_RadialExteriorShootingData`, `DefocusingNLS_Profile_RadialExteriorShootingFamily`, `DefocusingNLS_Profile_RadialExteriorUnweight`, `DefocusingNLS_Profile_RadialFreeAnnulus`, `DefocusingNLS_Profile_RadialFreeComponents`, `DefocusingNLS_Profile_RadialFreeInitialExistence`, `DefocusingNLS_Profile_RadialFreeInitialField`, `DefocusingNLS_Profile_RadialFreePhysicalNormalization`, `DefocusingNLS_Profile_RadialFreeShootingData`, `DefocusingNLS_Profile_RadialFreeShortBounds`, `DefocusingNLS_Profile_RadialFreeSlowEquation`, `DefocusingNLS_Profile_RadialFreeTaylor`, `DefocusingNLS_Profile_RadialGreenOperator`, `DefocusingNLS_Profile_RadialInitialValueExistence`, `DefocusingNLS_Profile_RadialInitialValueMap`, `DefocusingNLS_Profile_RadialInnerFixedPoint`, `DefocusingNLS_Profile_RadialInnerOutput`, `DefocusingNLS_Profile_RadialInnerShootingData`, `DefocusingNLS_Profile_RadialInnerShootingFamily`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialPaperRadius`, `DefocusingNLS_Profile_RadialPhase`, `DefocusingNLS_Profile_RadialPolarDerivative`, `DefocusingNLS_Profile_RadialPotentialDifference`, `DefocusingNLS_Profile_RadialScalarLargePower`, `DefocusingNLS_Profile_RadialShootingContinuity`, `DefocusingNLS_Profile_RadialShootingEquation`, `DefocusingNLS_Profile_RadialTruncatedNonlinearity`, `DefocusingNLS_Profile_RadialVelocityBounds`, `DefocusingNLS_Profile_RadialVelocityEquation`, `DefocusingNLS_Profile_RadialVolterraCalculus`, `DefocusingNLS_Profile_RadialVolterraWeight`, `DefocusingNLS_Profile_RadianFourierContinuity`, `DefocusingNLS_Profile_SlowAdjacentParameter`, `DefocusingNLS_Profile_SlowAsymptoticBound`, `DefocusingNLS_Profile_SlowBoundaryEquation`, `DefocusingNLS_Profile_SlowEulerDerivative`, `DefocusingNLS_Profile_SlowEulerDifferentialEquation`, `DefocusingNLS_Profile_SlowEulerEquation`, `DefocusingNLS_Profile_SlowGrowth`, `DefocusingNLS_Profile_SlowHigherDerivatives`, `DefocusingNLS_Profile_SlowIntegralIdentification`, `DefocusingNLS_Profile_SlowJetUniqueness`, `DefocusingNLS_Profile_SlowKernelDerivative`, `DefocusingNLS_Profile_SlowKernelDomination`, `DefocusingNLS_Profile_SlowKernelEndpoint`, `DefocusingNLS_Profile_SlowKernelIntegrability`, `DefocusingNLS_Profile_SlowKummerEquation`, `DefocusingNLS_Profile_SlowLaguerreDecay`, `DefocusingNLS_Profile_SlowLaguerreRecurrence`, `DefocusingNLS_Profile_SlowLaguerreTail`, `DefocusingNLS_Profile_SlowLaplaceRepresentation`, `DefocusingNLS_Profile_SlowMatchingColumns`, `DefocusingNLS_Profile_SlowPositiveRay`, `DefocusingNLS_Profile_SlowRecurrenceBridge`, `DefocusingNLS_Profile_SlowShiftEquation`, `DefocusingNLS_Profile_SlowSlitDomination`, `DefocusingNLS_Profile_SlowSlitKernel`, `DefocusingNLS_Profile_SlowSpatialBoundary`, `DefocusingNLS_Profile_SlowSpatialDifferentiability`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLS005`, `OAIQ533NLS006` and `OAIQ533NLS007`; the statement `OAI.DefocusingNLS.BoundaryCertificate.evaluated_boundary_cones_pos`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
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
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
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
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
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

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Algebra in the free exterior matching problem

The finite-dimensional cone identity in
*Stable self-similar blowup for a supercritical defocusing Schrödinger equation
on the torus* (September 2026), Lemma `free:laguerre`, follows algebraically
from the Laguerre recurrence.
-/

open Filter Topology

namespace DefocusingNLS

/-- The real cone form in equation `free:cone-form`. -/
noncomputable def coneForm (M : ℝ) (s B C : ℂ) : ℝ :=
  M / 2 * Complex.normSq B + (s * star B * C).re

/-- The Laguerre recurrence implies its exact cone increment. -/
theorem coneForm_increment (M : ℝ) (s t B C g : ℂ)
    (hs : s.re = 0)
    (hrec : t * g = -(M : ℂ) * (B - g) - s * C) :
    coneForm M s (B - g) (C - (B - g)) - coneForm M s B C =
      (t.re - M / 2) * Complex.normSq g := by
  have hr := congrArg Complex.re hrec
  have hi := congrArg Complex.im hrec
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, hs,
    zero_mul, zero_sub, zero_add] at hr hi
  simp only [coneForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hs,
    zero_mul, zero_sub, zero_add]
  linear_combination -g.re * hr - g.im * hi

/-- The cone increments past index three are nonnegative in the counting half-plane. -/
theorem mode_increment_nonneg (σ : ℝ) (n : ℕ) (g : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hn : 3 ≤ n) :
    0 ≤ (σ + n - 5 / 2) * Complex.normSq g := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hweight : 0 ≤ σ + n - 5 / 2 := by linarith
  exact mul_nonneg hweight (Complex.normSq_nonneg g)

/-- Completing the square identifies the cone with the tail disk. -/
theorem coneForm_square_identity (M : ℝ) (s B C : ℂ) :
    Complex.normSq ((M : ℂ) * B + s * C) - Complex.normSq (s * C) =
      2 * M * coneForm M s B C := by
  simp only [coneForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- A strictly negative cone form implies both a nonzero denominator and the
strict disk bound used in Lemma `free:cone`. The purely imaginary specialization
`s = h * I * Z` has disk center `-s / M` and radius `Z / M`. -/
theorem tail_disk_of_negative_cone (M : ℝ) (s B C : ℂ)
    (hM : 0 < M) (hcone : coneForm M s B C < 0) :
    C ≠ 0 ∧ Complex.normSq (B / C + s / (M : ℂ)) <
      Complex.normSq (s / (M : ℂ)) := by
  have hC : C ≠ 0 := by
    intro hzero
    have hn := Complex.normSq_nonneg B
    simp only [hzero, coneForm, mul_zero, Complex.zero_re, add_zero] at hcone
    nlinarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hnegative : 2 * M * coneForm M s B C < 0 :=
    mul_neg_of_pos_of_neg (by linarith) hcone
  have hdisk : Complex.normSq ((M : ℂ) * B + s * C) < Complex.normSq (s * C) := by
    linarith [coneForm_square_identity M s B C]
  refine ⟨hC, ?_⟩
  have hquot : B / C + s / (M : ℂ) =
      ((M : ℂ) * B + s * C) / ((M : ℂ) * C) := by
    field_simp [hC, hMc]
  have hcenter : s / (M : ℂ) = s * C / ((M : ℂ) * C) := by
    field_simp [hC, hMc]
  rw [hquot, hcenter, Complex.normSq_div, Complex.normSq_div]
  exact div_lt_div_of_pos_right hdisk (Complex.normSq_pos.mpr (mul_ne_zero hMc hC))

/-- Increasing cone forms that tend to zero are nonpositive; one nonzero
positive-weight increment makes the initial cone strictly negative. -/
theorem negative_of_increasing_tail {p : ℕ → ℝ} (K : ℕ)
    (hlimit : Tendsto p atTop (𝓝 0))
    (hinc : ∀ n, K ≤ n → p n ≤ p (n + 1))
    (hstrict : ∃ n, K ≤ n ∧ p n < p (n + 1)) : p K < 0 := by
  have hmono : Monotone (fun n => p (n + K)) := by
    apply monotone_nat_of_le_succ
    intro n
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      hinc (n + K) (Nat.le_add_left K n)
  have hzero (n : ℕ) : p (n + K) ≤ 0 :=
    hmono.ge_of_tendsto (hlimit.comp (tendsto_add_atTop_nat K)) n
  obtain ⟨n, hn, hstrict⟩ := hstrict
  have hKn : p K ≤ p n := by
    simpa [Nat.sub_add_cancel hn] using hmono (Nat.zero_le (n - K))
  have hnzero : p (n + 1) ≤ 0 := by
    simpa [Nat.sub_add_cancel (show K ≤ n + 1 by omega)] using hzero (n + 1 - K)
  exact lt_of_le_of_lt hKn (lt_of_lt_of_le hstrict hnzero)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingColumns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Division-free backward matching

The tail recurrences imply the matrix identity in Lemma `free:columns` of
*Stable self-similar blowup for a supercritical defocusing Schrödinger equation
on the torus* (September 2026), including at zeros of the Pochhammer factor.
-/

open Matrix

namespace DefocusingNLS

/-- One backward step, with `t = q + n` and `d = t - M`. -/
noncomputable def backwardMatrix (M s t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t - M - s, -s; t, t]

/-- The ordered product `F₀ ⋯ Fₖ₋₁`. -/
noncomputable def backwardProduct (M s q : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => backwardProduct M s q k * backwardMatrix M s (q + k)

/-- The backward recurrence requires no division by `t` or `t - M`. -/
theorem backwardMatrix_step (M s t B C B' C' : ℂ)
    (hB : (t - M) * B' = t * B + s * C)
    (hC : C' = C - B') :
    backwardMatrix M s t *ᵥ ![B', C'] = t • ![B, C] := by
  ext i
  fin_cases i
  · simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hC]
    linear_combination hB
  · simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hC]
    ring

/-- Multiplication of the division-free recurrences gives precisely the
Pochhammer factor, including at its zeros. -/
theorem backwardProduct_apply (M s q : ℂ) (B C : ℕ → ℂ)
    (hB : ∀ n, (q + n - M) * B (n + 1) = (q + n) * B n + s * C n)
    (hC : ∀ n, C (n + 1) = C n - B (n + 1)) (k : ℕ) :
    backwardProduct M s q k *ᵥ ![B k, C k] =
      (ascPochhammer ℂ k).eval q • ![B 0, C 0] := by
  induction k with
  | zero => simp [backwardProduct]
  | succ k ih =>
    rw [backwardProduct, ← Matrix.mulVec_mulVec,
      backwardMatrix_step M s (q + k) _ _ _ _ (hB k) (hC k),
      Matrix.mulVec_smul, ih, smul_smul, ascPochhammer_succ_eval]
    rw [mul_comm (q + k)]

/-- In the relevant half-plane the only Pochhammer zero is `q = 0`. -/
theorem pochhammer_zero_iff (q : ℂ) (k : ℕ) (hk : 0 < k)
    (hq : -1 < q.re) : (ascPochhammer ℂ k).eval q = 0 ↔ q = 0 := by
  constructor
  · intro h
    obtain ⟨n, _, hn⟩ := (ascPochhammer_eval_eq_zero_iff k q).mp h
    have hre := congrArg Complex.re hn
    simp only [Complex.natCast_re, Complex.neg_re] at hre
    have hnlt : (n : ℝ) < 1 := by linarith
    have hnzero : n = 0 := by
      have : n < 1 := by exact_mod_cast hnlt
      omega
    simpa [hnzero] using hn.symm
  · rintro rfl
    exact ascPochhammer_ne_zero_eval_zero ℂ hk.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RegularizedSlowSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The regularized integral defining the outgoing slow solution

The integral in Lemma `free:slow`, specialized to integer `m`, subtracts a
constant from the bracket to remove one order of the endpoint singularity.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

noncomputable section

def regularizingBracket (r x u : ℂ) : ℂ := (1 + u / x) ^ r - 1

theorem hasDerivAt_regularizingBracket (r x : ℂ) :
    HasDerivAt (regularizingBracket r x) (r / x) 0 := by
  change HasDerivAt (fun u : ℂ => (1 + u / x) ^ r - 1) (r / x) 0
  have h : HasDerivAt (fun u : ℂ => 1 + u / x) (1 / x) 0 :=
    ((hasDerivAt_id 0).div_const x).const_add 1
  simpa only [zero_div, zero_mul, add_zero, Complex.one_cpow, one_mul, mul_one,
    div_eq_mul_inv] using
    (h.cpow_const (c := r)
      (by simp : (1 + (0 : ℂ) / x) ∈ Complex.slitPlane)).sub_const 1

/-- The precise endpoint cancellation needed before proving integrability. -/
theorem regularizingBracket_isBigO (r x : ℂ) :
    regularizingBracket r x =O[𝓝 0] (fun u : ℂ => u) := by
  change (fun u : ℂ => (1 + u / x) ^ r - 1) =O[𝓝 0] (fun u : ℂ => u)
  simpa only [regularizingBracket, zero_div, add_zero, Complex.one_cpow,
    sub_self, sub_zero] using (hasDerivAt_regularizingBracket r x).isBigO_sub

/-- The manuscript's regularized Laplace representation. -/
def regularizedSlowKernel (q : ℂ) (m : ℕ) (x : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) *
    regularizingBracket ((m : ℂ) - 1 - q) x u

def regularizedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  x ^ (-q) * (1 + (Complex.Gamma q)⁻¹ *
    ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u)

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ComplexPowerBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial growth of the regularizing bracket at infinity -/

namespace DefocusingNLS

theorem norm_cpow_le_rpow_max (z w : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖z ^ w‖ ≤ Real.exp (Real.pi * |w.im|) * ‖z‖ ^ (max w.re 0) := by
  have harg : -(z.arg * w.im) ≤ Real.pi * |w.im| := by
    calc
      -(z.arg * w.im) ≤ |z.arg * w.im| := neg_le_abs _
      _ = |z.arg| * |w.im| := abs_mul _ _
      _ ≤ Real.pi * |w.im| :=
        mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  calc
    ‖z ^ w‖ ≤ ‖z‖ ^ w.re * Real.exp (-(z.arg * w.im)) := by
      simpa only [div_eq_mul_inv, ← Real.exp_neg] using Complex.norm_cpow_le z w
    _ ≤ ‖z‖ ^ (max w.re 0) * Real.exp (Real.pi * |w.im|) :=
      mul_le_mul (Real.rpow_le_rpow_of_exponent_le hz (le_max_left _ _))
        (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := mul_comm _ _

theorem norm_one_add_real_div_bounds (x : ℂ) (hx : x ≠ 0) {u : ℝ}
    (hu : max 1 (2 * ‖x‖) ≤ u) :
    1 ≤ ‖1 + (u : ℂ) / x‖ ∧
      ‖1 + (u : ℂ) / x‖ ≤ (1 + ‖x‖⁻¹) * u := by
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 ≤ u := le_trans zero_le_one hu1
  have hux : 2 * ‖x‖ ≤ u := (le_max_right _ _).trans hu
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm : ‖(u : ℂ) / x‖ = u / ‖x‖ := by
    rw [norm_div, Complex.norm_of_nonneg hu0]
  constructor
  · have hlow := norm_sub_norm_le ((u : ℂ) / x) (-1)
    rw [hnorm, norm_neg, norm_one, sub_neg_eq_add, add_comm] at hlow
    have htwo : 2 ≤ u / ‖x‖ := (le_div_iff₀ hxpos).mpr hux
    linarith
  · calc
      ‖1 + (u : ℂ) / x‖ ≤ 1 + u / ‖x‖ := by
        simpa only [norm_one, hnorm] using norm_add_le (1 : ℂ) ((u : ℂ) / x)
      _ ≤ u + u / ‖x‖ := by linarith
      _ = (1 + ‖x‖⁻¹) * u := by ring

theorem regularizingBracket_polynomial_bound (r x : ℂ) (hx : x ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, max 1 (2 * ‖x‖) ≤ u →
      ‖regularizingBracket r x u‖ ≤ C * u ^ (max r.re 0) := by
  let a := max r.re 0
  let B := Real.exp (Real.pi * |r.im|) * (1 + ‖x‖⁻¹) ^ a
  refine ⟨B + 1, by dsimp [B] <;> positivity, ?_⟩
  intro u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu0 : 0 ≤ u := le_trans zero_le_one hu1
  have hxbound := norm_one_add_real_div_bounds x hx hu
  have hpow : ‖1 + (u : ℂ) / x‖ ^ a ≤ (1 + ‖x‖⁻¹) ^ a * u ^ a := by
    rw [← Real.mul_rpow (by positivity) hu0]
    exact Real.rpow_le_rpow (norm_nonneg _) hxbound.2 (le_max_right _ _)
  have hbig := norm_cpow_le_rpow_max (1 + (u : ℂ) / x) r hxbound.1
  have huPow : 1 ≤ u ^ a := Real.one_le_rpow hu1 (le_max_right _ _)
  calc
    ‖regularizingBracket r x u‖ ≤ ‖(1 + (u : ℂ) / x) ^ r‖ + 1 := by
      simpa only [regularizingBracket, norm_one] using
        norm_sub_le ((1 + (u : ℂ) / x) ^ r) 1
    _ ≤ Real.exp (Real.pi * |r.im|) *
        ((1 + ‖x‖⁻¹) ^ a * u ^ a) + u ^ a := by
      exact add_le_add (hbig.trans (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)) huPow
    _ = (B + 1) * u ^ a := by dsimp [B] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowKernelEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Removal of the singularity at the regularized integral's lower endpoint -/

open MeasureTheory Filter Topology Asymptotics

namespace DefocusingNLS

theorem regularizedSlowKernel_norm_le (q : ℂ) (m : ℕ) (x : ℂ)
    {u C : ℝ} (hu : 0 < u)
    (hb : ‖regularizingBracket ((m : ℂ) - 1 - q) x u‖ ≤ C * u) :
    ‖regularizedSlowKernel q m x u‖ ≤ C * u ^ q.re := by
  have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpow : u ^ (q.re - 1) * u = u ^ q.re := by
    calc
      u ^ (q.re - 1) * u = u ^ (q.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (q.re - 1 + 1) := (Real.rpow_add hu _ _).symm
      _ = u ^ q.re := by congr 1; ring
  calc
    ‖regularizedSlowKernel q m x u‖ = Real.exp (-u) * u ^ (q.re - 1) *
        ‖regularizingBracket ((m : ℂ) - 1 - q) x u‖ := by
      simp only [regularizedSlowKernel, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
        Complex.one_re]
    _ ≤ 1 * u ^ (q.re - 1) * (C * u) := by gcongr
    _ = C * (u ^ (q.re - 1) * u) := by ring
    _ = C * u ^ q.re := by rw [hpow]

/-- The regularized kernel is no worse than `u ^ Re(q)` at zero. -/
theorem regularizedSlowKernel_isBigO_zero (q : ℂ) (m : ℕ) (x : ℂ) :
    regularizedSlowKernel q m x =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ q.re) := by
  obtain ⟨C, _, hC⟩ :=
    (regularizingBracket_isBigO ((m : ℂ) - 1 - q) x).exists_pos
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have hb := ht.eventually hC.bound
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hb, self_mem_nhdsWithin] with u hb hu
  have hu' : 0 < u := hu
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu'] at hb
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hu'.le _)] using
    regularizedSlowKernel_norm_le q m x hu' hb

theorem measurable_regularizedSlowKernel (q : ℂ) (m : ℕ) (x : ℂ) :
    Measurable (regularizedSlowKernel q m x) := by
  have hpow (r : ℂ) : Measurable (fun z : ℂ => z ^ r) := by
    simp only [Complex.cpow_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul_const r))
  have hbase : Measurable (fun u : ℝ => 1 + (u : ℂ) / x) := by fun_prop
  exact ((Complex.measurable_exp.comp Complex.measurable_ofReal.neg).mul
    ((hpow (q - 1)).comp Complex.measurable_ofReal)).mul
    (((hpow ((m : ℂ) - 1 - q)).comp hbase).sub measurable_const)

/-- The lower endpoint is integrable throughout the half-plane required
by the matching calculation. -/
theorem regularizedSlowKernel_integrableAt_zero (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) :
    IntegrableAtFilter (regularizedSlowKernel q m x) (𝓝[>] (0 : ℝ)) := by
  apply (regularizedSlowKernel_isBigO_zero q m x).integrableAtFilter
  · exact ⟨Set.univ, univ_mem, (measurable_regularizedSlowKernel q m x).aestronglyMeasurable.restrict⟩
  · refine ⟨Set.Ioo 0 1, Ioo_mem_nhdsGT (by norm_num), ?_⟩
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr hq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowKernelIntegrability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrability of the regularized outgoing integral -/

open MeasureTheory Filter Topology Asymptotics

namespace DefocusingNLS

theorem regularizedSlowKernel_isBigO_infty (q : ℂ) (m : ℕ) (x : ℂ) (hx : x ≠ 0) :
    regularizedSlowKernel q m x =O[atTop]
      (fun u : ℝ => Real.exp (-u) * u ^
        (q.re - 1 + max ((m : ℂ) - 1 - q).re 0)) := by
  obtain ⟨C, _, hC⟩ := regularizingBracket_polynomial_bound ((m : ℂ) - 1 - q) x hx
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * ‖x‖))] with u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg hu0.le _))]
  calc
    ‖regularizedSlowKernel q m x u‖ = Real.exp (-u) * u ^ (q.re - 1) *
        ‖regularizingBracket ((m : ℂ) - 1 - q) x u‖ := by
      simp only [regularizedSlowKernel, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re,
        Complex.one_re]
    _ ≤ Real.exp (-u) * u ^ (q.re - 1) *
        (C * u ^ (max ((m : ℂ) - 1 - q).re 0)) := by gcongr; exact hC u hu
    _ = C * (Real.exp (-u) * u ^
        (q.re - 1 + max ((m : ℂ) - 1 - q).re 0)) := by
      rw [Real.rpow_add hu0]
      ring

theorem regularizedSlowKernel_integrableAt_infty (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ≠ 0) : IntegrableAtFilter (regularizedSlowKernel q m x) atTop := by
  have hsmall := isLittleO_exp_mul_rpow_of_lt
    (q.re - 1 + max ((m : ℂ) - 1 - q).re 0)
    (a := -1) (b := -(1 / 2)) (by norm_num)
  have hbig : regularizedSlowKernel q m x =O[atTop]
      (fun u : ℝ => Real.exp (-(1 / 2) * u)) := by
    apply (regularizedSlowKernel_isBigO_infty q m x hx).trans
    simpa only [neg_one_mul] using hsmall.isBigO
  apply hbig.integrableAtFilter
  · exact ⟨Set.univ, univ_mem, (measurable_regularizedSlowKernel q m x).aestronglyMeasurable.restrict⟩
  · exact ⟨Set.Ioi 0, Ioi_mem_atTop 0,
      integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0⟩

theorem continuousOn_regularizedSlowKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) : ContinuousOn (regularizedSlowKernel q m x) (Set.Ioi 0) := by
  have hpower : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const (by
      intro u hu
      exact Complex.ofReal_mem_slitPlane.mpr hu)
  have hbase : Continuous (fun u : ℝ => 1 + (u : ℂ) / x) := by fun_prop
  have hbracket : ContinuousOn
      (fun u : ℝ => regularizingBracket ((m : ℂ) - 1 - q) x u) (Set.Ioi 0) := by
    apply (hbase.continuousOn.cpow_const ?_).sub continuousOn_const
    intro u hu
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have : 0 ≤ u * x.re / Complex.normSq x :=
      div_nonneg (mul_nonneg (le_of_lt hu) hx) (Complex.normSq_nonneg x)
    linarith
  exact (show ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ))) (Set.Ioi 0) by
      fun_prop).mul hpower |>.mul hbracket

/-- Absolute Bochner integrability for the entire parameter domain used by
the free matching argument, including its nonzero imaginary boundary. -/
theorem integrable_regularizedSlowKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    IntegrableOn (regularizedSlowKernel q m x) (Set.Ioi 0) := by
  apply integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mpr
  exact ⟨regularizedSlowKernel_integrableAt_infty q m x hx0,
    regularizedSlowKernel_integrableAt_zero q m x hq,
    (continuousOn_regularizedSlowKernel q m x hx).locallyIntegrableOn measurableSet_Ioi⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaplaceRepresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The usual integral in the positive parameter half-plane -/

open MeasureTheory

namespace DefocusingNLS

noncomputable def slowLaplaceKernel (q : ℂ) (m : ℕ) (x : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) *
    (1 + (u : ℂ) / x) ^ ((m : ℂ) - 1 - q)

theorem slowLaplaceKernel_eq (q : ℂ) (m : ℕ) (x : ℂ) (u : ℝ) :
    slowLaplaceKernel q m x u = regularizedSlowKernel q m x u +
      Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) := by
  simp only [slowLaplaceKernel, regularizedSlowKernel, regularizingBracket]
  ring

theorem integrable_slowLaplaceKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    IntegrableOn (slowLaplaceKernel q m x) (Set.Ioi 0) := by
  have hg : IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using
      Complex.GammaIntegral_convergent hq
  have he : slowLaplaceKernel q m x = (fun u => regularizedSlowKernel q m x u +
      Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) :=
    funext (slowLaplaceKernel_eq q m x)
  rw [he]
  exact (integrable_regularizedSlowKernel q m x (by linarith) hx hx0).add hg

/-- For positive real part of the parameter, the regularized definition
agrees with the ordinary Laplace integral. -/
theorem regularizedSlowSolution_eq_laplace (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    regularizedSlowSolution q m x =
      x ^ (-q) * (Complex.Gamma q)⁻¹ *
        ∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel q m x u := by
  have hg : IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using
      Complex.GammaIntegral_convergent hq
  have hΓ : (∫ u : ℝ in Set.Ioi 0,
      Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) = Complex.Gamma q := by
    rw [Complex.Gamma_eq_integral hq]
    simp only [Complex.GammaIntegral, Complex.ofReal_exp, Complex.ofReal_neg]
  simp_rw [slowLaplaceKernel_eq]
  rw [integral_add (integrable_regularizedSlowKernel q m x (by linarith) hx hx0) hg, hΓ]
  unfold regularizedSlowSolution
  have hne := Complex.Gamma_ne_zero_of_re_pos hq
  field_simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowPositiveRay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Euler integral on the positive spatial ray -/

open MeasureTheory

namespace DefocusingNLS

noncomputable def slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-x * (v : ℂ)) * (v : ℂ) ^ (q - 1) *
    (1 + (v : ℂ)) ^ ((m : ℂ) - 1 - q)

theorem slowLaplaceKernel_rescale (q : ℂ) (m : ℕ) {x v : ℝ}
    (hx : 0 < x) (hv : 0 ≤ v) :
    slowLaplaceKernel q m (x : ℂ) (x * v) =
      (x : ℂ) ^ (q - 1) * slowEulerKernel q m x v := by
  have hdiv : ((x : ℂ) * (v : ℂ)) / (x : ℂ) = (v : ℂ) := by
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')
  simp only [slowLaplaceKernel, slowEulerKernel, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hx.le hv, hdiv, neg_mul]
  ring

theorem integrable_slowEulerKernel_real (q : ℂ) (m : ℕ) {x : ℝ}
    (hq : 0 < q.re) (hx : 0 < x) :
    IntegrableOn (slowEulerKernel q m (x : ℂ)) (Set.Ioi 0) := by
  have hi := integrable_slowLaplaceKernel q m (x : ℂ) hq
    (by simpa using hx.le) (Complex.ofReal_ne_zero.mpr hx.ne')
  have hs : IntegrableOn (fun v : ℝ => slowLaplaceKernel q m (x : ℂ) (x * v))
      (Set.Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff _ 0 hx).mpr
    simpa only [mul_zero] using hi
  have hp : (x : ℂ) ^ (q - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  apply (hs.const_mul ((x : ℂ) ^ (q - 1))⁻¹).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  rw [slowLaplaceKernel_rescale q m hx (le_of_lt hv), ← mul_assoc, inv_mul_cancel₀ hp,
    one_mul]

/-- The substitution used in the manuscript before differentiation and
integration by parts. -/
theorem regularizedSlowSolution_eq_euler (q : ℂ) (m : ℕ) {x : ℝ}
    (hq : 0 < q.re) (hx : 0 < x) :
    regularizedSlowSolution q m (x : ℂ) = (Complex.Gamma q)⁻¹ *
      ∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m (x : ℂ) v := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsub := integral_comp_mul_left_Ioi' (slowLaplaceKernel q m (x : ℂ)) 0 hx
  simp only [mul_zero, Complex.real_smul] at hsub
  have he : (∫ v : ℝ in Set.Ioi 0, slowLaplaceKernel q m (x : ℂ) (x * v)) =
      (x : ℂ) ^ (q - 1) * ∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m (x : ℂ) v := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    exact slowLaplaceKernel_rescale q m hx (le_of_lt hv)
  rw [he] at hsub
  have hp : (x : ℂ) * (x : ℂ) ^ (q - 1) = (x : ℂ) ^ q := by
    calc
      (x : ℂ) * (x : ℂ) ^ (q - 1) = (x : ℂ) ^ (1 : ℂ) * (x : ℂ) ^ (q - 1) := by
        rw [Complex.cpow_one]
      _ = (x : ℂ) ^ (1 + (q - 1)) := (Complex.cpow_add _ _ hx0).symm
      _ = (x : ℂ) ^ q := by congr 1; ring
  have hc : (x : ℂ) ^ (-q) * (x : ℂ) ^ q = 1 := by
    rw [← Complex.cpow_add _ _ hx0, neg_add_cancel, Complex.cpow_zero]
  rw [regularizedSlowSolution_eq_laplace q m x hq (by simpa using hx.le) hx0, ← hsub]
  calc
    _ = ((x : ℂ) ^ (-q) * ((x : ℂ) * (x : ℂ) ^ (q - 1))) *
        ((Complex.Gamma q)⁻¹ * ∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m (x : ℂ) v) := by ring
    _ = _ := by rw [hp, hc, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowEulerDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating the Euler representation in the spatial parameter -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem norm_slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ) {v : ℝ} (hv : 0 < v) :
    ‖slowEulerKernel q m x v‖ = Real.exp (-x.re * v) * v ^ (q.re - 1) *
      (1 + v) ^ ((m : ℝ) - 1 - q.re) := by
  have hbase : (1 : ℂ) + (v : ℂ) = ((1 + v : ℝ) : ℂ) := by push_cast; rfl
  rw [slowEulerKernel, norm_mul, norm_mul,
    Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos hv,
    hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < 1 + v)]
  simp

theorem norm_slowEulerKernel_le (q : ℂ) (m : ℕ) (x : ℂ) (c : ℝ)
    (hx : c ≤ x.re) {v : ℝ} (hv : 0 < v) :
    ‖slowEulerKernel q m x v‖ ≤ ‖slowEulerKernel q m (c : ℂ) v‖ := by
  rw [norm_slowEulerKernel q m x hv, norm_slowEulerKernel q m (c : ℂ) hv,
    Complex.ofReal_re]
  gcongr

theorem continuousOn_slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ) :
    ContinuousOn (slowEulerKernel q m x) (Set.Ioi 0) := by
  have h₁ : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const (fun v hv =>
      Complex.ofReal_mem_slitPlane.mpr hv)
  have h₂ : ContinuousOn
      (fun v : ℝ => (1 + (v : ℂ)) ^ ((m : ℂ) - 1 - q)) (Set.Ioi 0) := by
    apply (continuous_const.add Complex.continuous_ofReal).continuousOn.cpow_const
    intro v hv
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 0 < 1 + v
    linarith [show 0 < v from hv]
  exact (show ContinuousOn (fun v : ℝ => Complex.exp (-x * (v : ℂ))) (Set.Ioi 0) by
    fun_prop).mul h₁ |>.mul h₂

theorem integrable_slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    IntegrableOn (slowEulerKernel q m x) (Set.Ioi 0) := by
  apply (integrable_slowEulerKernel_real q m hq hx).norm.mono'
    ((continuousOn_slowEulerKernel q m x).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  exact norm_slowEulerKernel_le q m x x.re le_rfl hv

theorem hasDerivAt_slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ) {v : ℝ}
    (hv : 0 < v) :
    HasDerivAt (fun z : ℂ => slowEulerKernel q m z v)
      (-slowEulerKernel (q + 1) (m + 1) x v) x := by
  have hp : (v : ℂ) ^ (q - 1) * (v : ℂ) = (v : ℂ) ^ q := by
    calc
      (v : ℂ) ^ (q - 1) * (v : ℂ) = (v : ℂ) ^ (q - 1) * (v : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_one]
      _ = (v : ℂ) ^ (q - 1 + 1) :=
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hv.ne')).symm
      _ = (v : ℂ) ^ q := by congr 1; ring
  have hm : ((m + 1 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q := by push_cast <;> ring
  have he : HasDerivAt (fun z : ℂ => Complex.exp (-z * (v : ℂ)))
      (Complex.exp (-x * (v : ℂ)) * (-(v : ℂ))) x := by
    simpa only [Pi.neg_apply, id_eq, neg_one_mul] using
      (((hasDerivAt_id x).neg).mul_const (v : ℂ)).cexp
  convert! he.mul_const ((v : ℂ) ^ (q - 1) *
    (1 + (v : ℂ)) ^ ((m : ℂ) - 1 - q)) using 1
  · funext z
    dsimp only [slowEulerKernel]
    ring
  · simp only [slowEulerKernel, hm, add_sub_cancel_right]
    rw [← hp]
    ring

/-- Differentiation under the Euler integral in its initial half-plane. -/
theorem hasDerivAt_integral_slowEulerKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    HasDerivAt (fun z : ℂ => ∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m z v)
      (-(∫ v : ℝ in Set.Ioi 0, slowEulerKernel (q + 1) (m + 1) x v)) x := by
  let c : ℝ := x.re / 2
  let s : Set ℂ := {z | c < z.re}
  have hc : 0 < c := half_pos hx
  have hs : s ∈ 𝓝 x := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by dsimp [s, c] <;> linarith)
  have hq' : 0 < (q + 1).re := by simp only [Complex.add_re, Complex.one_re] <;> linarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z v => slowEulerKernel q m z v)
    (F' := fun z v => -slowEulerKernel (q + 1) (m + 1) z v)
    (bound := fun v => ‖slowEulerKernel (q + 1) (m + 1) (c : ℂ) v‖) hs
    (Filter.Eventually.of_forall fun z =>
      (continuousOn_slowEulerKernel q m z).aestronglyMeasurable measurableSet_Ioi)
    (integrable_slowEulerKernel q m x hq hx)
    ((continuousOn_slowEulerKernel (q + 1) (m + 1) x).aestronglyMeasurable
      measurableSet_Ioi).neg
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro z hz
      rw [norm_neg]
      exact norm_slowEulerKernel_le (q + 1) (m + 1) z c (le_of_lt hz) hv)
    (integrable_slowEulerKernel_real (q + 1) (m + 1) hq' hc).norm
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      intro z _
      exact hasDerivAt_slowEulerKernel q m z hv)
  simpa only [integral_neg] using hd.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowEulerEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration by parts for the confluent hypergeometric equation -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

noncomputable def slowEulerPrimitive (q : ℂ) (m : ℕ) (x : ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-x * (v : ℂ)) * (v : ℂ) ^ q * (1 + (v : ℂ)) ^ ((m : ℂ) - q)

noncomputable def slowEulerBoundaryDerivative (q : ℂ) (m : ℕ) (x : ℂ) (v : ℝ) : ℂ :=
  -x * slowEulerKernel (q + 2) (m + 2) x v +
    ((m : ℂ) - x) * slowEulerKernel (q + 1) (m + 1) x v +
    q * slowEulerKernel q m x v

theorem hasDerivAt_slowEulerPrimitive (q : ℂ) (m : ℕ) (x : ℂ) {v : ℝ}
    (hv : 0 < v) :
    HasDerivAt (slowEulerPrimitive q m x) (slowEulerBoundaryDerivative q m x v) v := by
  have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hb0 : 1 + (v : ℂ) ≠ 0 := by
    have : 0 < (1 + (v : ℂ)).re := by simp <;> linarith
    intro h
    simp [h] at this
  have hp : (v : ℂ) ^ q = (v : ℂ) ^ (q - 1) * (v : ℂ) := by
    symm
    calc
      (v : ℂ) ^ (q - 1) * (v : ℂ) = (v : ℂ) ^ (q - 1) * (v : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_one]
      _ = (v : ℂ) ^ (q - 1 + 1) := (Complex.cpow_add _ _ hv0).symm
      _ = (v : ℂ) ^ q := by congr 1; ring
  have hp' : (v : ℂ) ^ (q + 1) = (v : ℂ) ^ q * (v : ℂ) := by
    rw [Complex.cpow_add _ _ hv0, Complex.cpow_one]
  have hb : (1 + (v : ℂ)) ^ ((m : ℂ) - q) =
      (1 + (v : ℂ)) ^ ((m : ℂ) - 1 - q) * (1 + (v : ℂ)) := by
    calc
      _ = (1 + (v : ℂ)) ^ (((m : ℂ) - 1 - q) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hb0, Complex.cpow_one]
  have he := (((hasDerivAt_id (v : ℂ)).const_mul (-x)).cexp)
  have hq := (hasDerivAt_id (v : ℂ)).cpow_const (c := q)
    (Complex.ofReal_mem_slitPlane.mpr hv)
  have hm := ((hasDerivAt_id (v : ℂ)).const_add 1).cpow_const (c := (m : ℂ) - q)
    (by apply Complex.mem_slitPlane_iff.mpr; left; simp <;> linarith)
  have hh := ((he.mul hq).mul hm).comp_ofReal
  have hdegree : ((m + 2 : ℕ) : ℂ) - 1 - (q + 2) = (m : ℂ) - 1 - q := by
    push_cast
    ring
  have hdegree' : ((m + 1 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q := by
    push_cast
    ring
  have hqdegree : q + 2 - 1 = q + 1 := by ring
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [slowEulerBoundaryDerivative, slowEulerKernel, hdegree, hdegree',
    add_sub_cancel_right, hqdegree, id_eq, Pi.mul_apply, mul_one]
  have heq : (m : ℂ) - q - 1 = (m : ℂ) - 1 - q := by ring
  rw [heq, hb, hp', hp]
  ring

theorem slowEulerPrimitive_eq_kernel (q : ℂ) (m : ℕ) (x : ℂ) :
    slowEulerPrimitive q m x = slowEulerKernel (q + 1) (m + 2) x := by
  funext v
  have he : ((m + 2 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - q := by push_cast <;> ring
  simp only [slowEulerPrimitive, slowEulerKernel, add_sub_cancel_right, he]

theorem integrable_slowEulerBoundaryDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    IntegrableOn (slowEulerBoundaryDerivative q m x) (Set.Ioi 0) := by
  have hq₁ : 0 < (q + 1).re := by simp only [Complex.add_re, Complex.one_re] <;> linarith
  have hq₂ : 0 < (q + 2).re := by change 0 < q.re + 2; linarith
  exact (((integrable_slowEulerKernel (q + 2) (m + 2) x hq₂ hx).const_mul (-x)).add
    ((integrable_slowEulerKernel (q + 1) (m + 1) x hq₁ hx).const_mul ((m : ℂ) - x))).add
      ((integrable_slowEulerKernel q m x hq hx).const_mul q)

theorem integral_slowEulerBoundaryDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    (∫ v : ℝ in Set.Ioi 0, slowEulerBoundaryDerivative q m x v) = 0 := by
  have hi := integrable_slowEulerBoundaryDerivative q m x hq hx
  have hp : IntegrableOn (slowEulerPrimitive q m x) (Set.Ioi 0) := by
    rw [slowEulerPrimitive_eq_kernel]
    apply integrable_slowEulerKernel _ _ _ _ hx
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hd := fun v (hv : v ∈ Set.Ioi (0 : ℝ)) => hasDerivAt_slowEulerPrimitive q m x hv
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi hp
  have hc : ContinuousAt (slowEulerPrimitive q m x) 0 := by
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · fun_prop
      · exact Complex.continuousAt_ofReal_cpow_const 0 q (Or.inl hq)
    · exact (show ContinuousAt (fun v : ℝ => 1 + (v : ℂ)) 0 by fun_prop).cpow
        continuousAt_const (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hz : slowEulerPrimitive q m x 0 = 0 := by
    have hq0 : q ≠ 0 := by intro h; simp [h] at hq
    simp [slowEulerPrimitive, hq0]
  simpa only [hz, sub_zero] using
    integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi hlim

/-- The integral identity underlying Kummer's equation. -/
theorem slowEuler_integral_relation (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    x * (∫ v : ℝ in Set.Ioi 0, slowEulerKernel (q + 2) (m + 2) x v) +
      (x - (m : ℂ)) * (∫ v : ℝ in Set.Ioi 0, slowEulerKernel (q + 1) (m + 1) x v) -
      q * (∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m x v) = 0 := by
  have hq₁ : 0 < (q + 1).re := by simp only [Complex.add_re, Complex.one_re] <;> linarith
  have hq₂ : 0 < (q + 2).re := by change 0 < q.re + 2; linarith
  have h₀ := integrable_slowEulerKernel q m x hq hx
  have h₁ := integrable_slowEulerKernel (q + 1) (m + 1) x hq₁ hx
  have h₂ := integrable_slowEulerKernel (q + 2) (m + 2) x hq₂ hx
  have h := integral_slowEulerBoundaryDerivative q m x hq hx
  unfold slowEulerBoundaryDerivative at h
  rw [integral_add
      (f := fun v => -x * slowEulerKernel (q + 2) (m + 2) x v +
        ((m : ℂ) - x) * slowEulerKernel (q + 1) (m + 1) x v)
      (g := fun v => q * slowEulerKernel q m x v)
      ((h₂.const_mul (-x)).add (h₁.const_mul ((m : ℂ) - x))) (h₀.const_mul q),
    integral_add (h₂.const_mul (-x)) (h₁.const_mul ((m : ℂ) - x))] at h
  simp only [integral_const_mul] at h
  linear_combination -h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowEulerDifferentialEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Kummer's differential equation for the Euler integral

The Euler integral satisfies the equation on its initial complex half-planes.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

noncomputable def slowEulerIntegral (q : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  ∫ v : ℝ in Set.Ioi 0, slowEulerKernel q m x v

theorem hasDerivAt_slowEulerIntegral (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    HasDerivAt (slowEulerIntegral q m) (-slowEulerIntegral (q + 1) (m + 1) x) x :=
  hasDerivAt_integral_slowEulerKernel q m x hq hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowKernelDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise spatial differentiation of the outgoing kernel -/

namespace DefocusingNLS

theorem one_add_real_div_mem_slitPlane (x : ℂ) (hx : 0 ≤ x.re)
    {u : ℝ} (hu : 0 ≤ u) : 1 + (u : ℂ) / x ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero]
  have : 0 ≤ u * x.re / Complex.normSq x :=
    div_nonneg (mul_nonneg hu hx) (Complex.normSq_nonneg x)
  linarith

noncomputable def slowKernelSpatialDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1) *
    (((m : ℂ) - 1 - q) * (1 + (u : ℂ) / x) ^ ((m : ℂ) - 2 - q) *
      (-(u : ℂ) / x ^ 2))

theorem hasDerivAt_regularizingBracket_spatial (r x : ℂ)
    (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun y : ℂ => regularizingBracket r y u)
      (r * (1 + (u : ℂ) / x) ^ (r - 1) * (-(u : ℂ) / x ^ 2)) x := by
  have hi : HasDerivAt (fun y : ℂ => (u : ℂ) / y) (-(u : ℂ) / x ^ 2) x := by
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      (hasDerivAt_inv hx0).const_mul (u : ℂ)
  have h := (hi.const_add 1).cpow_const (c := r)
    (one_add_real_div_mem_slitPlane x hx hu)
  simpa only [regularizingBracket, mul_one] using h.sub_const 1

theorem hasDerivAt_regularizedSlowKernel_spatial (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) (hx0 : x ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun y : ℂ => regularizedSlowKernel q m y u)
      (slowKernelSpatialDerivative q m x u) x := by
  have h := (hasDerivAt_regularizingBracket_spatial ((m : ℂ) - 1 - q)
    x hx hx0 hu).const_mul (Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1))
  have he : (m : ℂ) - 1 - q - 1 = (m : ℂ) - 2 - q := by ring
  simpa only [regularizedSlowKernel, slowKernelSpatialDerivative, he] using h

/-- The spatial derivative is a shifted regularized kernel plus the gamma
integrand. This retains the endpoint cancellation instead of separating
two individually divergent terms at the original parameter. -/
theorem slowKernelSpatialDerivative_eq (q : ℂ) (m : ℕ) (x : ℂ)
    {u : ℝ} (hu : 0 < u) :
    slowKernelSpatialDerivative q m x u =
      (-((m : ℂ) - 1 - q) / x ^ 2) *
        (regularizedSlowKernel (q + 1) m x u +
          Complex.exp (-(u : ℂ)) * (u : ℂ) ^ q) := by
  have he : (m : ℂ) - 1 - (q + 1) = (m : ℂ) - 2 - q := by ring
  have hp : (u : ℂ) ^ (q - 1) * (u : ℂ) = (u : ℂ) ^ q := by
    calc
      (u : ℂ) ^ (q - 1) * (u : ℂ) = (u : ℂ) ^ (q - 1) * (u : ℂ) ^ (1 : ℂ) := by
        rw [Complex.cpow_one]
      _ = (u : ℂ) ^ (q - 1 + 1) :=
        (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')).symm
      _ = (u : ℂ) ^ q := by congr 1; ring
  simp only [slowKernelSpatialDerivative, regularizedSlowKernel,
    regularizingBracket, add_sub_cancel_right, he]
  calc
    _ = (-((m : ℂ) - 1 - q) / x ^ 2) *
        (Complex.exp (-(u : ℂ)) * ((u : ℂ) ^ (q - 1) * (u : ℂ)) *
          (1 + (u : ℂ) / x) ^ ((m : ℂ) - 2 - q)) := by ring
    _ = _ := by rw [hp]; ring

theorem integrable_slowKernelSpatialDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    MeasureTheory.IntegrableOn (slowKernelSpatialDerivative q m x) (Set.Ioi 0) := by
  have hq' : 0 < (q + 1).re := by simp only [Complex.add_re, Complex.one_re] <;> linarith
  have hg : MeasureTheory.IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ q) (Set.Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg, add_sub_cancel_right] using
      Complex.GammaIntegral_convergent hq'
  have hi := ((integrable_regularizedSlowKernel (q + 1) m x (by linarith) hx hx0).add hg).const_mul
    (-((m : ℂ) - 1 - q) / x ^ 2)
  apply hi.congr
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  exact (slowKernelSpatialDerivative_eq q m x hu).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowKernelDomination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An integrable majorant uniform in the spatial parameter -/

open MeasureTheory

namespace DefocusingNLS

theorem one_add_div_rpow_le (c a u : ℝ) (hc : 0 < c) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    (1 + u / c) ^ a ≤ (1 + c⁻¹) ^ a * (1 + u ^ a) := by
  by_cases h : u ≤ 1
  · have hb : 1 + u / c ≤ 1 + c⁻¹ := by rw [← one_div]; gcongr
    calc
      (1 + u / c) ^ a ≤ (1 + c⁻¹) ^ a := Real.rpow_le_rpow (by positivity) hb ha
      _ ≤ (1 + c⁻¹) ^ a * (1 + u ^ a) := by
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ 1 + c⁻¹) a,
          Real.rpow_nonneg hu a]
  · have hu1 : 1 ≤ u := le_of_not_ge h
    have hb : 1 + u / c ≤ (1 + c⁻¹) * u := by
      rw [div_eq_mul_inv]
      nlinarith
    calc
      (1 + u / c) ^ a ≤ ((1 + c⁻¹) * u) ^ a :=
        Real.rpow_le_rpow (by positivity) hb ha
      _ = (1 + c⁻¹) ^ a * u ^ a := Real.mul_rpow (by positivity) hu
      _ ≤ (1 + c⁻¹) ^ a * (1 + u ^ a) := by gcongr; linarith

theorem one_add_real_div_bounds_of_re (x : ℂ) (c : ℝ) (hc : 0 < c)
    (hx : c ≤ x.re) {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ ‖1 + (u : ℂ) / x‖ ∧ ‖1 + (u : ℂ) / x‖ ≤ 1 + u / c := by
  have hxc : c ≤ ‖x‖ := hx.trans (Complex.re_le_norm x)
  have hxpos : 0 < ‖x‖ := hc.trans_le hxc
  constructor
  · apply le_trans (b := (1 + (u : ℂ) / x).re) _ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have : 0 ≤ u * x.re / Complex.normSq x :=
      div_nonneg (mul_nonneg hu (hc.le.trans hx)) (Complex.normSq_nonneg x)
    linarith
  · calc
      ‖1 + (u : ℂ) / x‖ ≤ 1 + u / ‖x‖ := by
        simpa only [norm_one, norm_div, Complex.norm_of_nonneg hu] using
          norm_add_le (1 : ℂ) ((u : ℂ) / x)
      _ ≤ 1 + u / c := by gcongr

theorem integrable_exp_neg_mul_rpow (s : ℝ) (hs : -1 < s) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ s) (Set.Ioi 0) := by
  have hi := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
  simpa only [add_sub_cancel_right] using hi

theorem slowKernelSpatialDerivative_majorant (q : ℂ) (m : ℕ) (c : ℝ) (hc : 0 < c)
    (x : ℂ) (hx : c ≤ x.re) {u : ℝ} (hu : 0 < u) :
    ‖slowKernelSpatialDerivative q m x u‖ ≤
      (‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) *
        (1 + c⁻¹) ^ (max ((m : ℂ) - 2 - q).re 0)) *
      (Real.exp (-u) * u ^ q.re +
        Real.exp (-u) * u ^ (q.re + max ((m : ℂ) - 2 - q).re 0)) := by
  let r : ℂ := (m : ℂ) - 2 - q
  let a : ℝ := max r.re 0
  have hbounds := one_add_real_div_bounds_of_re x c hc hx hu.le
  have hxc : c ≤ ‖x‖ := hx.trans (Complex.re_le_norm x)
  have hr : Real.exp (Real.pi * |r.im|) = Real.exp (Real.pi * |q.im|) := by
    simp [r]
  have hp := (norm_cpow_le_rpow_max (1 + (u : ℂ) / x) r hbounds.1).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hbounds.2 (le_max_right _ _))
      (Real.exp_pos _).le)
  rw [hr] at hp
  have hpref : ‖(m : ℂ) - 1 - q‖ / ‖x‖ ^ 2 ≤ ‖(m : ℂ) - 1 - q‖ / c ^ 2 := by
    gcongr
  have hpowa : u ^ (q.re - 1) * u = u ^ q.re := by
    calc
      _ = u ^ (q.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (q.re - 1 + 1) := (Real.rpow_add hu _ _).symm
      _ = _ := by congr 1; ring
  calc
    ‖slowKernelSpatialDerivative q m x u‖ =
        (‖(m : ℂ) - 1 - q‖ / ‖x‖ ^ 2) * Real.exp (-u) * u ^ q.re *
          ‖(1 + (u : ℂ) / x) ^ r‖ := by
      simp only [slowKernelSpatialDerivative, norm_mul, norm_div, norm_neg, norm_pow,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
        Complex.norm_of_nonneg hu.le]
      rw [← hpowa]
      ring
    _ ≤ (‖(m : ℂ) - 1 - q‖ / c ^ 2) * Real.exp (-u) * u ^ q.re *
          (Real.exp (Real.pi * |q.im|) * (1 + u / c) ^ a) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
          (Real.rpow_nonneg hu.le _)) hp (norm_nonneg _)
            (by positivity)
    _ ≤ (‖(m : ℂ) - 1 - q‖ / c ^ 2) * Real.exp (-u) * u ^ q.re *
          (Real.exp (Real.pi * |q.im|) * ((1 + c⁻¹) ^ a * (1 + u ^ a))) := by
      gcongr
      exact one_add_div_rpow_le c a u hc (le_max_right _ _) hu.le
    _ = _ := by
      change _ = (‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) *
        (1 + c⁻¹) ^ a) * (Real.exp (-u) * u ^ q.re + Real.exp (-u) * u ^ (q.re + a))
      rw [Real.rpow_add hu]
      ring

/-- Spatial derivatives have a single integrable majorant on each closed
right half-plane away from zero. -/
theorem exists_slowKernelSpatialDerivative_majorant (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) (c : ℝ) (hc : 0 < c) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ x : ℂ, c ≤ x.re → ∀ u : ℝ, 0 < u → ‖slowKernelSpatialDerivative q m x u‖ ≤ bound u := by
  let a : ℝ := max ((m : ℂ) - 2 - q).re 0
  let C : ℝ := ‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) * (1 + c⁻¹) ^ a
  refine ⟨fun u => C * (Real.exp (-u) * u ^ q.re + Real.exp (-u) * u ^ (q.re + a)), ?_, ?_⟩
  · apply Integrable.const_mul
    exact (integrable_exp_neg_mul_rpow q.re hq).add
      (integrable_exp_neg_mul_rpow (q.re + a) (by
        have : 0 ≤ a := le_max_right _ _
        linarith))
  · intro x hx u hu
    exact slowKernelSpatialDerivative_majorant q m c hc x hx hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowSpatialDifferentiability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial differentiability of the regularized definition -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem hasDerivAt_integral_regularizedSlowKernel (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    HasDerivAt (fun z : ℂ => ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m z u)
      (∫ u : ℝ in Set.Ioi 0, slowKernelSpatialDerivative q m x u) x := by
  let c : ℝ := x.re / 2
  have hc : 0 < c := half_pos hx
  obtain ⟨bound, hbound, hle⟩ := exists_slowKernelSpatialDerivative_majorant q m hq c hc
  let s : Set ℂ := {z | c < z.re}
  have hs : s ∈ 𝓝 x := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by dsimp [s, c] <;> linarith)
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z u => regularizedSlowKernel q m z u)
    (F' := fun z u => slowKernelSpatialDerivative q m z u)
    (bound := bound) hs
    (Eventually.of_forall fun z => (measurable_regularizedSlowKernel q m z).aestronglyMeasurable.restrict)
    (integrable_regularizedSlowKernel q m x hq hx.le hx0)
    (integrable_slowKernelSpatialDerivative q m x hq hx.le hx0).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z hz
      exact hle z (le_of_lt hz) u hu)
    hbound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z hz
      have hzpos : 0 < z.re := hc.trans hz
      have hz0 : z ≠ 0 := by intro h; simp [h] at hzpos
      exact hasDerivAt_regularizedSlowKernel_spatial q m z hzpos.le hz0 (le_of_lt hu))
  exact h.2

theorem hasDerivAt_regularizedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    HasDerivAt (regularizedSlowSolution q m)
      ((-q) * x ^ (-q - 1) *
          (1 + (Complex.Gamma q)⁻¹ * ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u) +
        x ^ (-q) * ((Complex.Gamma q)⁻¹ *
          ∫ u : ℝ in Set.Ioi 0, slowKernelSpatialDerivative q m x u)) x := by
  have hp := (hasDerivAt_id x).cpow_const (c := -q)
    (Complex.mem_slitPlane_iff.mpr (Or.inl hx))
  have hi := ((hasDerivAt_integral_regularizedSlowKernel q m x hq hx).const_mul
    (Complex.Gamma q)⁻¹).const_add 1
  convert! hp.fun_mul hi using 1
  all_goals try with_reducible_and_instances rfl
  all_goals simp only [mul_one, id_eq]

theorem differentiableOn_regularizedSlowSolution (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    DifferentiableOn ℂ (regularizedSlowSolution q m) {x : ℂ | 0 < x.re} := by
  intro x hx
  exact (hasDerivAt_regularizedSlowSolution q m x hq hx).differentiableAt.differentiableWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowIntegralIdentification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Identification of the two integrals on the initial half-planes -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem regularizedSlowSolution_eq_euler_complex (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    regularizedSlowSolution q m x = (Complex.Gamma q)⁻¹ * slowEulerIntegral q m x := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (regularizedSlowSolution q m) U :=
    (differentiableOn_regularizedSlowSolution q m (by linarith)).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun z => (Complex.Gamma q)⁻¹ * slowEulerIntegral q m z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact ((hasDerivAt_slowEulerIntegral q m z hq hz).const_mul (Complex.Gamma q)⁻¹).differentiableAt.differentiableWithinAt
  have hconnected : IsPreconnected U := by
    exact ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  have hclosure : (1 : ℂ) ∈ closure
      ({z | regularizedSlowSolution q m z = (Complex.Gamma q)⁻¹ * slowEulerIntegral q m z} \ {1}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let y : ℝ := 1 + ε / 2
    have hy : 0 < y := by dsimp [y] <;> linarith
    refine ⟨(y : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact regularizedSlowSolution_eq_euler q m hq hy
    · simp only [Set.mem_singleton_iff]
      intro h
      have : y = 1 := by exact_mod_cast h
      dsimp [y] at this
      linarith
    · have he : (1 : ℂ) - (y : ℂ) = ((-(ε / 2) : ℝ) : ℂ) := by
        dsimp [y]
        push_cast
        ring
      rw [dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
  exact hf.eqOn_of_preconnected_of_mem_closure hg hconnected
    (by change 0 < (1 : ℂ).re; norm_num) hclosure hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowRecurrenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration by parts across the first regularized parameter strip

The primitive retains the subtraction at zero. Its boundary term vanishes
for `Re(q) > -1`, which relates the regularized integral to ordinary
Laplace integrals at `q+1`.
-/

open MeasureTheory Filter Topology Asymptotics

namespace DefocusingNLS

noncomputable def slowRegularizedPrimitive (q : ℂ) (m : ℕ) (x : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-(u : ℂ)) * (u : ℂ) ^ q *
    regularizingBracket ((m : ℂ) - 1 - q) x u

noncomputable def slowRegularizedBoundaryDerivative (q : ℂ) (m : ℕ)
    (x : ℂ) (u : ℝ) : ℂ :=
  q * regularizedSlowKernel q m x u - regularizedSlowKernel (q + 1) (m + 1) x u +
    (((m : ℂ) - 1 - q) / x) * slowLaplaceKernel (q + 1) m x u

theorem slowRegularizedPrimitive_eq_kernel (q : ℂ) (m : ℕ) (x : ℂ) :
    slowRegularizedPrimitive q m x = regularizedSlowKernel (q + 1) (m + 1) x := by
  funext u
  have he : ((m + 1 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q := by
    push_cast
    ring
  simp only [slowRegularizedPrimitive, regularizedSlowKernel, add_sub_cancel_right, he]

theorem hasDerivAt_slowRegularizedPrimitive (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (slowRegularizedPrimitive q m x)
      (slowRegularizedBoundaryDerivative q m x u) u := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have he := ((hasDerivAt_id (u : ℂ)).neg.cexp)
  have hp := (hasDerivAt_id (u : ℂ)).cpow_const (c := q)
    (Complex.ofReal_mem_slitPlane.mpr hu)
  have hb := ((((hasDerivAt_id (u : ℂ)).div_const x).const_add 1).cpow_const
    (c := (m : ℂ) - 1 - q) (one_add_real_div_mem_slitPlane x hx hu.le)).sub_const 1
  have hh := ((he.fun_mul hp).fun_mul hb).comp_ofReal
  have hp' : (u : ℂ) ^ q = (u : ℂ) ^ (q - 1) * (u : ℂ) := by
    calc
      _ = (u : ℂ) ^ (q - 1 + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hu0, Complex.cpow_one]
  have he₁ : ((m + 1 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q := by
    push_cast
    ring
  have he₂ : (m : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q - 1 := by ring
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [slowRegularizedBoundaryDerivative, regularizedSlowKernel,
    slowLaplaceKernel, regularizingBracket, he₁, he₂, add_sub_cancel_right,
    id_eq, mul_one, Pi.neg_apply, one_div]
  rw [hp']
  ring

theorem integrable_slowRegularizedBoundaryDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    IntegrableOn (slowRegularizedBoundaryDerivative q m x) (Set.Ioi 0) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  exact (((integrable_regularizedSlowKernel q m x hq hx hx0).const_mul q).sub
    (integrable_regularizedSlowKernel (q + 1) (m + 1) x (by linarith) hx hx0)).add
      ((integrable_slowLaplaceKernel (q + 1) m x hq' hx hx0).const_mul
        (((m : ℂ) - 1 - q) / x))

theorem slowRegularizedPrimitive_tendsto_zero (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) :
    Tendsto (slowRegularizedPrimitive q m x) (𝓝[>] 0) (𝓝 0) := by
  rw [slowRegularizedPrimitive_eq_kernel]
  apply (regularizedSlowKernel_isBigO_zero (q + 1) (m + 1) x).trans_tendsto
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have h : Tendsto (fun u : ℝ => u ^ (q + 1).re) (𝓝[>] 0) (𝓝 (0 ^ (q + 1).re)) :=
    (Real.continuousAt_rpow_const (0 : ℝ) (q + 1).re
      (Or.inr hq'.le)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [Real.zero_rpow hq'.ne'] using h

theorem integral_slowRegularizedBoundaryDerivative (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    (∫ u : ℝ in Set.Ioi 0, slowRegularizedBoundaryDerivative q m x u) = 0 := by
  have hi := integrable_slowRegularizedBoundaryDerivative q m x hq hx hx0
  have hp : IntegrableOn (slowRegularizedPrimitive q m x) (Set.Ioi 0) := by
    rw [slowRegularizedPrimitive_eq_kernel]
    apply integrable_regularizedSlowKernel _ _ _ _ hx hx0
    change -1 < q.re + 1
    linarith
  have hd := fun u (hu : u ∈ Set.Ioi (0 : ℝ)) =>
    hasDerivAt_slowRegularizedPrimitive q m x hx hu
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi hp
  have hz : slowRegularizedPrimitive q m x 0 = 0 := by
    simp [slowRegularizedPrimitive, regularizingBracket]
  have hc : ContinuousWithinAt (slowRegularizedPrimitive q m x) (Set.Ici 0) 0 := by
    rw [ContinuousWithinAt, hz, ← Set.Ioi_union_left, nhdsWithin_union]
    exact (slowRegularizedPrimitive_tendsto_zero q m x hq).sup
      (by simpa only [nhdsWithin_singleton, hz] using
        tendsto_pure_nhds (slowRegularizedPrimitive q m x) (0 : ℝ))
  simpa only [hz, sub_zero] using integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi hlim

theorem slowRegularized_integral_recurrence (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    q * (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u) =
      (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel (q + 1) (m + 1) x u) -
        (((m : ℂ) - 1 - q) / x) *
          (∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel (q + 1) m x u) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have h₀ := integrable_regularizedSlowKernel q m x hq hx hx0
  have h₁ := integrable_regularizedSlowKernel (q + 1) (m + 1) x (by linarith) hx hx0
  have h₂ := integrable_slowLaplaceKernel (q + 1) m x hq' hx hx0
  have h := integral_slowRegularizedBoundaryDerivative q m x hq hx hx0
  unfold slowRegularizedBoundaryDerivative at h
  rw [integral_add
    (f := fun u => q * regularizedSlowKernel q m x u -
      regularizedSlowKernel (q + 1) (m + 1) x u)
    (g := fun u => (((m : ℂ) - 1 - q) / x) * slowLaplaceKernel (q + 1) m x u)
    ((h₀.const_mul q).sub h₁) (h₂.const_mul (((m : ℂ) - 1 - q) / x)),
    integral_sub (h₀.const_mul q) h₁] at h
  simp only [integral_const_mul] at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowShiftEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The derivative shift throughout the regularized parameter strip -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem integral_slowLaplaceKernel_eq (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    (∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel q m x u) =
      (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u) + Complex.Gamma q := by
  have hg : IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1)) (Set.Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using
      Complex.GammaIntegral_convergent hq
  simp_rw [slowLaplaceKernel_eq]
  rw [integral_add (integrable_regularizedSlowKernel q m x (by linarith) hx hx0) hg]
  congr 1
  rw [Complex.Gamma_eq_integral hq]
  simp only [Complex.GammaIntegral, Complex.ofReal_exp, Complex.ofReal_neg]

theorem regularizedSlowSolution_bracket_eq (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    1 + (Complex.Gamma q)⁻¹ * (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u) =
      (Complex.Gamma (q + 1))⁻¹ *
        ((∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel (q + 1) (m + 1) x u) -
          (((m : ℂ) - 1 - q) / x) *
            (∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel (q + 1) m x u)) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  rw [integral_slowLaplaceKernel_eq (q + 1) (m + 1) x hq' hx hx0,
    Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
  have h := slowRegularized_integral_recurrence q m x hq hx hx0
  have hΓ : (Complex.Gamma (q + 1))⁻¹ * Complex.Gamma (q + 1) = 1 :=
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hq')
  linear_combination (Complex.Gamma (q + 1))⁻¹ * h - hΓ

theorem integral_slowKernelSpatialDerivative_eq_laplace (q : ℂ) (m : ℕ) (x : ℂ) :
    (∫ u : ℝ in Set.Ioi 0, slowKernelSpatialDerivative q m x u) =
      (-((m : ℂ) - 1 - q) / x ^ 2) *
        (∫ u : ℝ in Set.Ioi 0, slowLaplaceKernel (q + 1) m x u) := by
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [slowKernelSpatialDerivative_eq q m x hu, slowLaplaceKernel_eq]
  simp only [add_sub_cancel_right]

/-- The actual regularized definition satisfies the derivative recurrence
on the full parameter strip, including `q = 0`. -/
theorem hasDerivAt_regularizedSlowSolution_shift (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    HasDerivAt (regularizedSlowSolution q m)
      (-q * regularizedSlowSolution (q + 1) (m + 1) x) x := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have hp : x ^ (-q) = x ^ (-q - 1) * x := by
    calc
      _ = x ^ ((-q - 1) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  have h := hasDerivAt_regularizedSlowSolution q m x hq hx
  rw [regularizedSlowSolution_bracket_eq q m x hq hx.le hx0,
    integral_slowKernelSpatialDerivative_eq_laplace] at h
  rw [regularizedSlowSolution_eq_laplace (q + 1) (m + 1) x hq' hx.le hx0]
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one q, hp]
  have he : -(q + 1) = -q - 1 := by ring
  rw [he]
  field_simp
  ring

theorem hasDerivAt_deriv_regularizedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    HasDerivAt (deriv (regularizedSlowSolution q m))
      (q * (q + 1) * regularizedSlowSolution (q + 2) (m + 2) x) x := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have h := (hasDerivAt_regularizedSlowSolution_shift (q + 1) (m + 1) x hq' hx).const_mul (-q)
  have heq : deriv (regularizedSlowSolution q m) =ᶠ[𝓝 x]
      (fun z => -q * regularizedSlowSolution (q + 1) (m + 1) z) := by
    have hs : {z : ℂ | 0 < z.re} ∈ 𝓝 x :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
    filter_upwards [hs] with z hz
    exact (hasDerivAt_regularizedSlowSolution_shift q m z hq hz).deriv
  have hqq : q + 1 + 1 = q + 2 := by ring
  convert h.congr_of_eventuallyEq heq using 1
  all_goals try with_reducible_and_instances rfl
  simp only [hqq, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowKummerEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Kummer's equation on the regularized parameter strip -/

open MeasureTheory

namespace DefocusingNLS

theorem slowEulerKernel_adjacent (q : ℂ) (m : ℕ) (x : ℂ) {u : ℝ} (hu : 0 < u) :
    slowEulerKernel q (m + 1) x u =
      slowEulerKernel q m x u + slowEulerKernel (q + 1) (m + 1) x u := by
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hb0 : 1 + (u : ℂ) ≠ 0 := by
    have : 0 < (1 + (u : ℂ)).re := by simp <;> linarith
    intro h
    simp [h] at this
  have hp : (u : ℂ) ^ q = (u : ℂ) ^ (q - 1) * (u : ℂ) := by
    calc
      _ = (u : ℂ) ^ (q - 1 + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hu0, Complex.cpow_one]
  have hb : (1 + (u : ℂ)) ^ ((m : ℂ) - q) =
      (1 + (u : ℂ)) ^ ((m : ℂ) - 1 - q) * (1 + (u : ℂ)) := by
    calc
      _ = (1 + (u : ℂ)) ^ (((m : ℂ) - 1 - q) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hb0, Complex.cpow_one]
  have he : ((m + 1 : ℕ) : ℂ) - 1 - (q + 1) = (m : ℂ) - 1 - q := by
    push_cast
    ring
  have he' : ((m + 1 : ℕ) : ℂ) - 1 - q = (m : ℂ) - q := by
    push_cast
    ring
  simp only [slowEulerKernel, he, he', add_sub_cancel_right, hb, hp]
  ring

theorem slowEulerIntegral_adjacent (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    slowEulerIntegral q (m + 1) x =
      slowEulerIntegral q m x + slowEulerIntegral (q + 1) (m + 1) x := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  unfold slowEulerIntegral
  rw [← integral_add (integrable_slowEulerKernel q m x hq hx)
    (integrable_slowEulerKernel (q + 1) (m + 1) x hq' hx)]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu => slowEulerKernel_adjacent q m x hu

theorem slowEulerIntegral_contiguous (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    x * slowEulerIntegral (q + 1) (m + 2) x - (m : ℂ) * slowEulerIntegral q (m + 1) x +
      ((m : ℂ) - q) * slowEulerIntegral q m x = 0 := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have h₀ := slowEulerIntegral_adjacent q m x hq hx
  have h₁ := slowEulerIntegral_adjacent (q + 1) (m + 1) x hq' hx
  have h := slowEuler_integral_relation q m x hq hx
  change x * slowEulerIntegral (q + 2) (m + 2) x +
    (x - (m : ℂ)) * slowEulerIntegral (q + 1) (m + 1) x -
      q * slowEulerIntegral q m x = 0 at h
  have hqq : q + 1 + 1 = q + 2 := by ring
  simp only [hqq, Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at h₁
  linear_combination h + x * h₁ - (m : ℂ) * h₀

theorem regularizedSlowSolution_contiguous (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    regularizedSlowSolution q m x =
      x * regularizedSlowSolution (q + 1) (m + 1) x -
        ((m : ℂ) - 1 - q) * regularizedSlowSolution (q + 1) m x := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have hp : x ^ (-q) = x ^ (-(q + 1)) * x := by
    calc
      _ = x ^ (-(q + 1) + 1) := by congr 1; ring
      _ = _ := by rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  rw [regularizedSlowSolution_eq_laplace (q + 1) (m + 1) x hq' hx hx0,
    regularizedSlowSolution_eq_laplace (q + 1) m x hq' hx hx0]
  unfold regularizedSlowSolution
  rw [regularizedSlowSolution_bracket_eq q m x hq hx hx0, hp]
  field_simp

theorem regularizedSlowSolution_shift_relation (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    x * (q + 1) * regularizedSlowSolution (q + 2) (m + 2) x +
      (x - (m : ℂ)) * regularizedSlowSolution (q + 1) (m + 1) x -
        regularizedSlowSolution q m x = 0 := by
  have hx0 : x ≠ 0 := by intro h; simp [h] at hx
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have hq'' : 0 < (q + 2).re := by change 0 < q.re + 2; linarith
  rw [regularizedSlowSolution_contiguous q m x hq hx.le hx0,
    regularizedSlowSolution_eq_euler_complex (q + 2) (m + 2) x hq'' hx,
    regularizedSlowSolution_eq_euler_complex (q + 1) (m + 1) x hq' hx,
    regularizedSlowSolution_eq_euler_complex (q + 1) m x hq' hx]
  have h := slowEulerIntegral_contiguous (q + 1) m x hq' hx
  have hqq : q + 1 + 1 = q + 2 := by ring
  rw [hqq] at h
  have hg := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (q + 1)
  rw [hqq] at hg
  linear_combination (Complex.Gamma (q + 1))⁻¹ * h -
    x * slowEulerIntegral (q + 2) (m + 2) x * hg

/-- Kummer's equation for the defining regularized integral throughout
`Re(q)>-1`, with positive spatial real part. -/
theorem regularizedSlowSolution_kummer_equation (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    x * deriv (deriv (regularizedSlowSolution q m)) x +
      ((m : ℂ) - x) * deriv (regularizedSlowSolution q m) x -
        q * regularizedSlowSolution q m x = 0 := by
  rw [(hasDerivAt_deriv_regularizedSlowSolution q m x hq hx).deriv,
    (hasDerivAt_regularizedSlowSolution_shift q m x hq hx).deriv]
  linear_combination q * regularizedSlowSolution_shift_relation q m x hq hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowSlitKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The defining integral off the negative spatial ray -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem one_add_real_div_mem_slitPlane_of_slit (x : ℂ) (hx : x ∈ Complex.slitPlane)
    {u : ℝ} (hu : 0 ≤ u) : 1 + (u : ℂ) / x ∈ Complex.slitPlane := by
  rcases Complex.mem_slitPlane_iff.mp hx with hre | him
  · exact one_add_real_div_mem_slitPlane x hre.le hu
  · rcases hu.eq_or_lt with rfl | hu
    · simp
    · apply Complex.mem_slitPlane_iff.mpr
      right
      have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
      simp only [Complex.add_im, Complex.one_im, Complex.div_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, zero_add, zero_div, zero_sub]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hu.ne' him)
        (Complex.normSq_pos.mpr hx0).ne')

theorem continuousOn_regularizedSlowKernel_of_slit (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) :
    ContinuousOn (regularizedSlowKernel q m x) (Set.Ioi 0) := by
  have hp : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (q - 1)) (Set.Ioi 0) :=
    Complex.continuous_ofReal.continuousOn.cpow_const fun u hu =>
      Complex.ofReal_mem_slitPlane.mpr hu
  have hb : Continuous (fun u : ℝ => 1 + (u : ℂ) / x) := by fun_prop
  have hr : ContinuousOn
      (fun u : ℝ => regularizingBracket ((m : ℂ) - 1 - q) x u) (Set.Ioi 0) :=
    (hb.continuousOn.cpow_const fun _ hu =>
      one_add_real_div_mem_slitPlane_of_slit x hx (le_of_lt hu)).sub continuousOn_const
  exact (show ContinuousOn (fun u : ℝ => Complex.exp (-(u : ℂ))) (Set.Ioi 0) by
    fun_prop).mul hp |>.mul hr

theorem integrable_regularizedSlowKernel_of_slit (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    IntegrableOn (regularizedSlowKernel q m x) (Set.Ioi 0) := by
  apply integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mpr
  exact ⟨regularizedSlowKernel_integrableAt_infty q m x (Complex.slitPlane_ne_zero hx),
    regularizedSlowKernel_integrableAt_zero q m x hq,
    (continuousOn_regularizedSlowKernel_of_slit q m x hx).locallyIntegrableOn measurableSet_Ioi⟩

theorem hasDerivAt_regularizedSlowKernel_spatial_of_slit (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun y : ℂ => regularizedSlowKernel q m y u)
      (slowKernelSpatialDerivative q m x u) x := by
  have hx0 := Complex.slitPlane_ne_zero hx
  have hi : HasDerivAt (fun y : ℂ => (u : ℂ) / y) (-(u : ℂ) / x ^ 2) x := by
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      (hasDerivAt_inv hx0).const_mul (u : ℂ)
  have h := (((hi.const_add 1).cpow_const (c := (m : ℂ) - 1 - q)
    (one_add_real_div_mem_slitPlane_of_slit x hx hu)).sub_const 1).const_mul
      (Complex.exp (-(u : ℂ)) * (u : ℂ) ^ (q - 1))
  have he : (m : ℂ) - 1 - q - 1 = (m : ℂ) - 2 - q := by ring
  simpa only [regularizedSlowKernel, slowKernelSpatialDerivative, regularizingBracket, he] using h

theorem integrable_slowKernelSpatialDerivative_of_slit (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    IntegrableOn (slowKernelSpatialDerivative q m x) (Set.Ioi 0) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  have hg : IntegrableOn
      (fun u : ℝ => Complex.exp (-(u : ℂ)) * (u : ℂ) ^ q) (Set.Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_neg, add_sub_cancel_right] using
      Complex.GammaIntegral_convergent hq'
  have hi := ((integrable_regularizedSlowKernel_of_slit (q + 1) m x
    (by change -1 < q.re + 1; linarith) hx).add hg).const_mul
      (-((m : ℂ) - 1 - q) / x ^ 2)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (slowKernelSpatialDerivative_eq q m x hu).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowSlitDomination
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform bounds near the nonzero imaginary spatial boundary -/

open MeasureTheory

namespace DefocusingNLS

theorem norm_cpow_le_of_norm_bounds (z r : ℂ) (b B : ℝ) (hb : 0 < b)
    (hz : b ≤ ‖z‖) (hB : ‖z‖ ≤ B) :
    ‖z ^ r‖ ≤ Real.exp (Real.pi * |r.im|) *
      b ^ (min r.re 0) * B ^ (max r.re 0) := by
  have hBpos : 0 < B := (hb.trans_le hz).trans_le hB
  have harg : -(z.arg * r.im) ≤ Real.pi * |r.im| := by
    calc
      _ ≤ |z.arg * r.im| := neg_le_abs _
      _ = |z.arg| * |r.im| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  have hp : ‖z‖ ^ r.re ≤ b ^ (min r.re 0) * B ^ (max r.re 0) := by
    rcases le_total 0 r.re with hr | hr
    · simp only [min_eq_right hr, max_eq_left hr, Real.rpow_zero, one_mul]
      exact Real.rpow_le_rpow (norm_nonneg _) hB hr
    · simp only [min_eq_left hr, max_eq_right hr, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos hb hz hr
  calc
    ‖z ^ r‖ ≤ ‖z‖ ^ r.re * Real.exp (-(z.arg * r.im)) := by
      simpa only [div_eq_mul_inv, ← Real.exp_neg] using Complex.norm_cpow_le z r
    _ ≤ (b ^ (min r.re 0) * B ^ (max r.re 0)) * Real.exp (Real.pi * |r.im|) :=
      mul_le_mul hp (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem one_add_real_div_bounds_of_im (x : ℂ) (c M : ℝ) (hc : 0 < c)
    (hx : c ≤ |x.im|) (hM : ‖x‖ ≤ M) {u : ℝ} (hu : 0 ≤ u) :
    c / M ≤ ‖1 + (u : ℂ) / x‖ ∧ ‖1 + (u : ℂ) / x‖ ≤ 1 + u / c := by
  have hxc : c ≤ ‖x‖ := hx.trans (Complex.abs_im_le_norm x)
  have hxpos : 0 < ‖x‖ := hc.trans_le hxc
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp hxpos.ne'
  have hn : c ≤ ‖x + (u : ℂ)‖ := by
    have h := Complex.abs_im_le_norm (x + (u : ℂ))
    simp only [Complex.add_im, Complex.ofReal_im, add_zero] at h
    exact hx.trans h
  constructor
  · have he : 1 + (u : ℂ) / x = (x + (u : ℂ)) / x := by
      field_simp
    rw [he, norm_div]
    calc
      c / M ≤ c / ‖x‖ := by gcongr
      _ ≤ ‖x + (u : ℂ)‖ / ‖x‖ := by gcongr
  · calc
      ‖1 + (u : ℂ) / x‖ ≤ 1 + u / ‖x‖ := by
        simpa only [norm_one, norm_div, Complex.norm_of_nonneg hu] using
          norm_add_le (1 : ℂ) ((u : ℂ) / x)
      _ ≤ 1 + u / c := by gcongr

theorem slowKernelSpatialDerivative_majorant_of_im (q : ℂ) (m : ℕ)
    (c M : ℝ) (hc : 0 < c) (hM : 0 < M) (x : ℂ)
    (hx : c ≤ |x.im|) (hxM : ‖x‖ ≤ M) {u : ℝ} (hu : 0 < u) :
    ‖slowKernelSpatialDerivative q m x u‖ ≤
      (‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) *
        (c / M) ^ (min ((m : ℂ) - 2 - q).re 0) *
        (1 + c⁻¹) ^ (max ((m : ℂ) - 2 - q).re 0)) *
      (Real.exp (-u) * u ^ q.re +
        Real.exp (-u) * u ^ (q.re + max ((m : ℂ) - 2 - q).re 0)) := by
  let r : ℂ := (m : ℂ) - 2 - q
  let a : ℝ := max r.re 0
  have hb := one_add_real_div_bounds_of_im x c M hc hx hxM hu.le
  have hxc : c ≤ ‖x‖ := hx.trans (Complex.abs_im_le_norm x)
  have hr : Real.exp (Real.pi * |r.im|) = Real.exp (Real.pi * |q.im|) := by simp [r]
  have hp := norm_cpow_le_of_norm_bounds (1 + (u : ℂ) / x) r
    (c / M) (1 + u / c) (div_pos hc hM) hb.1 hb.2
  rw [hr] at hp
  have hpref : ‖(m : ℂ) - 1 - q‖ / ‖x‖ ^ 2 ≤ ‖(m : ℂ) - 1 - q‖ / c ^ 2 := by
    gcongr
  have hpowa : u ^ (q.re - 1) * u = u ^ q.re := by
    calc
      _ = u ^ (q.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (q.re - 1 + 1) := (Real.rpow_add hu _ _).symm
      _ = _ := by congr 1; ring
  calc
    ‖slowKernelSpatialDerivative q m x u‖ =
        (‖(m : ℂ) - 1 - q‖ / ‖x‖ ^ 2) * Real.exp (-u) * u ^ q.re *
          ‖(1 + (u : ℂ) / x) ^ r‖ := by
      simp only [slowKernelSpatialDerivative, norm_mul, norm_div, norm_neg, norm_pow,
        Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
        Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.one_re,
        Complex.norm_of_nonneg hu.le]
      rw [← hpowa]
      ring
    _ ≤ (‖(m : ℂ) - 1 - q‖ / c ^ 2) * Real.exp (-u) * u ^ q.re *
        (Real.exp (Real.pi * |q.im|) * (c / M) ^ (min r.re 0) * (1 + u / c) ^ a) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
          (Real.rpow_nonneg hu.le _)) hp (norm_nonneg _) (by positivity)
    _ ≤ (‖(m : ℂ) - 1 - q‖ / c ^ 2) * Real.exp (-u) * u ^ q.re *
        (Real.exp (Real.pi * |q.im|) * (c / M) ^ (min r.re 0) *
          ((1 + c⁻¹) ^ a * (1 + u ^ a))) := by
      gcongr
      exact one_add_div_rpow_le c a u hc (le_max_right _ _) hu.le
    _ = _ := by
      change _ = (‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) *
        (c / M) ^ (min r.re 0) * (1 + c⁻¹) ^ a) *
        (Real.exp (-u) * u ^ q.re + Real.exp (-u) * u ^ (q.re + a))
      rw [Real.rpow_add hu]
      ring

theorem exists_slowKernelSpatialDerivative_majorant_of_im (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) (c M : ℝ) (hc : 0 < c) (hM : 0 < M) :
    ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ x : ℂ, c ≤ |x.im| → ‖x‖ ≤ M → ∀ u : ℝ, 0 < u →
        ‖slowKernelSpatialDerivative q m x u‖ ≤ bound u := by
  let a : ℝ := max ((m : ℂ) - 2 - q).re 0
  let C : ℝ := ‖(m : ℂ) - 1 - q‖ / c ^ 2 * Real.exp (Real.pi * |q.im|) *
    (c / M) ^ (min ((m : ℂ) - 2 - q).re 0) * (1 + c⁻¹) ^ a
  refine ⟨fun u => C * (Real.exp (-u) * u ^ q.re + Real.exp (-u) * u ^ (q.re + a)), ?_, ?_⟩
  · apply Integrable.const_mul
    exact (integrable_exp_neg_mul_rpow q.re hq).add
      (integrable_exp_neg_mul_rpow (q.re + a) (by
        have : 0 ≤ a := le_max_right _ _
        linarith))
  · intro x hx hxM u hu
    exact slowKernelSpatialDerivative_majorant_of_im q m c M hc hM x hx hxM hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowSpatialBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial holomorphy across the nonzero imaginary boundary -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem hasDerivAt_integral_regularizedSlowKernel_of_im_ne_zero
    (q : ℂ) (m : ℕ) (x : ℂ) (hq : -1 < q.re) (hx : x.im ≠ 0) :
    HasDerivAt (fun z : ℂ => ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m z u)
      (∫ u : ℝ in Set.Ioi 0, slowKernelSpatialDerivative q m x u) x := by
  let c : ℝ := |x.im| / 2
  let M : ℝ := ‖x‖ + 1
  have hc : 0 < c := half_pos (abs_pos.mpr hx)
  have hM : 0 < M := by dsimp [M] <;> positivity
  let s : Set ℂ := {z | c < |z.im| ∧ ‖z‖ < M}
  have hs : s ∈ 𝓝 x := by
    apply ((isOpen_lt continuous_const Complex.continuous_im.abs).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds
    constructor
    · dsimp [c]
      linarith [abs_pos.mpr hx]
    · dsimp [M]
      linarith
  have hslit (z : ℂ) (hz : z ∈ s) : z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    exact abs_pos.mp (hc.trans hz.1)
  have hxslit : x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hx)
  obtain ⟨bound, hbound, hle⟩ :=
    exists_slowKernelSpatialDerivative_majorant_of_im q m hq c M hc hM
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun z u => regularizedSlowKernel q m z u)
    (F' := fun z u => slowKernelSpatialDerivative q m z u)
    (bound := bound) hs
    (Eventually.of_forall fun z => (measurable_regularizedSlowKernel q m z).aestronglyMeasurable.restrict)
    (integrable_regularizedSlowKernel_of_slit q m x hq hxslit)
    (integrable_slowKernelSpatialDerivative_of_slit q m x hq hxslit).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z hz
      exact hle z hz.1.le hz.2.le u hu)
    hbound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro z hz
      exact hasDerivAt_regularizedSlowKernel_spatial_of_slit q m z (hslit z hz) hu.le)).2

theorem differentiableAt_regularizedSlowSolution_of_im_ne_zero
    (q : ℂ) (m : ℕ) (x : ℂ) (hq : -1 < q.re) (hx : x.im ≠ 0) :
    DifferentiableAt ℂ (regularizedSlowSolution q m) x := by
  have hp := (hasDerivAt_id x).cpow_const (c := -q)
    (Complex.mem_slitPlane_iff.mpr (Or.inr hx))
  have hi := ((hasDerivAt_integral_regularizedSlowKernel_of_im_ne_zero q m x hq hx).const_mul
    (Complex.Gamma q)⁻¹).const_add 1
  convert! (hp.fun_mul hi).differentiableAt using 1
  all_goals try with_reducible_and_instances rfl

/-- The original integral, on its natural slit domain, supplies the
holomorphic continuation across every nonzero imaginary point. -/
theorem differentiableOn_regularizedSlowSolution_slit (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) :
    DifferentiableOn ℂ (regularizedSlowSolution q m) Complex.slitPlane := by
  intro x hx
  rcases Complex.mem_slitPlane_iff.mp hx with hre | him
  · exact (hasDerivAt_regularizedSlowSolution q m x hq hre).differentiableAt.differentiableWithinAt
  · exact (differentiableAt_regularizedSlowSolution_of_im_ne_zero q m x hq him).differentiableWithinAt

theorem analyticOnNhd_regularizedSlowSolution_slit (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) :
    AnalyticOnNhd ℂ (regularizedSlowSolution q m) Complex.slitPlane :=
  (differentiableOn_regularizedSlowSolution_slit q m hq).analyticOnNhd Complex.isOpen_slitPlane

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowBoundaryEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The slow differential identities on the imaginary boundary -/

open Filter Topology

namespace DefocusingNLS

theorem eq_zero_on_imaginary_boundary {f : ℂ → ℂ} {x : ℂ} (hx : x.re = 0)
    (hf : ContinuousAt f x) (hzero : ∀ y : ℂ, 0 < y.re → f y = 0) : f x = 0 := by
  have ht : Tendsto (fun t : ℝ => x + (t : ℂ)) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + (t : ℂ)) :=
      continuous_const.add Complex.continuous_ofReal
    simpa only [Complex.ofReal_zero, add_zero] using
      (hc.tendsto (0 : ℝ)).mono_left
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have heq : (fun t : ℝ => f (x + (t : ℂ))) =ᶠ[𝓝[>] 0] (fun _ => 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply hzero
    change 0 < x.re + t
    rw [hx, zero_add]
    exact ht
  exact tendsto_nhds_unique (hf.tendsto.comp ht) (tendsto_const_nhds.congr' heq.symm)

theorem regularizedSlowSolution_kummer_equation_closed (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    x * deriv (deriv (regularizedSlowSolution q m)) x +
      ((m : ℂ) - x) * deriv (regularizedSlowSolution q m) x -
        q * regularizedSlowSolution q m x = 0 := by
  rcases hx.eq_or_lt with hx | hx
  · have hxim : x.im ≠ 0 := by
      intro hi
      apply hx0
      apply Complex.ext
      · exact hx.symm
      · exact hi
    have hslit : x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hxim)
    have ha := analyticOnNhd_regularizedSlowSolution_slit q m hq
    have hc₀ := (ha x hslit).continuousAt
    have hc₁ := (ha.deriv x hslit).continuousAt
    have hc₂ := (ha.deriv.deriv x hslit).continuousAt
    apply eq_zero_on_imaginary_boundary hx.symm
    · exact ((continuousAt_id.mul hc₂).add
        ((continuousAt_const.sub continuousAt_id).mul hc₁)).sub (continuousAt_const.mul hc₀)
    · intro y hy
      exact regularizedSlowSolution_kummer_equation q m y hq hy
  · exact regularizedSlowSolution_kummer_equation q m x hq hx

theorem hasDerivAt_regularizedSlowSolution_shift_closed (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    HasDerivAt (regularizedSlowSolution q m)
      (-q * regularizedSlowSolution (q + 1) (m + 1) x) x := by
  rcases hx.eq_or_lt with hx | hx
  · have hxim : x.im ≠ 0 := by
      intro hi
      apply hx0
      apply Complex.ext
      · exact hx.symm
      · exact hi
    have hslit : x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hxim)
    have ha := analyticOnNhd_regularizedSlowSolution_slit q m hq
    have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
    have hb := analyticOnNhd_regularizedSlowSolution_slit (q + 1) (m + 1) hq'
    have he : deriv (regularizedSlowSolution q m) x +
        q * regularizedSlowSolution (q + 1) (m + 1) x = 0 := by
      apply eq_zero_on_imaginary_boundary hx.symm
      · exact (ha.deriv x hslit).continuousAt.add
          (continuousAt_const.mul (hb x hslit).continuousAt)
      · intro y hy
        rw [(hasDerivAt_regularizedSlowSolution_shift q m y hq hy).deriv]
        ring
    have hd := (ha x hslit).differentiableAt.hasDerivAt
    convert hd using 1
    all_goals try with_reducible_and_instances rfl
    linear_combination -he
  · exact hasDerivAt_regularizedSlowSolution_shift q m x hq hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAsymptoticBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform first-order bound for the outgoing slow asymptotic -/

open MeasureTheory

namespace DefocusingNLS

theorem one_add_real_div_bounds_large (x : ℂ) (hx : 0 ≤ x.re) (hxnorm : 1 ≤ ‖x‖)
    {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ ‖1 + (u : ℂ) / x‖ ∧ ‖1 + (u : ℂ) / x‖ ≤ 1 + u := by
  constructor
  · apply le_trans (b := (1 + (u : ℂ) / x).re) _ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.one_re, Complex.div_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, zero_div, add_zero]
    have : 0 ≤ u * x.re / Complex.normSq x :=
      div_nonneg (mul_nonneg hu hx) (Complex.normSq_nonneg x)
    linarith
  · calc
      ‖1 + (u : ℂ) / x‖ ≤ 1 + u / ‖x‖ := by
        simpa only [norm_one, norm_div, Complex.norm_of_nonneg hu] using
          norm_add_le (1 : ℂ) ((u : ℂ) / x)
      _ ≤ 1 + u / 1 := by gcongr
      _ = _ := by ring

theorem hasDerivAt_regularizingBracket_real (r x : ℂ) (hx : 0 ≤ x.re)
    {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun v : ℝ => regularizingBracket r x v)
      (r * (1 + (u : ℂ) / x) ^ (r - 1) / x) u := by
  have h := ((((hasDerivAt_id (u : ℂ)).div_const x).const_add 1).cpow_const
    (c := r) (one_add_real_div_mem_slitPlane x hx hu)).sub_const 1
  convert! h.comp_ofReal using 1
  all_goals try with_reducible_and_instances rfl
  simp only [id_eq, one_div]
  ring

theorem regularizingBracket_uniform_bound (r x : ℂ) (hx : 0 ≤ x.re)
    (hxnorm : 1 ≤ ‖x‖) {u : ℝ} (hu : 0 ≤ u) :
    ‖regularizingBracket r x u‖ ≤
      (‖r‖ * Real.exp (Real.pi * |r.im|) / ‖x‖) *
        u * (1 + u) ^ (max (r - 1).re 0) := by
  let a : ℝ := max (r - 1).re 0
  let C : ℝ := ‖r‖ * Real.exp (Real.pi * |r.im|) / ‖x‖ * (1 + u) ^ a
  have hd (v : ℝ) (hv : v ∈ Set.Icc 0 u) :=
    hasDerivAt_regularizingBracket_real r x hx hv.1
  have hb (v : ℝ) (hv : v ∈ Set.Ico 0 u) :
      ‖r * (1 + (v : ℂ) / x) ^ (r - 1) / x‖ ≤ C := by
    have hvb := one_add_real_div_bounds_large x hx hxnorm hv.1
    have hp := norm_cpow_le_rpow_max (1 + (v : ℂ) / x) (r - 1) hvb.1
    have him : (r - 1).im = r.im := by simp
    rw [him] at hp
    have hp' : ‖(1 + (v : ℂ) / x) ^ (r - 1)‖ ≤
        Real.exp (Real.pi * |r.im|) * (1 + u) ^ a := by
      apply hp.trans
      gcongr
      exact hvb.2.trans (by linarith [hv.2])
    calc
      _ = ‖r‖ * ‖(1 + (v : ℂ) / x) ^ (r - 1)‖ / ‖x‖ := by rw [norm_div, norm_mul]
      _ ≤ ‖r‖ * (Real.exp (Real.pi * |r.im|) * (1 + u) ^ a) / ‖x‖ := by gcongr
      _ = C := by dsimp [C] <;> ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun v hv => (hd v hv).hasDerivWithinAt) hb u (show u ∈ Set.Icc 0 u from ⟨hu, le_rfl⟩)
  simp only [regularizingBracket, Complex.ofReal_zero, zero_div, add_zero,
    Complex.one_cpow, sub_self, sub_zero] at h
  calc
    _ ≤ C * u := h
    _ = _ := by dsimp [C, a] <;> ring

theorem regularizedSlowKernel_uniform_bound (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : 0 ≤ x.re) (hxnorm : 1 ≤ ‖x‖) {u : ℝ} (hu : 0 < u) :
    ‖regularizedSlowKernel q m x u‖ ≤
      (‖(m : ℂ) - 1 - q‖ * Real.exp (Real.pi * |q.im|) *
        2 ^ (max ((m : ℂ) - 2 - q).re 0) / ‖x‖) *
      (Real.exp (-u) * u ^ q.re +
        Real.exp (-u) * u ^ (q.re + max ((m : ℂ) - 2 - q).re 0)) := by
  let r : ℂ := (m : ℂ) - 1 - q
  let a : ℝ := max ((m : ℂ) - 2 - q).re 0
  have hr : max (r - 1).re 0 = a := by
    have he : r - 1 = (m : ℂ) - 2 - q := by dsimp [r] <;> ring
    rw [he]
  have him : |r.im| = |q.im| := by simp [r]
  have hb := regularizingBracket_uniform_bound r x hx hxnorm hu.le
  rw [hr, him] at hb
  have hpowa : u ^ (q.re - 1) * u = u ^ q.re := by
    calc
      _ = u ^ (q.re - 1) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = u ^ (q.re - 1 + 1) := (Real.rpow_add hu _ _).symm
      _ = _ := by congr 1; ring
  have hp : (1 + u) ^ a ≤ (2 : ℝ) ^ a * (1 + u ^ a) := by
    simpa only [div_one, inv_one, show (1 : ℝ) + 1 = 2 by norm_num] using
      one_add_div_rpow_le 1 a u zero_lt_one (le_max_right _ _) hu.le
  calc
    ‖regularizedSlowKernel q m x u‖ = Real.exp (-u) * u ^ (q.re - 1) *
        ‖regularizingBracket r x u‖ := by
      simp only [regularizedSlowKernel, r, norm_mul, Complex.norm_exp, Complex.neg_re,
        Complex.ofReal_re, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re,
        Complex.one_re]
    _ ≤ Real.exp (-u) * u ^ (q.re - 1) *
        ((‖r‖ * Real.exp (Real.pi * |q.im|) / ‖x‖) * u * (1 + u) ^ a) := by gcongr
    _ = (‖r‖ * Real.exp (Real.pi * |q.im|) / ‖x‖) *
        Real.exp (-u) * u ^ q.re * (1 + u) ^ a := by rw [← hpowa]; ring
    _ ≤ (‖r‖ * Real.exp (Real.pi * |q.im|) / ‖x‖) *
        Real.exp (-u) * u ^ q.re * ((2 : ℝ) ^ a * (1 + u ^ a)) := by gcongr
    _ = _ := by change _ = (‖r‖ * Real.exp (Real.pi * |q.im|) * 2 ^ a / ‖x‖) * _
                rw [Real.rpow_add hu]
                ring

/-- The first outgoing asymptotic is uniform up to both imaginary rays. -/
theorem regularizedSlowSolution_first_remainder (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖x ^ q * regularizedSlowSolution q m x - 1‖ ≤ C / ‖x‖ := by
  let a : ℝ := max ((m : ℂ) - 2 - q).re 0
  let S : ℝ → ℝ := fun u => Real.exp (-u) * u ^ q.re + Real.exp (-u) * u ^ (q.re + a)
  let A : ℝ := ‖(m : ℂ) - 1 - q‖ * Real.exp (Real.pi * |q.im|) * 2 ^ a
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hi : IntegrableOn S (Set.Ioi 0) := by
    apply (integrable_exp_neg_mul_rpow q.re hq).add
    apply integrable_exp_neg_mul_rpow
    have : 0 ≤ a := le_max_right _ _
    linarith
  have hS : 0 ≤ ∫ u : ℝ in Set.Ioi 0, S u := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := le_of_lt hu
    dsimp [S]
    positivity
  refine ⟨‖(Complex.Gamma q)⁻¹‖ * A * (∫ u : ℝ in Set.Ioi 0, S u),
    mul_nonneg (mul_nonneg (norm_nonneg _) hA) hS, ?_⟩
  intro x hx hxnorm
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hxnorm).ne'
  have hI : ‖∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u‖ ≤
      (A / ‖x‖) * (∫ u : ℝ in Set.Ioi 0, S u) := by
    calc
      _ ≤ ∫ u : ℝ in Set.Ioi 0, (A / ‖x‖) * S u := by
        apply norm_integral_le_of_norm_le (hi.const_mul (A / ‖x‖))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact regularizedSlowKernel_uniform_bound q m x hx hxnorm hu
      _ = _ := integral_const_mul _ _
  have hp : x ^ q * x ^ (-q) = 1 := by
    rw [← Complex.cpow_add _ _ hx0, add_neg_cancel, Complex.cpow_zero]
  unfold regularizedSlowSolution
  rw [← mul_assoc, hp, one_mul, add_sub_cancel_left, norm_mul]
  calc
    _ ≤ ‖(Complex.Gamma q)⁻¹‖ * ((A / ‖x‖) * (∫ u : ℝ in Set.Ioi 0, S u)) :=
      mul_le_mul_of_nonneg_left hI (norm_nonneg _)
    _ = _ := by ring

/-- The outgoing solution cannot vanish at any sufficiently large point
of the closed right half-plane. -/
theorem regularizedSlowSolution_nonzero_at_large_norm (q : ℂ) (m : ℕ)
    (hq : -1 < q.re) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℂ, 0 ≤ x.re → R ≤ ‖x‖ →
      regularizedSlowSolution q m x ≠ 0 := by
  obtain ⟨C, hC, hbound⟩ := regularizedSlowSolution_first_remainder q m hq
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro x hx hxnorm hz
  have hn : 1 ≤ ‖x‖ := by linarith
  have hp : 0 < ‖x‖ := zero_lt_one.trans_le hn
  have h := hbound x hx hn
  rw [hz, mul_zero, zero_sub, norm_neg, norm_one] at h
  have h' := (le_div_iff₀ hp).mp h
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowHigherDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Successive derivatives and the Pochhammer normalization -/

open Filter Topology Polynomial

namespace DefocusingNLS

theorem iteratedDeriv_regularizedSlowSolution (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    iteratedDeriv n (regularizedSlowSolution q m) x =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q *
        regularizedSlowSolution (q + n) (m + n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hq' : -1 < (q + n).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hd := (hasDerivAt_regularizedSlowSolution_shift (q + n) (m + n) x hq' hx).const_mul
      ((-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q)
    have he : iteratedDeriv n (regularizedSlowSolution q m) =ᶠ[𝓝 x]
        (fun y => (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q *
          regularizedSlowSolution (q + n) (m + n) y) := by
      have hs : {y : ℂ | 0 < y.re} ∈ 𝓝 x :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
      filter_upwards [hs] with y hy
      exact ih y hy
    rw [iteratedDeriv_succ, (hd.congr_of_eventuallyEq he).deriv,
      ascPochhammer_succ_eval, pow_succ]
    have heq : q + (n + 1 : ℕ) = q + n + 1 := by push_cast <;> ring
    rw [heq, Nat.add_assoc]
    ring

theorem iteratedDeriv_regularizedSlowSolution_closed (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    iteratedDeriv n (regularizedSlowSolution q m) x =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q *
        regularizedSlowSolution (q + n) (m + n) x := by
  rcases hx.eq_or_lt with hx | hx
  · have him : x.im ≠ 0 := by
      intro hi
      apply hx0
      exact Complex.ext hx.symm hi
    have hslit : x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr him)
    have hq' : -1 < (q + n).re := by
      simp only [Complex.add_re, Complex.natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha := analyticOnNhd_regularizedSlowSolution_slit q m hq
    have hb := analyticOnNhd_regularizedSlowSolution_slit (q + n) (m + n) hq'
    have hc : ContinuousAt (iteratedDeriv n (regularizedSlowSolution q m)) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (ha.iterated_deriv n x hslit).continuousAt
    have he : iteratedDeriv n (regularizedSlowSolution q m) x -
        (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q *
          regularizedSlowSolution (q + n) (m + n) x = 0 := by
      apply eq_zero_on_imaginary_boundary hx.symm
      · exact hc.sub (continuousAt_const.mul (hb x hslit).continuousAt)
      · intro y hy
        rw [iteratedDeriv_regularizedSlowSolution n q m y hq hy, sub_self]
    exact sub_eq_zero.mp he
  · exact iteratedDeriv_regularizedSlowSolution n q m x hq hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowJetUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Nonvanishing of the slow-solution jet

The differential equation determines all higher derivatives from the first
two. Analytic uniqueness and the proved leading asymptotic exclude a common
zero of the value and first derivative.
-/

open Filter Topology Set

namespace DefocusingNLS

theorem hasDerivAt_iteratedDeriv_slow (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : x ∈ Complex.slitPlane) :
    HasDerivAt (iteratedDeriv n (regularizedSlowSolution q m))
      (iteratedDeriv (n + 1) (regularizedSlowSolution q m) x) x := by
  have ha := (analyticOnNhd_regularizedSlowSolution_slit q m hq).iterated_deriv n x hx
  rw [← iteratedDeriv_eq_iterate] at ha
  simpa only [iteratedDeriv_succ] using ha.differentiableAt.hasDerivAt

theorem slow_higher_ode (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 < x.re) :
    x * iteratedDeriv (n + 2) (regularizedSlowSolution q m) x +
      ((m : ℂ) + n - x) * iteratedDeriv (n + 1) (regularizedSlowSolution q m) x -
      (q + n) * iteratedDeriv n (regularizedSlowSolution q m) x = 0 := by
  induction n generalizing x with
  | zero =>
      simpa only [Nat.cast_zero, add_zero, iteratedDeriv_succ, iteratedDeriv_zero] using
        regularizedSlowSolution_kummer_equation q m x hq hx
  | succ n ih =>
      let H := regularizedSlowSolution q m
      have hd (k : ℕ) := hasDerivAt_iteratedDeriv_slow k q m x hq
        (Complex.mem_slitPlane_iff.mpr (Or.inl hx))
      have hF := (((hasDerivAt_id x).fun_mul (hd (n + 2))).add
        (((hasDerivAt_const x ((m : ℂ) + n)).sub (hasDerivAt_id x)).fun_mul
          (hd (n + 1)))).sub ((hd n).const_mul (q + n))
      have he : (fun z => z * iteratedDeriv (n + 2) H z +
          ((m : ℂ) + n - z) * iteratedDeriv (n + 1) H z -
          (q + n) * iteratedDeriv n H z) =ᶠ[𝓝 x] (fun _ => 0) := by
        have hu : {z : ℂ | 0 < z.re} ∈ 𝓝 x :=
          (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hx
        filter_upwards [hu] with z hz
        exact ih z hz
      have hz := (hF.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const x (0 : ℂ))
      simp only [one_mul, zero_sub, neg_mul, Pi.sub_apply, id_eq] at hz
      change x * iteratedDeriv (n + 1 + 2) H x +
        ((m : ℂ) + (n + 1 : ℕ) - x) * iteratedDeriv (n + 1 + 1) H x -
        (q + (n + 1 : ℕ)) * iteratedDeriv (n + 1) H x = 0
      push_cast
      simp only [show n + 1 + 2 = n + 2 + 1 by omega,
        show n + 1 + 1 = n + 2 by omega] at *
      linear_combination hz

theorem slow_higher_ode_closed (n : ℕ) (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    x * iteratedDeriv (n + 2) (regularizedSlowSolution q m) x +
      ((m : ℂ) + n - x) * iteratedDeriv (n + 1) (regularizedSlowSolution q m) x -
      (q + n) * iteratedDeriv n (regularizedSlowSolution q m) x = 0 := by
  rcases hx.eq_or_lt with hx | hx
  · have him : x.im ≠ 0 := by
      intro h
      exact hx0 (Complex.ext hx.symm h)
    have hslit := Complex.mem_slitPlane_iff.mpr (Or.inr him)
    have hc (k : ℕ) : ContinuousAt (iteratedDeriv k (regularizedSlowSolution q m)) x :=
      (hasDerivAt_iteratedDeriv_slow k q m x hq hslit).continuousAt
    apply eq_zero_on_imaginary_boundary hx.symm
    · exact ((continuousAt_id.mul (hc (n + 2))).add
        ((continuousAt_const.sub continuousAt_id).mul (hc (n + 1)))).sub
        (continuousAt_const.mul (hc n))
    · intro z hz
      exact slow_higher_ode n q m z hq hz
  · exact slow_higher_ode n q m x hq hx

theorem regularizedSlowSolution_jet_nonzero (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : -1 < q.re) (hx : 0 ≤ x.re) (hx0 : x ≠ 0) :
    regularizedSlowSolution q m x ≠ 0 ∨ deriv (regularizedSlowSolution q m) x ≠ 0 := by
  by_contra h
  push Not at h
  have hd : ∀ n, iteratedDeriv n (regularizedSlowSolution q m) x = 0 := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact h.1
    | one => simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h.2
    | more n hn hn1 =>
        have he := slow_higher_ode_closed n q m x hq hx hx0
        rw [hn, hn1, mul_zero, mul_zero, add_zero, sub_zero] at he
        exact (mul_eq_zero.mp he).resolve_left hx0
  have hslit : x ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    rcases hx.eq_or_lt with hx | hx
    · right
      intro him
      exact hx0 (Complex.ext hx.symm him)
    · exact Or.inl hx
  have ha := analyticOnNhd_regularizedSlowSolution_slit q m hq
  have htop : analyticOrderAt (regularizedSlowSolution q m) x = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha x hslit)).mpr
      (fun i _ => hd i)
  have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (Complex.starConvex_one_slitPlane.isPathConnected (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).isConnected.isPreconnected
    hslit (analyticOrderAt_eq_top.mp htop)
  obtain ⟨R, hR, hnonzero⟩ := regularizedSlowSolution_nonzero_at_large_norm q m hq
  have hr : 0 < R + 1 := by linarith
  have hzero := he (Complex.ofReal_mem_slitPlane.mpr hr)
  exact hnonzero _ (by simpa using hr.le)
    (by rw [Complex.norm_of_nonneg hr.le]; linarith) hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LaguerrePolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Laguerre polynomials used in the slow-solution projection

The normalization is `Lₙ(0) = 1`, with weight `exp (-t)` on the positive ray.
The differential and derivative identities hold as polynomial identities.
-/

namespace DefocusingNLS

open Polynomial

noncomputable def laguerreCoefficient (n k : ℕ) : ℂ :=
  (-1) ^ k * (n.choose k : ℂ) / (k.factorial : ℂ)

noncomputable def laguerrePolynomial (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (laguerreCoefficient n k)

theorem laguerreCoefficient_eq_zero (n k : ℕ) (h : n < k) :
    laguerreCoefficient n k = 0 := by
  simp [laguerreCoefficient, Nat.choose_eq_zero_of_lt h]

@[simp] theorem coeff_laguerrePolynomial (n k : ℕ) :
    (laguerrePolynomial n).coeff k = laguerreCoefficient n k := by
  by_cases h : k < n + 1
  · simp [laguerrePolynomial, Polynomial.coeff_monomial,
      Finset.mem_range, h]
  · have hnk : n < k := by omega
    simp [laguerrePolynomial, Polynomial.coeff_monomial,
      Finset.mem_range, h, laguerreCoefficient_eq_zero n k hnk]

@[simp] theorem laguerreCoefficient_zero (n : ℕ) : laguerreCoefficient n 0 = 1 := by
  simp [laguerreCoefficient]

@[simp] theorem laguerrePolynomial_eval_zero (n : ℕ) :
    (laguerrePolynomial n).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_laguerrePolynomial, laguerreCoefficient_zero]

@[simp] theorem laguerrePolynomial_zero : laguerrePolynomial 0 = 1 := by
  ext k
  cases k <;> simp [laguerreCoefficient, Polynomial.coeff_one]

theorem laguerreCoefficient_recurrence (n k : ℕ) :
    ((k : ℂ) + 1) ^ 2 * laguerreCoefficient n (k + 1) +
      ((n : ℂ) - k) * laguerreCoefficient n k = 0 := by
  by_cases hkn : k ≤ n
  · have hc : (n.choose (k + 1) : ℂ) * ((k : ℂ) + 1) =
        (n.choose k : ℂ) * ((n : ℂ) - k) := by
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    simp only [laguerreCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
    linear_combination -((-1 : ℂ) ^ k) * hc
  · have hnk : n < k := by omega
    rw [laguerreCoefficient_eq_zero n k hnk,
      laguerreCoefficient_eq_zero n (k + 1) (by omega)]
    ring

/-- `t Lₙ'' + (1-t)Lₙ' + n Lₙ = 0`, as a polynomial identity. -/
theorem laguerrePolynomial_differential_equation (n : ℕ) :
    X * (laguerrePolynomial n).derivative.derivative +
      (1 - X) * (laguerrePolynomial n).derivative +
      C (n : ℂ) * laguerrePolynomial n = 0 := by
  ext k
  cases k with
  | zero =>
      simpa [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_derivative,
        sub_mul, Polynomial.coeff_C_mul] using laguerreCoefficient_recurrence n 0
  | succ k =>
      simp only [Polynomial.coeff_add, sub_mul, one_mul,
        Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
        Polynomial.coeff_C_mul, coeff_laguerrePolynomial, Polynomial.coeff_zero]
      have h := laguerreCoefficient_recurrence n (k + 1)
      push_cast at h ⊢
      linear_combination h

theorem laguerreCoefficient_derivative_step (n k : ℕ) :
    ((k : ℂ) + 1) * (laguerreCoefficient (n + 1) (k + 1) -
      laguerreCoefficient n (k + 1)) = -laguerreCoefficient n k := by
  have hc : ((n + 1).choose (k + 1) : ℂ) =
      (n.choose k : ℂ) + (n.choose (k + 1) : ℂ) := by
    exact_mod_cast Nat.choose_succ_succ' n k
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  simp only [laguerreCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, pow_succ]
  rw [hc]
  field_simp
  ring

theorem laguerrePolynomial_derivative_step (n : ℕ) :
    (laguerrePolynomial (n + 1)).derivative =
      (laguerrePolynomial n).derivative - laguerrePolynomial n := by
  ext k
  simp only [Polynomial.coeff_sub, Polynomial.coeff_derivative, coeff_laguerrePolynomial]
  have h := laguerreCoefficient_derivative_step n k
  linear_combination h

/-- The derivative has the finite triangular expansion used in projection. -/
theorem laguerrePolynomial_derivative (n : ℕ) :
    (laguerrePolynomial n).derivative =
      -∑ j ∈ Finset.range n, laguerrePolynomial j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [laguerrePolynomial_derivative_step, ih, Finset.sum_range_succ]
      ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LaguerreOrthogonality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Algebraic Laguerre orthogonality

The factorial moment functional realizes integration against `exp (-t)` on
the positive ray. Integration by parts becomes a finite polynomial identity.
-/

namespace DefocusingNLS

open Polynomial

noncomputable def laguerreMoment : ℂ[X] →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun n => (n.factorial : ℂ) • LinearMap.id

@[simp] theorem laguerreMoment_monomial (n : ℕ) (a : ℂ) :
    laguerreMoment (monomial n a) = (n.factorial : ℂ) * a := by
  simp [laguerreMoment, Polynomial.lsum]

@[simp] theorem laguerreMoment_C (a : ℂ) : laguerreMoment (C a) = a := by
  simpa using laguerreMoment_monomial 0 a

@[simp] theorem laguerreMoment_C_mul (a : ℂ) (p : ℂ[X]) :
    laguerreMoment (C a * p) = a * laguerreMoment p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The boundary term in integration by parts at zero. -/
theorem laguerreMoment_derivative_sub (p : ℂ[X]) :
    laguerreMoment (p.derivative - p) = -p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, map_sub, Polynomial.coeff_add] at hp hq ⊢
      linear_combination hp + hq
  | monomial n a =>
      cases n with
      | zero => simp
      | succ n =>
          simp [Nat.factorial_succ]
          ring

noncomputable def laguerreOperator (p : ℂ[X]) : ℂ[X] :=
  X * p.derivative.derivative + (1 - X) * p.derivative

/-- The Laguerre operator is symmetric for the factorial moment functional. -/
theorem laguerreMoment_green (p q : ℂ[X]) :
    laguerreMoment (laguerreOperator p * q) =
      -laguerreMoment (X * p.derivative * q.derivative) := by
  have h := laguerreMoment_derivative_sub (X * p.derivative * q)
  have he : (X * p.derivative * q).derivative - X * p.derivative * q =
      laguerreOperator p * q + X * p.derivative * q.derivative := by
    simp only [laguerreOperator, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  rw [he, map_add] at h
  simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, neg_zero] at h
  linear_combination h

theorem laguerreOperator_laguerrePolynomial (n : ℕ) :
    laguerreOperator (laguerrePolynomial n) = -C (n : ℂ) * laguerrePolynomial n := by
  have h := laguerrePolynomial_differential_equation n
  dsimp [laguerreOperator]
  linear_combination h

theorem laguerreMoment_orthogonal (n m : ℕ) (hnm : n ≠ m) :
    laguerreMoment (laguerrePolynomial n * laguerrePolynomial m) = 0 := by
  have hn := laguerreMoment_green (laguerrePolynomial n) (laguerrePolynomial m)
  have hm := laguerreMoment_green (laguerrePolynomial m) (laguerrePolynomial n)
  rw [laguerreOperator_laguerrePolynomial] at hn hm
  simp only [neg_mul, mul_assoc, map_neg, laguerreMoment_C_mul] at hn hm
  rw [mul_comm (laguerrePolynomial m) (laguerrePolynomial n)] at hm
  have he : X * (laguerrePolynomial m).derivative * (laguerrePolynomial n).derivative =
      X * (laguerrePolynomial n).derivative * (laguerrePolynomial m).derivative := by ring
  simp only [mul_assoc] at he
  rw [he] at hm
  have hz : ((n : ℂ) - m) *
      laguerreMoment (laguerrePolynomial n * laguerrePolynomial m) = 0 := by
    linear_combination hm - hn
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hnm))

theorem laguerreMoment_derivative_self (n : ℕ) :
    laguerreMoment ((laguerrePolynomial n).derivative * laguerrePolynomial n) = 0 := by
  rw [laguerrePolynomial_derivative, neg_mul, map_neg, Finset.sum_mul, map_sum]
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro j hj
  exact laguerreMoment_orthogonal j n (Nat.ne_of_lt (Finset.mem_range.mp hj))

/-- This normalization gives squared norm one for every degree. -/
theorem laguerreMoment_self (n : ℕ) :
    laguerreMoment (laguerrePolynomial n * laguerrePolynomial n) = 1 := by
  have h := laguerreMoment_derivative_sub (laguerrePolynomial n * laguerrePolynomial n)
  rw [Polynomial.derivative_mul, map_sub, map_add,
    laguerreMoment_derivative_self, mul_comm (laguerrePolynomial n),
    laguerreMoment_derivative_self] at h
  simp only [Polynomial.mul_coeff_zero, coeff_laguerrePolynomial,
    laguerreCoefficient_zero, mul_one] at h
  linear_combination -h

theorem laguerreMoment_orthonormal (n m : ℕ) :
    laguerreMoment (laguerrePolynomial n * laguerrePolynomial m) = if n = m then 1 else 0 := by
  split_ifs with h
  · subst m
    exact laguerreMoment_self n
  · exact laguerreMoment_orthogonal n m h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LaguerreIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integral realization of Laguerre orthogonality -/

namespace DefocusingNLS

open Polynomial MeasureTheory Set
open scoped ComplexConjugate

theorem integrableOn_exp_neg_natPow (n : ℕ) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ n) (Ioi 0) := by
  have hpos : 0 < ((n : ℂ) + 1).re := by simp <;> positivity
  simpa only [add_sub_cancel_right, Complex.cpow_natCast] using
    Complex.GammaIntegral_convergent hpos

theorem integral_exp_neg_natPow (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ n) = n.factorial := by
  have hpos : 0 < ((n : ℂ) + 1).re := by simp <;> positivity
  have h := Complex.Gamma_eq_integral hpos
  rw [Complex.Gamma_nat_eq_factorial] at h
  simpa only [Complex.GammaIntegral, add_sub_cancel_right, Complex.cpow_natCast] using h.symm

theorem integrableOn_exp_neg_polynomial (p : ℂ[X]) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * p.eval (t : ℂ)) (Ioi 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      convert! hp.add hq using 1
      all_goals try with_reducible_and_instances rfl
      funext t
      simp only [Polynomial.eval_add, mul_add, Pi.add_apply]
  | monomial n a =>
      change Integrable _ (volume.restrict (Ioi 0))
      convert! (integrableOn_exp_neg_natPow n).const_mul a using 1
      all_goals try with_reducible_and_instances rfl
      funext t
      simp only [Polynomial.eval_monomial]
      ring

theorem integral_exp_neg_polynomial (p : ℂ[X]) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * p.eval (t : ℂ)) = laguerreMoment p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add]
      rw [integral_add (integrableOn_exp_neg_polynomial p)
        (integrableOn_exp_neg_polynomial q), hp, hq, map_add]
  | monomial n a =>
      simp only [Polynomial.eval_monomial, laguerreMoment_monomial]
      simp_rw [mul_left_comm (Real.exp (-_) : ℂ) a]
      rw [integral_const_mul, integral_exp_neg_natPow]
      ring

@[simp] theorem conj_laguerreCoefficient (n k : ℕ) :
    conj (laguerreCoefficient n k) = laguerreCoefficient n k := by
  simp [laguerreCoefficient]

@[simp] theorem conj_laguerrePolynomial_eval (n : ℕ) (t : ℝ) :
    conj ((laguerrePolynomial n).eval (t : ℂ)) =
      (laguerrePolynomial n).eval (t : ℂ) := by
  simp [laguerrePolynomial, Polynomial.eval_finsetSum, map_sum,
    Polynomial.eval_monomial]

theorem integral_laguerre_orthonormal (n m : ℕ) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) *
      conj ((laguerrePolynomial n).eval (t : ℂ)) *
      (laguerrePolynomial m).eval (t : ℂ)) = if n = m then 1 else 0 := by
  simp only [conj_laguerrePolynomial_eval]
  simp_rw [mul_assoc, ← Polynomial.eval_mul]
  rw [integral_exp_neg_polynomial, laguerreMoment_orthonormal]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LaguerreProjection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation in Laguerre coefficients

Integration by parts gives the triangular derivative rule directly. No
interchange of an infinite Laguerre expansion and differentiation is needed.
-/

open Filter Topology MeasureTheory Set

namespace DefocusingNLS

noncomputable def laguerreValue (n : ℕ) (t : ℝ) : ℂ :=
  (laguerrePolynomial n).eval (t : ℂ)

noncomputable def laguerreIntegrand (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * f t * laguerreValue n t

noncomputable def laguerreCoefficientIntegral (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), laguerreIntegrand f n t

theorem hasDerivAt_laguerreValue (n : ℕ) (t : ℝ) :
    HasDerivAt (laguerreValue n) (-∑ j ∈ Finset.range n, laguerreValue j t) t := by
  have h := ((laguerrePolynomial n).hasDerivAt (t : ℂ)).comp_ofReal
  rw [laguerrePolynomial_derivative] at h
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Polynomial.eval_neg, Polynomial.eval_finsetSum, laguerreValue]

theorem hasDerivAt_laguerreIntegrand (f f' : ℝ → ℂ) (n : ℕ) (t : ℝ)
    (hf : HasDerivAt f (f' t) t) :
    HasDerivAt (laguerreIntegrand f n)
      (laguerreIntegrand f' n t - laguerreIntegrand f n t -
        ∑ j ∈ Finset.range n, laguerreIntegrand f j t) t := by
  have he := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
  have h := (he.fun_mul hf).fun_mul (hasDerivAt_laguerreValue n t)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [laguerreIntegrand, neg_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_one, mul_neg, Finset.mul_sum, Function.comp_apply]
  ring

/-- A weighted derivative coefficient is a finite partial sum minus the
boundary value. Both endpoint limits follow from the integrability hypotheses. -/
theorem laguerreCoefficientIntegral_derivative (f f' : ℝ → ℂ) (n : ℕ)
    (hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hi : ∀ j, IntegrableOn (laguerreIntegrand f j) (Ioi 0))
    (hi' : IntegrableOn (laguerreIntegrand f' n) (Ioi 0)) :
    laguerreCoefficientIntegral f' n =
      -f 0 + ∑ j ∈ Finset.range (n + 1), laguerreCoefficientIntegral f j := by
  let D : ℝ → ℂ := fun t => laguerreIntegrand f' n t - laguerreIntegrand f n t -
    ∑ j ∈ Finset.range n, laguerreIntegrand f j t
  have hsum : IntegrableOn (fun t => ∑ j ∈ Finset.range n, laguerreIntegrand f j t)
      (Ioi 0) := integrable_finsetSum _ (fun j _ => hi j)
  have hD : IntegrableOn D (Ioi 0) := (hi'.sub (hi n)).sub hsum
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (laguerreIntegrand f n) (D t) t :=
    hasDerivAt_laguerreIntegrand f f' n t (hf t ht)
  have hcont : ContinuousWithinAt (laguerreIntegrand f n) (Ici 0) 0 := by
    have hp : ContinuousWithinAt (laguerreValue n) (Ici 0) 0 :=
      (hasDerivAt_laguerreValue n 0).continuousAt.continuousWithinAt
    have he : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) 0 := by fun_prop
    exact (he.continuousWithinAt.mul hc).mul hp
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hD (hi n)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hD hlim
  have hz : laguerreIntegrand f n 0 = f 0 := by
    simp [laguerreIntegrand, laguerreValue]
  rw [hz, zero_sub] at h
  dsimp only [D] at h
  have hisub : IntegrableOn (fun t => laguerreIntegrand f' n t -
      laguerreIntegrand f n t) (Ioi 0) := hi'.sub (hi n)
  rw [integral_sub hisub hsum, integral_sub hi' (hi n),
    integral_finsetSum _ (fun j _ => hi j)] at h
  change laguerreCoefficientIntegral f' n - laguerreCoefficientIntegral f n -
    ∑ j ∈ Finset.range n, laguerreCoefficientIntegral f j = -f 0 at h
  rw [Finset.sum_range_succ]
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ShiftedSlowSolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The translated slow solution used in the Laguerre calculation -/

namespace DefocusingNLS

noncomputable def shiftedSlowSolution (q : ℂ) (m : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  regularizedSlowSolution q m ((t : ℂ) - s)

theorem shifted_argument_mem_slitPlane (s : ℂ) (hs : s.im ≠ 0) (t : ℝ) :
    (t : ℂ) - s ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, ne_eq, neg_eq_zero] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial bounds for the slow solution and all its derivatives -/

open Polynomial

namespace DefocusingNLS

theorem regularizedSlowSolution_polynomial_bound (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖regularizedSlowSolution q m x‖ ≤ C * ‖x‖ ^ (max (-q.re) 0) := by
  obtain ⟨A, hA, hbound⟩ := regularizedSlowSolution_first_remainder q m hq
  refine ⟨Real.exp (Real.pi * |q.im|) * (A + 1), by positivity, ?_⟩
  intro x hx hxnorm
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hxnorm).ne'
  have hnorm : ‖x ^ q * regularizedSlowSolution q m x‖ ≤ A + 1 := by
    calc
      _ ≤ ‖x ^ q * regularizedSlowSolution q m x - 1‖ + 1 := by
        simpa only [norm_one] using norm_le_norm_sub_add
          (x ^ q * regularizedSlowSolution q m x) 1
      _ ≤ A / ‖x‖ + 1 := add_le_add (hbound x hx hxnorm) le_rfl
      _ ≤ A + 1 := add_le_add (div_le_self hA hxnorm) le_rfl
  have hp : x ^ (-q) * (x ^ q * regularizedSlowSolution q m x) =
      regularizedSlowSolution q m x := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ hx0, neg_add_cancel, Complex.cpow_zero, one_mul]
  have hpow := norm_cpow_le_rpow_max x (-q) hxnorm
  simp only [Complex.neg_im, abs_neg, Complex.neg_re] at hpow
  calc
    _ = ‖x ^ (-q)‖ * ‖x ^ q * regularizedSlowSolution q m x‖ := by rw [← norm_mul, hp]
    _ ≤ (Real.exp (Real.pi * |q.im|) * ‖x‖ ^ (max (-q.re) 0)) * (A + 1) :=
      mul_le_mul hpow hnorm (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem iteratedDeriv_regularizedSlowSolution_polynomial_bound
    (n : ℕ) (q : ℂ) (m : ℕ) (hq : -1 < q.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, 0 ≤ x.re → 1 ≤ ‖x‖ →
      ‖iteratedDeriv n (regularizedSlowSolution q m) x‖ ≤
        C * ‖x‖ ^ (max (-(q + n).re) 0) := by
  have hq' : -1 < (q + n).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨A, hA, hbound⟩ := regularizedSlowSolution_polynomial_bound (q + n) (m + n) hq'
  refine ⟨‖(-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q‖ * A, mul_nonneg (norm_nonneg _) hA, ?_⟩
  intro x hx hxnorm
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hxnorm).ne'
  rw [iteratedDeriv_regularizedSlowSolution_closed n q m x hq hx hx0, norm_mul]
  calc
    _ ≤ ‖(-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval q‖ *
        (A * ‖x‖ ^ (max (-(q + n).re) 0)) :=
      mul_le_mul_of_nonneg_left (hbound x hx hxnorm) (norm_nonneg _)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ShiftedSlowGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted integrability of the shifted slow solution

Every spatial derivative has polynomial growth along the translated positive
ray. Exponential weighting therefore makes its product with any polynomial
integrable, as required in the Laguerre projection.
-/

open Filter Topology Asymptotics MeasureTheory Set Polynomial

namespace DefocusingNLS

noncomputable def shiftedSlowDerivative (n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  iteratedDeriv n (regularizedSlowSolution q m) ((t : ℂ) - s)

@[simp] theorem shiftedSlowDerivative_zero (q : ℂ) (m : ℕ) (s : ℂ) :
    shiftedSlowDerivative 0 q m s = shiftedSlowSolution q m s := rfl

theorem hasDerivAt_shiftedSlowDerivative (n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hs : s.im ≠ 0) (t : ℝ) :
    HasDerivAt (shiftedSlowDerivative n q m s)
      (shiftedSlowDerivative (n + 1) q m s t) t := by
  have ha := (analyticOnNhd_regularizedSlowSolution_slit q m hq).iterated_deriv n
  rw [← iteratedDeriv_eq_iterate] at ha
  have hh := (ha _ (shifted_argument_mem_slitPlane s hs t)).differentiableAt.hasDerivAt
  rw [← iteratedDeriv_succ] at hh
  have h := (hh.comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).sub_const s)).comp_ofReal
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [shiftedSlowDerivative, mul_one]

theorem continuous_shiftedSlowDerivative (n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hs : s.im ≠ 0) : Continuous (shiftedSlowDerivative n q m s) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_shiftedSlowDerivative n q m s hq hs t).continuousAt

theorem shiftedSlowDerivative_isBigO_rpow (n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hs : s.re = 0) :
    shiftedSlowDerivative n q m s =O[atTop]
      (fun t : ℝ => t ^ (max (-(q + n).re) 0)) := by
  let a := max (-(q + n).re) 0
  obtain ⟨C, hC, hb⟩ := iteratedDeriv_regularizedSlowSolution_polynomial_bound n q m hq
  refine isBigO_iff.mpr ⟨C * (1 + ‖s‖) ^ a, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hxre : ((t : ℂ) - s).re = t := by simp [hs]
  have hxnorm : 1 ≤ ‖(t : ℂ) - s‖ :=
    ht.trans (by simpa [hxre] using Complex.re_le_norm ((t : ℂ) - s))
  have hxn : ‖(t : ℂ) - s‖ ≤ (1 + ‖s‖) * t := by
    calc
      _ ≤ ‖(t : ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = t + ‖s‖ := by rw [Complex.norm_of_nonneg ht0]
      _ ≤ (1 + ‖s‖) * t := by nlinarith [norm_nonneg s]
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
  calc
    _ ≤ C * ‖(t : ℂ) - s‖ ^ a := hb _ (by simpa [hxre] using ht0) hxnorm
    _ ≤ C * ((1 + ‖s‖) * t) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxn (le_max_right _ _)) hC
    _ = _ := by rw [Real.mul_rpow (by positivity) ht0]; ring

theorem polynomial_eval_isBigO_exp (p : ℂ[X]) (a : ℝ) (ha : 0 < a) :
    (fun t : ℝ => p.eval (t : ℂ)) =O[atTop] (fun t : ℝ => Real.exp (a * t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
      have h : (fun t : ℝ => (t : ℂ) ^ n) =O[atTop]
          (fun t : ℝ => Real.exp (a * t)) := by
        simpa only [← Complex.ofReal_pow, Complex.isBigO_ofReal_left,
          Real.rpow_natCast] using (isLittleO_rpow_exp_pos_mul_atTop (n : ℝ) ha).isBigO
      simpa only [Polynomial.eval_monomial] using h.const_mul_left c

theorem integrableOn_exp_neg_smul_of_isBigO_exp_p1 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c : ℝ} {f : ℝ → E} (hfc : LocallyIntegrableOn f (Ici c))
    (hf : f =O[atTop] fun x : ℝ => Real.exp (a * x)) (hab : a < b) :
    IntegrableOn (fun x : ℝ => Real.exp (-b * x) • f x) (Ici c) := by
  have hloc : LocallyIntegrableOn (fun x : ℝ => Real.exp (-b * x) • f x) (Ici c) :=
    hfc.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  refine hloc.integrableOn_of_isBigO_atTop (g := fun x : ℝ => Real.exp ((a - b) * x))
    (((Asymptotics.isBigO_refl (fun x : ℝ => Real.exp (-b * x)) atTop).smul hf).congr_right
      fun x => by
        simp only [smul_eq_mul, ← Real.exp_add]; ring_nf) ?_
  exact ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hab) |>.congr_fun
    (fun x _ => by congr 1; ring) measurableSet_Ioi⟩

theorem integrableOn_exp_neg_mul_polynomial_of_growth (f : ℝ → ℂ) (p : ℂ[X]) (r : ℝ)
    (hc : ContinuousOn f (Ici 0)) (hf : f =O[atTop] (fun t : ℝ => t ^ r)) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * f t * p.eval (t : ℂ)) (Ioi 0) := by
  have hfe : f =O[atTop] (fun t : ℝ => Real.exp ((1 / 4) * t)) :=
    hf.trans (isLittleO_rpow_exp_pos_mul_atTop r (by norm_num : 0 < (1 / 4 : ℝ))).isBigO
  have hp := polynomial_eval_isBigO_exp p (1 / 4) (by norm_num)
  have hprod : (fun t : ℝ => f t * p.eval (t : ℂ)) =O[atTop]
      (fun t : ℝ => Real.exp ((1 / 2) * t)) := by
    convert hfe.mul hp using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    rw [← Real.exp_add]
    congr 1
    ring
  have hcp : ContinuousOn (fun t : ℝ => f t * p.eval (t : ℂ)) (Ici 0) := by
    apply hc.mul
    exact (p.continuous.comp Complex.continuous_ofReal).continuousOn
  have hi := integrableOn_exp_neg_smul_of_isBigO_exp_p1
    (hcp.locallyIntegrableOn measurableSet_Ici) hprod (by norm_num : (1 / 2 : ℝ) < 1)
  have hi' := hi.mono_set Ioi_subset_Ici_self
  convert! hi' using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [neg_mul, one_mul, Complex.real_smul]
  ring

theorem integrableOn_laguerreIntegrand_shiftedSlowDerivative
    (n j : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    IntegrableOn (laguerreIntegrand (shiftedSlowDerivative n q m s) j) (Ioi 0) :=
  integrableOn_exp_neg_mul_polynomial_of_growth _ _ _
    (continuous_shiftedSlowDerivative n q m s hq hsim).continuousOn
    (shiftedSlowDerivative_isBigO_rpow n q m s hq hsre)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LaguerreHilbert
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Hilbert-space decay of Laguerre coefficients

Multiplication by `exp (-t/2)` puts the weighted problem into the ordinary
complex L² space on the positive ray. Bessel's inequality then proves decay
of coefficients without presupposing completeness of the Laguerre family.
-/

open Filter Topology MeasureTheory Set Asymptotics
open scoped ComplexConjugate

namespace DefocusingNLS

noncomputable def halfWeighted (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-t / 2) : ℂ) * f t

theorem halfWeighted_norm_sq (f : ℝ → ℂ) (t : ℝ) :
    ‖halfWeighted f t‖ ^ 2 = Real.exp (-t) * ‖f t‖ ^ 2 := by
  simp only [halfWeighted, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
  have h : Real.exp (-t / 2) ^ 2 = Real.exp (-t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [h]

theorem halfWeighted_inner (f g : ℝ → ℂ) (t : ℝ) :
    conj (halfWeighted f t) * halfWeighted g t =
      (Real.exp (-t) : ℂ) * conj (f t) * g t := by
  have h : (Real.exp (-t / 2) : ℂ) ^ 2 = (Real.exp (-t) : ℂ) := by
    norm_cast
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [halfWeighted, map_mul, Complex.conj_ofReal]
  calc
    _ = (Real.exp (-t / 2) : ℂ) ^ 2 * conj (f t) * g t := by ring
    _ = _ := by rw [h]

theorem integrableOn_exp_neg_smul_of_isBigO_exp_p0 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b c : ℝ} {f : ℝ → E} (hfc : LocallyIntegrableOn f (Ici c))
    (hf : f =O[atTop] fun x : ℝ => Real.exp (a * x)) (hab : a < b) :
    IntegrableOn (fun x : ℝ => Real.exp (-b * x) • f x) (Ici c) := by
  have hloc : LocallyIntegrableOn (fun x : ℝ => Real.exp (-b * x) • f x) (Ici c) :=
    hfc.continuousOn_smul isClosed_Ici.isLocallyClosed (by fun_prop)
  refine hloc.integrableOn_of_isBigO_atTop (g := fun x : ℝ => Real.exp ((a - b) * x))
    (((Asymptotics.isBigO_refl (fun x : ℝ => Real.exp (-b * x)) atTop).smul hf).congr_right
      fun x => by
        simp only [smul_eq_mul, ← Real.exp_add]; ring_nf) ?_
  exact ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hab) |>.congr_fun
    (fun x _ => by congr 1; ring) measurableSet_Ioi⟩

theorem memLp_halfWeighted_of_exp_bound (f : ℝ → ℂ)
    (hc : Continuous f)
    (hf : f =O[atTop] (fun t : ℝ => Real.exp ((1 / 4) * t))) :
    MemLp (halfWeighted f) 2 (volume.restrict (Ioi 0)) := by
  have hs : (fun t : ℝ => ‖f t‖ ^ 2) =O[atTop]
      (fun t : ℝ => Real.exp ((1 / 2) * t)) := by
    convert hf.norm_left.pow 2 using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hcont : Continuous (fun t : ℝ => ‖f t‖ ^ 2) := hc.norm.pow 2
  have hi := integrableOn_exp_neg_smul_of_isBigO_exp_p0 (c := 0)
    (hcont.continuousOn.locallyIntegrableOn measurableSet_Ici) hs
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hi' : IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖f t‖ ^ 2) (Ioi 0) := by
    simpa only [neg_mul, one_mul, smul_eq_mul] using hi.mono_set Ioi_subset_Ici_self
  have hw : Continuous (halfWeighted f) := by
    unfold halfWeighted
    have he : Continuous (fun t : ℝ => (Real.exp (-t / 2) : ℂ)) := by fun_prop
    exact he.mul hc
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable.restrict).mpr
  change Integrable (fun t => Real.exp (-t) * ‖f t‖ ^ 2)
    (volume.restrict (Ioi 0)) at hi'
  convert! hi' using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  exact halfWeighted_norm_sq f t

theorem memLp_halfWeighted_laguerre (n : ℕ) :
    MemLp (halfWeighted (laguerreValue n)) 2 (volume.restrict (Ioi 0)) := by
  apply memLp_halfWeighted_of_exp_bound
  · exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_laguerreValue n t).continuousAt
  · exact polynomial_eval_isBigO_exp (laguerrePolynomial n) (1 / 4) (by norm_num)

noncomputable def laguerreL2 (n : ℕ) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_halfWeighted_laguerre n).toLp (halfWeighted (laguerreValue n))

theorem inner_laguerreL2_halfWeighted (n : ℕ) (f : ℝ → ℂ)
    (hf : MemLp (halfWeighted f) 2 (volume.restrict (Ioi 0))) :
    inner ℂ (laguerreL2 n) (hf.toLp (halfWeighted f)) = laguerreCoefficientIntegral f n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_halfWeighted_laguerre n).coeFn_toLp, hf.coeFn_toLp] with t hn ht
  rw [RCLike.inner_apply']
  change laguerreL2 n t = halfWeighted (laguerreValue n) t at hn
  rw [hn, ht, halfWeighted_inner]
  simp only [laguerreValue, conj_laguerrePolynomial_eval]
  change (Real.exp (-t) : ℂ) * (laguerrePolynomial n).eval (t : ℂ) * f t =
    (Real.exp (-t) : ℂ) * f t * (laguerrePolynomial n).eval (t : ℂ)
  ring

theorem orthonormal_laguerreL2 : Orthonormal ℂ laguerreL2 := by
  apply orthonormal_iff_ite.mpr
  intro n m
  change inner ℂ (laguerreL2 n)
    ((memLp_halfWeighted_laguerre m).toLp (halfWeighted (laguerreValue m))) = _
  rw [inner_laguerreL2_halfWeighted]
  change (∫ t in Ioi (0 : ℝ), (Real.exp (-t) : ℂ) *
    (laguerrePolynomial m).eval (t : ℂ) * (laguerrePolynomial n).eval (t : ℂ)) = _
  simpa only [conj_laguerrePolynomial_eval, eq_comm] using integral_laguerre_orthonormal m n

theorem laguerreCoefficientIntegral_tendsto_zero (f : ℝ → ℂ)
    (hf : MemLp (halfWeighted f) 2 (volume.restrict (Ioi 0))) :
    Tendsto (laguerreCoefficientIntegral f) atTop (𝓝 0) := by
  have hs := orthonormal_laguerreL2.inner_products_summable (hf.toLp (halfWeighted f))
  simp only [inner_laguerreL2_halfWeighted] at hs
  have hz := hs.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hz
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_TailCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Strict cone for a decaying recurrent tail

Decay of the two tail sums, the Laguerre recurrence, and nontriviality beyond
the cutoff give the strict cone inequality in Lemma `free:cone`.
-/

open Filter Topology

namespace DefocusingNLS

/-- Decay of both tail sums makes the cone form tend to zero. -/
theorem coneForm_tendsto_zero (M : ℝ) (s : ℂ) (B C : ℕ → ℂ)
    (hB : Tendsto B atTop (𝓝 0)) (hC : Tendsto C atTop (𝓝 0)) :
    Tendsto (fun n => coneForm M s (B n) (C n)) atTop (𝓝 0) := by
  have hc : Continuous (fun z : ℂ × ℂ => coneForm M s z.1 z.2) := by
    unfold coneForm
    fun_prop
  simpa [coneForm, Function.comp_def] using
    (hc.tendsto (0, 0)).comp (hB.prodMk_nhds hC)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialProjection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial test functions for the weighted differential equation -/

open Filter Topology MeasureTheory Set Polynomial

namespace DefocusingNLS

noncomputable def weightedPolynomialIntegrand (f : ℝ → ℂ) (p : ℂ[X]) (t : ℝ) : ℂ :=
  (Real.exp (-t) : ℂ) * f t * p.eval (t : ℂ)

noncomputable def weightedPolynomialIntegral (f : ℝ → ℂ) (p : ℂ[X]) : ℂ :=
  ∫ t in Ioi (0 : ℝ), weightedPolynomialIntegrand f p t

noncomputable def weightedPolynomialFunctional (f : ℝ → ℂ)
    (hf : ∀ p, IntegrableOn (weightedPolynomialIntegrand f p) (Ioi 0)) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun := weightedPolynomialIntegral f
  map_add' p q := by
    unfold weightedPolynomialIntegral weightedPolynomialIntegrand
    simp only [Polynomial.eval_add, mul_add]
    exact integral_add (hf p) (hf q)
  map_smul' c p := by
    unfold weightedPolynomialIntegral weightedPolynomialIntegrand
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
    rw [← integral_const_mul]
    congr 1
    funext t
    ring

@[simp] theorem weightedPolynomialFunctional_apply (f : ℝ → ℂ)
    (hf : ∀ p, IntegrableOn (weightedPolynomialIntegrand f p) (Ioi 0)) (p : ℂ[X]) :
    weightedPolynomialFunctional f hf p = weightedPolynomialIntegral f p := rfl

theorem hasDerivAt_weightedPolynomialIntegrand (f f' : ℝ → ℂ) (p : ℂ[X]) (t : ℝ)
    (hf : HasDerivAt f (f' t) t) :
    HasDerivAt (weightedPolynomialIntegrand f p)
      (weightedPolynomialIntegrand f' p t +
        weightedPolynomialIntegrand f (p.derivative - p) t) t := by
  have he := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).ofReal_comp
  have hp := (p.hasDerivAt (t : ℂ)).comp_ofReal
  have h := (he.fun_mul hf).fun_mul hp
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  simp only [weightedPolynomialIntegrand, Polynomial.eval_sub,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Function.comp_apply]
  ring

theorem weightedPolynomialIntegral_derivative (f f' : ℝ → ℂ) (p : ℂ[X])
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hi : ∀ p, IntegrableOn (weightedPolynomialIntegrand f p) (Ioi 0))
    (hi' : IntegrableOn (weightedPolynomialIntegrand f' p) (Ioi 0)) :
    weightedPolynomialIntegral f' p + weightedPolynomialIntegral f (p.derivative - p) =
      -f 0 * p.eval 0 := by
  let D := fun t => weightedPolynomialIntegrand f' p t +
    weightedPolynomialIntegrand f (p.derivative - p) t
  have hD : IntegrableOn D (Ioi 0) := hi'.add (hi _)
  have hderiv (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (weightedPolynomialIntegrand f p) (D t) t :=
    hasDerivAt_weightedPolynomialIntegrand f f' p t (hd t ht)
  have hcont : ContinuousWithinAt (weightedPolynomialIntegrand f p) (Ici 0) 0 := by
    have hp : ContinuousWithinAt (fun t : ℝ => p.eval (t : ℂ)) (Ici 0) 0 :=
      ((p.hasDerivAt (0 : ℂ)).comp_ofReal).continuousAt.continuousWithinAt
    have he : ContinuousAt (fun t : ℝ => (Real.exp (-t) : ℂ)) 0 := by fun_prop
    exact (he.continuousWithinAt.mul hc).mul hp
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hderiv hD (hi p)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hD hlim
  dsimp only [D] at h
  rw [integral_add hi' (hi _)] at h
  simpa [weightedPolynomialIntegral, weightedPolynomialIntegrand] using h

/-- Symmetry of the Laguerre differential operator against a smooth function. -/
theorem weightedPolynomialIntegral_laguerre_operator (f f' f'' : ℝ → ℂ) (p : ℂ[X])
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hd' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hc : ContinuousWithinAt f (Ici 0) 0)
    (hc' : ContinuousWithinAt f' (Ici 0) 0)
    (hi : ∀ p, IntegrableOn (weightedPolynomialIntegrand f p) (Ioi 0))
    (hi' : ∀ p, IntegrableOn (weightedPolynomialIntegrand f' p) (Ioi 0))
    (hi'' : ∀ p, IntegrableOn (weightedPolynomialIntegrand f'' p) (Ioi 0)) :
    weightedPolynomialIntegral f'' (X * p) +
      weightedPolynomialIntegral f' ((1 - X) * p) =
      weightedPolynomialIntegral f (laguerreOperator p) := by
  let F := weightedPolynomialFunctional f hi
  let F' := weightedPolynomialFunctional f' hi'
  let F'' := weightedPolynomialFunctional f'' hi''
  have h1 := weightedPolynomialIntegral_derivative f' f'' (X * p) hd' hc' hi' (hi'' _)
  have h2 := weightedPolynomialIntegral_derivative f f' (X * p.derivative) hd hc hi (hi' _)
  have he1 : (X * p).derivative - X * p - (1 - X) * p = X * p.derivative := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X]
    ring
  have he2 : (X * p.derivative).derivative - X * p.derivative = laguerreOperator p := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, laguerreOperator]
    ring
  change F'' (X * p) + F' ((X * p).derivative - X * p) = _ at h1
  change F' (X * p.derivative) + F ((X * p.derivative).derivative - X * p.derivative) = _ at h2
  simp only [Polynomial.eval_mul, Polynomial.eval_X, zero_mul, mul_zero] at h1 h2
  rw [he2] at h2
  have h3 : F' ((X * p).derivative - X * p) - F' ((1 - X) * p) =
      F' (X * p.derivative) := by rw [← map_sub, he1]
  change F'' (X * p) + F' ((1 - X) * p) = F (laguerreOperator p)
  linear_combination h1 - h2 - h3

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two Laguerre tails of the actual slow solution

The finite-part definitions make the initial values explicit. Integration by
parts identifies them with coefficients of the first and second derivatives.
-/

open Filter Topology

namespace DefocusingNLS

noncomputable def slowLaguerreCoefficient (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  laguerreCoefficientIntegral (shiftedSlowDerivative 0 q m s) n

noncomputable def slowLaguerreB (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  shiftedSlowDerivative 0 q m s 0 - ∑ j ∈ Finset.range n, slowLaguerreCoefficient q m s j

noncomputable def slowLaguerreC (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  -shiftedSlowDerivative 1 q m s 0 - ∑ j ∈ Finset.range n, slowLaguerreB q m s (j + 1)

theorem shiftedSlowDerivative_coefficient_step (k n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    laguerreCoefficientIntegral (shiftedSlowDerivative (k + 1) q m s) n =
      -shiftedSlowDerivative k q m s 0 +
        ∑ j ∈ Finset.range (n + 1),
          laguerreCoefficientIntegral (shiftedSlowDerivative k q m s) j := by
  apply laguerreCoefficientIntegral_derivative
  · intro t _
    exact hasDerivAt_shiftedSlowDerivative k q m s hq hsim t
  · exact (continuous_shiftedSlowDerivative k q m s hq hsim).continuousWithinAt
  · intro j
    exact integrableOn_laguerreIntegrand_shiftedSlowDerivative k j q m s hq hsre hsim
  · exact integrableOn_laguerreIntegrand_shiftedSlowDerivative (k + 1) n q m s hq hsre hsim

@[simp] theorem slowLaguerreB_zero (q : ℂ) (m : ℕ) (s : ℂ) :
    slowLaguerreB q m s 0 = regularizedSlowSolution q m (-s) := by
  simp [slowLaguerreB, shiftedSlowDerivative]

@[simp] theorem slowLaguerreC_zero (q : ℂ) (m : ℕ) (s : ℂ) :
    slowLaguerreC q m s 0 = -deriv (regularizedSlowSolution q m) (-s) := by
  simp [slowLaguerreC, shiftedSlowDerivative, iteratedDeriv_succ]

theorem slowLaguerreB_succ (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) :
    slowLaguerreB q m s (n + 1) = slowLaguerreB q m s n - slowLaguerreCoefficient q m s n := by
  simp only [slowLaguerreB, Finset.sum_range_succ]
  ring

theorem slowLaguerreC_succ (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) :
    slowLaguerreC q m s (n + 1) = slowLaguerreC q m s n - slowLaguerreB q m s (n + 1) := by
  simp only [slowLaguerreC, Finset.sum_range_succ]
  ring

theorem slowLaguerreB_eq_derivative_coefficient (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowLaguerreB q m s (n + 1) =
      -laguerreCoefficientIntegral (shiftedSlowDerivative 1 q m s) n := by
  have h := shiftedSlowDerivative_coefficient_step 0 n q m s hq hsre hsim
  change laguerreCoefficientIntegral (shiftedSlowDerivative 1 q m s) n =
    -shiftedSlowDerivative 0 q m s 0 +
      ∑ j ∈ Finset.range (n + 1), slowLaguerreCoefficient q m s j at h
  unfold slowLaguerreB
  linear_combination h

theorem slowLaguerreC_eq_derivative_coefficients (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowLaguerreC q m s n =
      laguerreCoefficientIntegral (shiftedSlowDerivative 2 q m s) n -
        laguerreCoefficientIntegral (shiftedSlowDerivative 1 q m s) n := by
  have h := shiftedSlowDerivative_coefficient_step 1 n q m s hq hsre hsim
  simp_rw [slowLaguerreC, slowLaguerreB_eq_derivative_coefficient q m s _ hq hsre hsim,
    Finset.sum_neg_distrib]
  rw [Finset.sum_range_succ] at h
  linear_combination -h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreRecurrence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Laguerre recurrence for the actual regularized slow solution -/

open Filter Topology MeasureTheory Set Polynomial

namespace DefocusingNLS

theorem shiftedSlowDerivative_equation (q : ℂ) (M : ℕ) (s : ℂ) (t : ℝ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) (ht : 0 ≤ t) :
    (t : ℂ) * shiftedSlowDerivative 2 q (M + 1) s t +
      (1 - (t : ℂ)) * shiftedSlowDerivative 1 q (M + 1) s t +
      (M : ℂ) * shiftedSlowDerivative 1 q (M + 1) s t -
      s * (shiftedSlowDerivative 2 q (M + 1) s t -
        shiftedSlowDerivative 1 q (M + 1) s t) -
      q * shiftedSlowDerivative 0 q (M + 1) s t = 0 := by
  have hx : 0 ≤ ((t : ℂ) - s).re := by simpa [hsre] using ht
  have hx0 := Complex.slitPlane_ne_zero (shifted_argument_mem_slitPlane s hsim t)
  have h := regularizedSlowSolution_kummer_equation_closed q (M + 1) ((t : ℂ) - s) hq hx hx0
  simp only [shiftedSlowDerivative, iteratedDeriv_succ, iteratedDeriv_zero]
  push_cast at h
  linear_combination h

theorem integrableOn_weightedPolynomial_shiftedSlowDerivative
    (n : ℕ) (q : ℂ) (m : ℕ) (s : ℂ) (p : ℂ[X])
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    IntegrableOn (weightedPolynomialIntegrand (shiftedSlowDerivative n q m s) p) (Ioi 0) :=
  integrableOn_exp_neg_mul_polynomial_of_growth _ _ _
    (continuous_shiftedSlowDerivative n q m s hq hsim).continuousOn
    (shiftedSlowDerivative_isBigO_rpow n q m s hq hsre)

theorem shiftedSlowDerivative_projected_equation (q : ℂ) (M : ℕ) (s : ℂ) (p : ℂ[X])
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    weightedPolynomialIntegral (shiftedSlowDerivative 2 q (M + 1) s) (X * p) +
      weightedPolynomialIntegral (shiftedSlowDerivative 1 q (M + 1) s) ((1 - X) * p) +
      (M : ℂ) * weightedPolynomialIntegral (shiftedSlowDerivative 1 q (M + 1) s) p -
      s * (weightedPolynomialIntegral (shiftedSlowDerivative 2 q (M + 1) s) p -
        weightedPolynomialIntegral (shiftedSlowDerivative 1 q (M + 1) s) p) -
      q * weightedPolynomialIntegral (shiftedSlowDerivative 0 q (M + 1) s) p = 0 := by
  let f := fun n => shiftedSlowDerivative n q (M + 1) s
  let A := weightedPolynomialIntegrand (f 2) (X * p)
  let B := weightedPolynomialIntegrand (f 1) ((1 - X) * p)
  let C := weightedPolynomialIntegrand (f 1) p
  let D := weightedPolynomialIntegrand (f 2) p
  let E := weightedPolynomialIntegrand (f 0) p
  have hi (n : ℕ) (r : ℂ[X]) :
      IntegrableOn (weightedPolynomialIntegrand (f n) r) (Ioi 0) :=
    integrableOn_weightedPolynomial_shiftedSlowDerivative n q (M + 1) s r hq hsre hsim
  have hAB : IntegrableOn (fun t => A t + B t) (Ioi 0) := (hi 2 _).add (hi 1 _)
  have hABC : IntegrableOn (fun t => A t + B t + (M : ℂ) * C t) (Ioi 0) :=
    hAB.add ((hi 1 p).const_mul (M : ℂ))
  have hDC : IntegrableOn (fun t => D t - C t) (Ioi 0) := (hi 2 p).sub (hi 1 p)
  have hsDC : IntegrableOn (fun t => s * (D t - C t)) (Ioi 0) := hDC.const_mul s
  have hqE : IntegrableOn (fun t => q * E t) (Ioi 0) := (hi 0 p).const_mul q
  have hz : (∫ t in Ioi (0 : ℝ), A t + B t + (M : ℂ) * C t -
      s * (D t - C t) - q * E t) = 0 := by
    calc
      _ = ∫ _t in Ioi (0 : ℝ), (0 : ℂ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have h := shiftedSlowDerivative_equation q M s t hq hsre hsim ht.le
        simp only [shiftedSlowDerivative_zero] at h
        dsimp [A, B, C, D, E, f, weightedPolynomialIntegrand]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
          Polynomial.eval_X]
        linear_combination (Real.exp (-t) : ℂ) * p.eval (t : ℂ) * h
      _ = 0 := by simp
  have hABCD : IntegrableOn (fun t => A t + B t + (M : ℂ) * C t -
      s * (D t - C t)) (Ioi 0) := hABC.sub hsDC
  rw [integral_sub hABCD hqE, integral_sub hABC hsDC,
    integral_add hAB ((hi 1 p).const_mul (M : ℂ)), integral_add (hi 2 _) (hi 1 _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (hi 2 p) (hi 1 p)] at hz
  exact hz

/-- The recurrence in Lemma `free:laguerre` now holds for the integral-defined
coefficients of `H`, with no spectral or sequence hypothesis. -/
theorem slowLaguerre_recurrence (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    (q + n) * slowLaguerreCoefficient q (M + 1) s n =
      -(M : ℂ) * slowLaguerreB q (M + 1) s (n + 1) -
        s * slowLaguerreC q (M + 1) s n := by
  let f := fun k => shiftedSlowDerivative k q (M + 1) s
  have hi (k : ℕ) (p : ℂ[X]) :
      IntegrableOn (weightedPolynomialIntegrand (f k) p) (Ioi 0) :=
    integrableOn_weightedPolynomial_shiftedSlowDerivative k q (M + 1) s p hq hsre hsim
  have hg := weightedPolynomialIntegral_laguerre_operator (f 0) (f 1) (f 2)
    (laguerrePolynomial n)
    (fun t _ => hasDerivAt_shiftedSlowDerivative 0 q (M + 1) s hq hsim t)
    (fun t _ => hasDerivAt_shiftedSlowDerivative 1 q (M + 1) s hq hsim t)
    (continuous_shiftedSlowDerivative 0 q (M + 1) s hq hsim).continuousWithinAt
    (continuous_shiftedSlowDerivative 1 q (M + 1) s hq hsim).continuousWithinAt
    (hi 0) (hi 1) (hi 2)
  rw [laguerreOperator_laguerrePolynomial] at hg
  have he : weightedPolynomialIntegral (f 0) (-C (n : ℂ) * laguerrePolynomial n) =
      -(n : ℂ) * weightedPolynomialIntegral (f 0) (laguerrePolynomial n) := by
    change weightedPolynomialFunctional (f 0) (hi 0) _ = _
    rw [neg_mul, map_neg, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    simp only [weightedPolynomialFunctional_apply, neg_mul]
  rw [he] at hg
  have hp := shiftedSlowDerivative_projected_equation q M s (laguerrePolynomial n) hq hsre hsim
  have hb := slowLaguerreB_eq_derivative_coefficient q (M + 1) s n hq hsre hsim
  have hc := slowLaguerreC_eq_derivative_coefficients q (M + 1) s n hq hsre hsim
  change slowLaguerreB q (M + 1) s (n + 1) =
    -weightedPolynomialIntegral (f 1) (laguerrePolynomial n) at hb
  change slowLaguerreC q (M + 1) s n =
    weightedPolynomialIntegral (f 2) (laguerrePolynomial n) -
      weightedPolynomialIntegral (f 1) (laguerrePolynomial n) at hc
  change (q + n) * weightedPolynomialIntegral (f 0) (laguerrePolynomial n) = _
  linear_combination -hp + hg + (M : ℂ) * hb + s * hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowLaguerreDecay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Decay and the convergent cone sum for the actual slow solution -/

open Filter Topology Asymptotics MeasureTheory Set

namespace DefocusingNLS

theorem memLp_halfWeighted_shiftedSlowDerivative (k : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    MemLp (halfWeighted (shiftedSlowDerivative k q m s)) 2 (volume.restrict (Ioi 0)) := by
  apply memLp_halfWeighted_of_exp_bound
    _ (continuous_shiftedSlowDerivative k q m s hq hsim)
  exact (shiftedSlowDerivative_isBigO_rpow k q m s hq hsre).trans
    (isLittleO_rpow_exp_pos_mul_atTop _ (by norm_num : 0 < (1 / 4 : ℝ))).isBigO

theorem shiftedSlowDerivative_laguerre_tendsto_zero (k : ℕ) (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    Tendsto (laguerreCoefficientIntegral (shiftedSlowDerivative k q m s)) atTop (𝓝 0) :=
  laguerreCoefficientIntegral_tendsto_zero _
    (memLp_halfWeighted_shiftedSlowDerivative k q m s hq hsre hsim)

theorem slowLaguerreB_tendsto_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    Tendsto (slowLaguerreB q m s) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [slowLaguerreB_eq_derivative_coefficient q m s _ hq hsre hsim, neg_zero] using
    (shiftedSlowDerivative_laguerre_tendsto_zero 1 q m s hq hsre hsim).neg

theorem slowLaguerreC_tendsto_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    Tendsto (slowLaguerreC q m s) atTop (𝓝 0) := by
  change Tendsto (fun n => slowLaguerreC q m s n) atTop (𝓝 0)
  simp_rw [slowLaguerreC_eq_derivative_coefficients q m s _ hq hsre hsim]
  simpa only [sub_self] using
    (shiftedSlowDerivative_laguerre_tendsto_zero 2 q m s hq hsre hsim).sub
      (shiftedSlowDerivative_laguerre_tendsto_zero 1 q m s hq hsre hsim)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowMatchingColumns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual backward columns and the strict cone away from the removable parameter -/

open Filter Topology Matrix Polynomial

namespace DefocusingNLS

theorem slowLaguerre_backward_relation (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    (q + n - M) * slowLaguerreB q (M + 1) s (n + 1) =
      (q + n) * slowLaguerreB q (M + 1) s n + s * slowLaguerreC q (M + 1) s n := by
  have h := slowLaguerre_recurrence q M s n hq hsre hsim
  have hg : slowLaguerreCoefficient q (M + 1) s n =
      slowLaguerreB q (M + 1) s n - slowLaguerreB q (M + 1) s (n + 1) := by
    rw [slowLaguerreB_succ]
    ring
  rw [hg] at h
  linear_combination -h

theorem slowLaguerre_backwardProduct (q : ℂ) (M K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    backwardProduct M s q K *ᵥ
      ![slowLaguerreB q (M + 1) s K, slowLaguerreC q (M + 1) s K] =
      (ascPochhammer ℂ K).eval q •
        ![regularizedSlowSolution q (M + 1) (-s),
          -deriv (regularizedSlowSolution q (M + 1)) (-s)] := by
  simpa only [slowLaguerreB_zero, slowLaguerreC_zero] using
    backwardProduct_apply (M : ℂ) s q (slowLaguerreB q (M + 1) s)
      (slowLaguerreC q (M + 1) s)
      (fun n => slowLaguerre_backward_relation q M s n hq hsre hsim)
      (fun n => slowLaguerreC_succ q (M + 1) s n) K

theorem slowLaguerre_pair_nonzero (q : ℂ) (M K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hq0 : q ≠ 0) (hK : 0 < K)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowLaguerreB q (M + 1) s K ≠ 0 ∨ slowLaguerreC q (M + 1) s K ≠ 0 := by
  by_contra hn
  push Not at hn
  have hp : (ascPochhammer ℂ K).eval q ≠ 0 := by
    intro hz
    exact hq0 ((pochhammer_zero_iff q K hK hq).mp hz)
  have h := slowLaguerre_backwardProduct q M K s hq hsre hsim
  rw [hn.1, hn.2] at h
  have hv : ![(0 : ℂ), 0] = (0 : Fin 2 → ℂ) := by ext i; fin_cases i <;> rfl
  rw [hv, Matrix.mulVec_zero] at h
  have h0 := congrArg (fun v : Fin 2 → ℂ => v 0) h
  have h1 := congrArg (fun v : Fin 2 → ℂ => v 1) h
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hv0 := (mul_eq_zero.mp h0.symm).resolve_left hp
  have hv1 := neg_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left hp)
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hj := regularizedSlowSolution_jet_nonzero q (M + 1) (-s) hq
    (by simp [hsre]) hs0
  exact hj.elim (fun h => h hv0) (fun h => h hv1)

theorem slowLaguerre_tail_nontrivial (q : ℂ) (M K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hq0 : q ≠ 0) (hK : 0 < K)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    ∃ n, K ≤ n ∧ slowLaguerreCoefficient q (M + 1) s n ≠ 0 := by
  by_contra hn
  push Not at hn
  have hB (j : ℕ) : slowLaguerreB q (M + 1) s (j + K) = slowLaguerreB q (M + 1) s K := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show j + 1 + K = (j + K) + 1 by omega, slowLaguerreB_succ,
          hn (j + K) (by omega), sub_zero, ih]
  have hBK : slowLaguerreB q (M + 1) s K = 0 := by
    have hl := (slowLaguerreB_tendsto_zero q (M + 1) s hq hsre hsim).comp
      (tendsto_add_atTop_nat K)
    have hc : Tendsto (fun j => slowLaguerreB q (M + 1) s (j + K)) atTop
        (𝓝 (slowLaguerreB q (M + 1) s K)) := by simpa only [hB] using tendsto_const_nhds
    exact tendsto_nhds_unique hc hl
  have hC (j : ℕ) : slowLaguerreC q (M + 1) s (j + K) = slowLaguerreC q (M + 1) s K := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show j + 1 + K = (j + K) + 1 by omega, slowLaguerreC_succ]
        rw [show j + K + 1 = (j + 1) + K by omega, hB, hBK, sub_zero, ih]
  have hCK : slowLaguerreC q (M + 1) s K = 0 := by
    have hl := (slowLaguerreC_tendsto_zero q (M + 1) s hq hsre hsim).comp
      (tendsto_add_atTop_nat K)
    have hc : Tendsto (fun j => slowLaguerreC q (M + 1) s (j + K)) atTop
        (𝓝 (slowLaguerreC q (M + 1) s K)) := by simpa only [hC] using tendsto_const_nhds
    exact tendsto_nhds_unique hc hl
  exact (slowLaguerre_pair_nonzero q M K s hq hq0 hK hsre hsim).elim
    (fun h => h hBK) (fun h => h hCK)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A nonsingular normalization of the slow tail

The only vanishing Pochhammer factor in the relevant half-plane is `q`.
Coefficients of `H(q+1,m+1)` give the tail divided by this factor without
division. The resulting recurrence remains meaningful at `q = 0`.
-/

open Filter Topology

namespace DefocusingNLS

noncomputable def normalizedSlowB (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  slowLaguerreCoefficient (q + 1) (m + 1) s (n - 1)

noncomputable def normalizedSlowC (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  slowLaguerreB (q + 1) (m + 1) s n

noncomputable def normalizedSlowCoefficient (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  slowLaguerreCoefficient (q + 1) (m + 1) s (n - 1) -
    slowLaguerreCoefficient (q + 1) (m + 1) s n

theorem normalizedSlowB_succ (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) :
    normalizedSlowB q m s (n + 1) =
      normalizedSlowB q m s n - normalizedSlowCoefficient q m s n := by
  simp only [normalizedSlowB, normalizedSlowCoefficient, Nat.add_sub_cancel]
  ring

theorem normalizedSlowC_succ (q : ℂ) (m : ℕ) (s : ℂ) (n : ℕ) :
    normalizedSlowC q m s (n + 1) = normalizedSlowC q m s n - normalizedSlowB q m s (n + 1) := by
  simp only [normalizedSlowC, normalizedSlowB, Nat.add_sub_cancel, slowLaguerreB_succ]

/-- The normalized recurrence holds at the removable parameter `q = 0`. -/
theorem normalizedSlow_recurrence_succ (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    (q + (n + 1 : ℕ)) * normalizedSlowCoefficient q (M + 1) s (n + 1) =
      -(M : ℂ) * normalizedSlowB q (M + 1) s (n + 2) -
        s * normalizedSlowC q (M + 1) s (n + 1) := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have h0 := slowLaguerre_recurrence (q + 1) (M + 1) s n hq' hsre hsim
  have h1 := slowLaguerre_recurrence (q + 1) (M + 1) s (n + 1) hq' hsre hsim
  rw [slowLaguerreB_succ, slowLaguerreC_succ] at h1
  simp only [normalizedSlowCoefficient, normalizedSlowB, normalizedSlowC,
    Nat.add_sub_cancel, show n + 2 - 1 = n + 1 by omega]
  push_cast at h0 h1 ⊢
  linear_combination h0 - h1

theorem normalizedSlow_recurrence (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hn : 1 ≤ n) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    (q + n) * normalizedSlowCoefficient q (M + 1) s n =
      -(M : ℂ) * normalizedSlowB q (M + 1) s (n + 1) -
        s * normalizedSlowC q (M + 1) s n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [add_comm, add_left_comm, add_assoc] using
    normalizedSlow_recurrence_succ q M s j hq hsre hsim

theorem normalizedSlowB_tendsto_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    Tendsto (normalizedSlowB q m s) atTop (𝓝 0) := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  exact (shiftedSlowDerivative_laguerre_tendsto_zero 0 (q + 1) (m + 1) s hq' hsre hsim).comp
    (tendsto_sub_atTop_nat 1)

theorem normalizedSlowC_tendsto_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    Tendsto (normalizedSlowC q m s) atTop (𝓝 0) := by
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  exact slowLaguerreB_tendsto_zero (q + 1) (m + 1) s hq' hsre hsim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strict tail cone including the removable parameter -/

open Filter Topology

namespace DefocusingNLS

theorem normalizedSlow_tail_nontrivial (q : ℂ) (M K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hK : 0 < K) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    ∃ n, K ≤ n ∧ normalizedSlowCoefficient q (M + 1) s n ≠ 0 := by
  by_contra hn
  push Not at hn
  have hB (j : ℕ) : normalizedSlowB q (M + 1) s (j + K) = normalizedSlowB q (M + 1) s K := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [show j + 1 + K = (j + K) + 1 by omega, normalizedSlowB_succ,
          hn (j + K) (by omega), sub_zero, ih]
  have hBK : normalizedSlowB q (M + 1) s K = 0 := by
    have hl := (normalizedSlowB_tendsto_zero q (M + 1) s hq hsre hsim).comp
      (tendsto_add_atTop_nat K)
    have hc : Tendsto (fun j => normalizedSlowB q (M + 1) s (j + K)) atTop
        (𝓝 (normalizedSlowB q (M + 1) s K)) := by simpa only [hB] using tendsto_const_nhds
    exact tendsto_nhds_unique hc hl
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have hq0 : q + 1 ≠ 0 := by
    intro hz
    have he := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
    linarith
  obtain ⟨j, hj, hgj⟩ := slowLaguerre_tail_nontrivial (q + 1) (M + 1) K s hq' hq0 hK hsre hsim
  have hz := hB (j + 1 - K)
  rw [Nat.sub_add_cancel (by omega : K ≤ j + 1), hBK] at hz
  simp only [normalizedSlowB, Nat.add_sub_cancel] at hz
  exact hgj hz

theorem normalizedSlow_cone_increment (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hn : 1 ≤ n) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    coneForm M s (normalizedSlowB q (M + 1) s (n + 1))
        (normalizedSlowC q (M + 1) s (n + 1)) -
      coneForm M s (normalizedSlowB q (M + 1) s n) (normalizedSlowC q (M + 1) s n) =
        (q.re + n - M / 2) * Complex.normSq (normalizedSlowCoefficient q (M + 1) s n) := by
  have h := normalizedSlow_recurrence q M s n hn hq hsre hsim
  rw [normalizedSlowB_succ q _ s n] at h
  have h' := coneForm_increment (M : ℝ) s (q + n)
    (normalizedSlowB q (M + 1) s n) (normalizedSlowC q (M + 1) s n)
    (normalizedSlowCoefficient q (M + 1) s n) hsre (by simpa using h)
  rw [normalizedSlowC_succ, normalizedSlowB_succ q _ s n]
  simpa only [Complex.add_re, Complex.natCast_re] using h'

theorem normalizedSlow_strict_cone (σ : ℝ) (ℓ K : ℕ) (q s : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    coneForm ((ℓ : ℝ) + 5) s (normalizedSlowB q (ℓ + 6) s K)
      (normalizedSlowC q (ℓ + 6) s K) < 0 := by
  have hq' : -1 < q.re := by rw [hq]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  let P := fun n => coneForm ((ℓ : ℝ) + 5) s (normalizedSlowB q (ℓ + 6) s n)
    (normalizedSlowC q (ℓ + 6) s n)
  have hi (n : ℕ) (hn : 1 ≤ n) : P (n + 1) - P n =
      (σ + n - 5 / 2) * Complex.normSq (normalizedSlowCoefficient q (ℓ + 6) s n) := by
    have h := normalizedSlow_cone_increment q (ℓ + 5) s n hn hq' hsre hsim
    have he : ℓ + 5 + 1 = ℓ + 6 := by omega
    rw [he] at h
    push_cast at h
    rw [hq] at h
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    ring
  apply negative_of_increasing_tail K
    (coneForm_tendsto_zero _ _ _ _
      (normalizedSlowB_tendsto_zero q (ℓ + 6) s hq' hsre hsim)
      (normalizedSlowC_tendsto_zero q (ℓ + 6) s hq' hsre hsim))
  · intro n hn
    have h := mode_increment_nonneg σ n (normalizedSlowCoefficient q (ℓ + 6) s n)
      hσ (hK.trans hn)
    linarith [hi n (by omega)]
  · obtain ⟨n, hn, hg⟩ := normalizedSlow_tail_nontrivial q (ℓ + 5) K s hq' (by omega) hsre hsim
    have he : ℓ + 5 + 1 = ℓ + 6 := by omega
    rw [he] at hg
    refine ⟨n, hn, ?_⟩
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hK.trans hn
    have hpos : 0 < (σ + n - 5 / 2) * Complex.normSq (normalizedSlowCoefficient q (ℓ + 6) s n) :=
      mul_pos (by linarith) (Complex.normSq_pos.mpr hg)
    linarith [hi n (by omega)]

/-- The tail denominator is nonzero and its ratio lies in the strict disk,
including at `q = 0`. -/
theorem normalizedSlow_tail_disk (σ : ℝ) (ℓ K : ℕ) (q s : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    normalizedSlowC q (ℓ + 6) s K ≠ 0 ∧
      Complex.normSq (normalizedSlowB q (ℓ + 6) s K / normalizedSlowC q (ℓ + 6) s K +
        s / ((ℓ : ℝ) + 5 : ℂ)) < Complex.normSq (s / ((ℓ : ℝ) + 5 : ℂ)) := by
  have hM : 0 < (ℓ : ℝ) + 5 := by positivity
  have hc := normalizedSlow_strict_cone σ ℓ K q s hσ hK hq hsre hsim
  have hd := tail_disk_of_negative_cone ((ℓ : ℝ) + 5) s
    (normalizedSlowB q (ℓ + 6) s K) (normalizedSlowC q (ℓ + 6) s K) hM hc
  push_cast at hd
  exact hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowAdjacentParameter
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Adjacent spatial parameters and the first normalized tail value -/

open MeasureTheory Set

namespace DefocusingNLS

theorem regularizedSlowSolution_adjacent_interior (q : ℂ) (m : ℕ) (x : ℂ)
    (hq : 0 < q.re) (hx : 0 < x.re) :
    regularizedSlowSolution q (m + 1) x = regularizedSlowSolution q m x +
      q * regularizedSlowSolution (q + 1) (m + 1) x := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  rw [regularizedSlowSolution_eq_euler_complex q (m + 1) x hq hx,
    regularizedSlowSolution_eq_euler_complex q m x hq hx,
    regularizedSlowSolution_eq_euler_complex (q + 1) (m + 1) x hq' hx,
    slowEulerIntegral_adjacent q m x hq hx]
  have hg := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one q
  linear_combination slowEulerIntegral (q + 1) (m + 1) x * hg

theorem slowLaguerreCoefficient_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : 0 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowLaguerreCoefficient q (m + 1) s 0 = regularizedSlowSolution q m (-s) := by
  have hq' : -1 < q.re := by linarith
  have hdiff := shiftedSlowDerivative_coefficient_step 0 0 q m s hq' hsre hsim
  have hi₀ := integrableOn_laguerreIntegrand_shiftedSlowDerivative 0 0 q m s hq' hsre hsim
  have hi₁ := integrableOn_laguerreIntegrand_shiftedSlowDerivative 1 0 q m s hq' hsre hsim
  have he : slowLaguerreCoefficient q (m + 1) s 0 =
      laguerreCoefficientIntegral (shiftedSlowDerivative 0 q m s) 0 -
        laguerreCoefficientIntegral (shiftedSlowDerivative 1 q m s) 0 := by
    unfold slowLaguerreCoefficient laguerreCoefficientIntegral
    rw [← integral_sub hi₀ hi₁]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hx : 0 < ((t : ℂ) - s).re := by simpa [hsre] using ht
    have ha := regularizedSlowSolution_adjacent_interior q m ((t : ℂ) - s) hq hx
    have hd := (hasDerivAt_regularizedSlowSolution_shift q m ((t : ℂ) - s) hq' hx).deriv
    simp only [laguerreIntegrand, shiftedSlowDerivative, iteratedDeriv_zero,
      iteratedDeriv_succ]
    rw [ha, hd]
    ring
  rw [he, hdiff]
  simp [shiftedSlowDerivative]

/-- The first normalized B entry is a boundary value, including when q=0. -/
theorem normalizedSlowB_one (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    normalizedSlowB q m s 1 = regularizedSlowSolution (q + 1) m (-s) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  simpa only [normalizedSlowB, Nat.sub_self] using
    slowLaguerreCoefficient_zero (q + 1) m s hq' hsre hsim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedMatchingColumns
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The normalized backward column, including the removable parameter -/

open Matrix Polynomial

namespace DefocusingNLS

theorem normalizedSlowC_one (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    normalizedSlowC q m s 1 = regularizedSlowSolution (q + 1) (m + 1) (-s) -
      regularizedSlowSolution (q + 1) m (-s) := by
  have hq' : 0 < (q + 1).re := by change 0 < q.re + 1; linarith
  change slowLaguerreB (q + 1) (m + 1) s (0 + 1) = _
  rw [slowLaguerreB_succ, slowLaguerreB_zero,
    slowLaguerreCoefficient_zero (q + 1) m s hq' hsre hsim]

theorem normalizedSlow_initial_column (q : ℂ) (M : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    backwardMatrix M s q *ᵥ ![normalizedSlowB q (M + 1) s 1,
      normalizedSlowC q (M + 1) s 1] =
        ![regularizedSlowSolution q (M + 1) (-s),
          -deriv (regularizedSlowSolution q (M + 1)) (-s)] := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hx : 0 ≤ (-s).re := by simp [hsre]
  have hc := regularizedSlowSolution_contiguous q (M + 1) (-s) hq hx hs0
  have hd := (hasDerivAt_regularizedSlowSolution_shift_closed q (M + 1) (-s) hq hx hs0).deriv
  rw [normalizedSlowB_one q (M + 1) s hq hsre hsim,
    normalizedSlowC_one q (M + 1) s hq hsre hsim]
  ext i
  fin_cases i
  · simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hc ⊢
    linear_combination -hc
  · simp [backwardMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd]
    ring

theorem normalizedSlow_backward_relation (q : ℂ) (M : ℕ) (s : ℂ) (n : ℕ)
    (hn : 1 ≤ n) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    (q + n - M) * normalizedSlowB q (M + 1) s (n + 1) =
      (q + n) * normalizedSlowB q (M + 1) s n +
        s * normalizedSlowC q (M + 1) s n := by
  have h := normalizedSlow_recurrence q M s n hn hq hsre hsim
  have hg : normalizedSlowCoefficient q (M + 1) s n =
      normalizedSlowB q (M + 1) s n - normalizedSlowB q (M + 1) s (n + 1) := by
    rw [normalizedSlowB_succ]
    ring
  rw [hg] at h
  linear_combination -h

/-- The factor q has disappeared from the backward product, with no division
in the argument. In particular this formula is valid at q=0. -/
theorem normalizedSlow_backwardProduct (q : ℂ) (M K : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    backwardProduct M s q (K + 1) *ᵥ
      ![normalizedSlowB q (M + 1) s (K + 1), normalizedSlowC q (M + 1) s (K + 1)] =
      (ascPochhammer ℂ K).eval (q + 1) •
        ![regularizedSlowSolution q (M + 1) (-s),
          -deriv (regularizedSlowSolution q (M + 1)) (-s)] := by
  induction K with
  | zero =>
      simpa only [backwardProduct, Matrix.one_mul, Nat.cast_zero, add_zero,
        ascPochhammer_zero, Polynomial.eval_one, one_smul] using
        normalizedSlow_initial_column q M s hq hsre hsim
  | succ K ih =>
      rw [backwardProduct, ← Matrix.mulVec_mulVec,
        backwardMatrix_step M s (q + (K + 1 : ℕ)) _ _ _ _
          (normalizedSlow_backward_relation q M s (K + 1) (by omega) hq hsre hsim)
          (normalizedSlowC_succ q (M + 1) s (K + 1)),
        Matrix.mulVec_smul, ih, smul_smul, ascPochhammer_succ_eval]
      congr 1
      push_cast
      ring

theorem shiftedPochhammer_ne_zero (q : ℂ) (K : ℕ) (hq : -1 < q.re) :
    (ascPochhammer ℂ K).eval (q + 1) ≠ 0 := by
  intro hz
  obtain ⟨n, _, hn⟩ := (ascPochhammer_eval_eq_zero_iff K (q + 1)).mp hz
  have hre := congrArg Complex.re hn
  simp only [Complex.natCast_re, Complex.neg_re, Complex.add_re, Complex.one_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

noncomputable def normalizedMatchingB (q : ℂ) (m : ℕ) (s : ℂ) (K : ℕ) : ℂ :=
  normalizedSlowB q m s K / (ascPochhammer ℂ (K - 1)).eval (q + 1)

noncomputable def normalizedMatchingC (q : ℂ) (m : ℕ) (s : ℂ) (K : ℕ) : ℂ :=
  normalizedSlowC q m s K / (ascPochhammer ℂ (K - 1)).eval (q + 1)

/-- The fully normalized tail produces precisely the actual boundary jet. -/
theorem normalizedMatching_backwardProduct (q : ℂ) (M K : ℕ) (s : ℂ)
    (hK : 0 < K) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    backwardProduct M s q K *ᵥ
      ![normalizedMatchingB q (M + 1) s K, normalizedMatchingC q (M + 1) s K] =
        ![regularizedSlowSolution q (M + 1) (-s),
          -deriv (regularizedSlowSolution q (M + 1)) (-s)] := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hp := shiftedPochhammer_ne_zero q j hq
  have hv : ![normalizedMatchingB q (M + 1) s (j + 1),
      normalizedMatchingC q (M + 1) s (j + 1)] =
      ((ascPochhammer ℂ j).eval (q + 1))⁻¹ •
        ![normalizedSlowB q (M + 1) s (j + 1), normalizedSlowC q (M + 1) s (j + 1)] := by
    ext i
    fin_cases i <;> simp [normalizedMatchingB, normalizedMatchingC, div_eq_mul_inv, mul_comm]
  rw [hv, Matrix.mulVec_smul, normalizedSlow_backwardProduct q M j s hq hsre hsim,
    smul_smul, inv_mul_cancel₀ hp, one_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_AnalyticMatchingColumn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic boundary column and its normalized tail representation -/

open Matrix

namespace DefocusingNLS

/-- The derivative-shift formula gives an explicitly analytic boundary column. -/
noncomputable def slowBoundaryColumn (q : ℂ) (m : ℕ) (s : ℂ) : Fin 2 → ℂ :=
  ![regularizedSlowSolution q m (-s), q * regularizedSlowSolution (q + 1) (m + 1) (-s)]

theorem slowBoundaryColumn_eq_jet (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowBoundaryColumn q m s =
      ![regularizedSlowSolution q m (-s), -deriv (regularizedSlowSolution q m) (-s)] := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hd := (hasDerivAt_regularizedSlowSolution_shift_closed q m (-s) hq
    (by simp [hsre]) hs0).deriv
  simp [slowBoundaryColumn, hd]

theorem normalizedMatching_tail_disk (σ : ℝ) (ℓ K : ℕ) (q s : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    normalizedMatchingC q (ℓ + 6) s K ≠ 0 ∧
      Complex.normSq (normalizedMatchingB q (ℓ + 6) s K /
        normalizedMatchingC q (ℓ + 6) s K + s / ((ℓ : ℝ) + 5 : ℂ)) <
          Complex.normSq (s / ((ℓ : ℝ) + 5 : ℂ)) := by
  have hq' : -1 < q.re := by rw [hq]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hp := shiftedPochhammer_ne_zero q (K - 1) hq'
  obtain ⟨hC, hd⟩ := normalizedSlow_tail_disk σ ℓ K q s hσ hK hq hsre hsim
  refine ⟨div_ne_zero hC hp, ?_⟩
  have he : normalizedMatchingB q (ℓ + 6) s K / normalizedMatchingC q (ℓ + 6) s K =
      normalizedSlowB q (ℓ + 6) s K / normalizedSlowC q (ℓ + 6) s K := by
    unfold normalizedMatchingB normalizedMatchingC
    field_simp
  rwa [he]

/-- The backward image of the ratio column differs from the true analytic
boundary column by the explicit nonzero tail scalar. -/
theorem normalizedMatching_ratio_column (q : ℂ) (M K : ℕ) (s : ℂ)
    (hK : 0 < K) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0)
    (hC : normalizedMatchingC q (M + 1) s K ≠ 0) :
    backwardProduct M s q K *ᵥ
      ![normalizedMatchingB q (M + 1) s K / normalizedMatchingC q (M + 1) s K, 1] =
        (normalizedMatchingC q (M + 1) s K)⁻¹ • slowBoundaryColumn q (M + 1) s := by
  have hv : ![normalizedMatchingB q (M + 1) s K / normalizedMatchingC q (M + 1) s K, 1] =
      (normalizedMatchingC q (M + 1) s K)⁻¹ •
        ![normalizedMatchingB q (M + 1) s K, normalizedMatchingC q (M + 1) s K] := by
    ext i
    fin_cases i <;> simp [div_eq_mul_inv, mul_comm, hC]
  rw [hv, Matrix.mulVec_smul, normalizedMatching_backwardProduct q M K s hK hq hsre hsim,
    slowBoundaryColumn_eq_jet q (M + 1) s hq hsre hsim]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward matching with its exact scalar factors -/

open Matrix Polynomial

namespace DefocusingNLS

/-- The forward matrix before division by `t-M`. -/
noncomputable def forwardMatrix (M s t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![t, s; -t, t - M - s]

noncomputable def forwardProduct (M s q : ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | K + 1 => forwardMatrix M s (q + K) * forwardProduct M s q K

/-- Forward and backward matrices compose to precisely `t(t-M) I`. -/
theorem forwardMatrix_mul_backwardMatrix (M s t : ℂ) :
    forwardMatrix M s t * backwardMatrix M s t = (t * (t - M)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [forwardMatrix, backwardMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem det_forwardMatrix (M s t : ℂ) : (forwardMatrix M s t).det = t * (t - M) := by
  simp [forwardMatrix, Matrix.det_fin_two]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NormalizedTailHolomorphy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy of the normalized tail and its disk-valued ratio -/

open Set Polynomial

namespace DefocusingNLS

noncomputable def slowTailRatio (q : ℂ) (m K : ℕ) (s : ℂ) : ℂ :=
  normalizedMatchingB q m s K / normalizedMatchingC q m s K

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HomotopyCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The terminal cone along the tail homotopy -/

namespace DefocusingNLS

theorem coneForm_scale (M : ℝ) (s a B C : ℂ) :
    coneForm M s (a * B) (a * C) = Complex.normSq a * coneForm M s B C := by
  have he : s * star (a * B) * (a * C) =
      (Complex.normSq a : ℂ) * (s * star B * C) := by
    calc
      _ = (a * star a) * (s * star B * C) := by rw [star_mul]; ring
      _ = _ := by
        have ha : a * star a = (Complex.normSq a : ℂ) := by
          simpa only [starRingEnd_apply] using Complex.mul_conj a
        rw [ha]
  simp only [coneForm, Complex.normSq_mul, he, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem coneForm_ratio (M : ℝ) (s B C : ℂ) (hC : C ≠ 0) :
    coneForm M s (B / C) 1 = Complex.normSq C⁻¹ * coneForm M s B C := by
  have h := coneForm_scale M s C⁻¹ B C
  simpa only [inv_mul_cancel₀ hC, div_eq_mul_inv, mul_comm C⁻¹ B] using h

theorem coneForm_real_contraction (M : ℝ) (s R : ℂ) (ρ : ℝ) :
    coneForm M s ((ρ : ℂ) * R) 1 =
      ρ * coneForm M s R 1 - M / 2 * ρ * (1 - ρ) * Complex.normSq R := by
  simp only [coneForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem coneForm_nonpos_of_contraction (M : ℝ) (s R : ℂ) (ρ : ℝ)
    (hM : 0 ≤ M) (hR : coneForm M s R 1 < 0) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    coneForm M s ((ρ : ℂ) * R) 1 ≤ 0 := by
  rw [coneForm_real_contraction]
  have h₁ : ρ * coneForm M s R 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ hR.le
  have h₂ : 0 ≤ M / 2 * ρ * (1 - ρ) * Complex.normSq R :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hM (by norm_num)) hρ)
      (by linarith)) (Complex.normSq_nonneg R)
  linarith

theorem slowTailRatio_strict_cone (σ : ℝ) (ℓ K : ℕ) (q s : ℂ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    coneForm ((ℓ : ℝ) + 5) s (slowTailRatio q (ℓ + 6) K s) 1 < 0 := by
  have h := normalizedSlow_strict_cone σ ℓ K q s hσ hK hq hsre hsim
  have hC := (normalizedSlow_tail_disk σ ℓ K q s hσ hK hq hsre hsim).1
  have hq' : -1 < q.re := by rw [hq]; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
  have hp := shiftedPochhammer_ne_zero q (K - 1) hq'
  have hquot : slowTailRatio q (ℓ + 6) K s =
      normalizedSlowB q (ℓ + 6) s K / normalizedSlowC q (ℓ + 6) s K := by
    unfold slowTailRatio normalizedMatchingB normalizedMatchingC
    field_simp [hp]
  rw [hquot, coneForm_ratio _ _ _ _ hC]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr (inv_ne_zero hC)) h

/-- Every terminal pair in the straight tail homotopy has nonpositive cone. -/
theorem slowTailRatio_homotopy_cone (σ : ℝ) (ℓ K : ℕ) (q s : ℂ) (ρ : ℝ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    coneForm ((ℓ : ℝ) + 5) s ((ρ : ℂ) * slowTailRatio q (ℓ + 6) K s) 1 ≤ 0 :=
  coneForm_nonpos_of_contraction _ _ _ _ (by positivity)
    (slowTailRatio_strict_cone σ ℓ K q s hσ hK hq hsre hsim) hρ hρ1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingHomotopy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphic matching columns along the straight tail homotopy -/

open Matrix

namespace DefocusingNLS

noncomputable def matchingHomotopyColumn (M K : ℕ) (s : ℂ) (ρ : ℝ) (q : ℂ) : Fin 2 → ℂ :=
  backwardProduct M s q K *ᵥ ![(ρ : ℂ) * slowTailRatio q (M + 1) K s, 1]

theorem matchingHomotopyColumn_one (M K : ℕ) (s q : ℂ)
    (hK : 0 < K) (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0)
    (hC : normalizedMatchingC q (M + 1) s K ≠ 0) :
    matchingHomotopyColumn M K s 1 q =
      (normalizedMatchingC q (M + 1) s K)⁻¹ • slowBoundaryColumn q (M + 1) s := by
  simpa only [matchingHomotopyColumn, Complex.ofReal_one, one_mul, slowTailRatio] using
    normalizedMatching_ratio_column q M K s hK hq hsre hsim hC

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardConeTransport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Forward transport of the homotopy cone -/

open Matrix Polynomial

namespace DefocusingNLS

theorem forwardProduct_mul_backwardProduct (M s q : ℂ) (K : ℕ) :
    forwardProduct M s q K * backwardProduct M s q K =
      ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction K with
  | zero => simp [forwardProduct, backwardProduct]
  | succ K ih =>
      calc
        _ = forwardMatrix M s (q + K) *
            (forwardProduct M s q K * backwardProduct M s q K) *
              backwardMatrix M s (q + K) := by
                simp only [forwardProduct, backwardProduct, Matrix.mul_assoc]
        _ = ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) •
            (forwardMatrix M s (q + K) * backwardMatrix M s (q + K)) := by
              rw [ih, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        _ = _ := by
          rw [forwardMatrix_mul_backwardMatrix, smul_smul,
            ascPochhammer_succ_eval, ascPochhammer_succ_eval]
          congr 1
          ring

theorem forward_backward_apply (M s q : ℂ) (K : ℕ) (v : Fin 2 → ℂ) :
    forwardProduct M s q K *ᵥ (backwardProduct M s q K *ᵥ v) =
      ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) • v := by
  rw [Matrix.mulVec_mulVec, forwardProduct_mul_backwardProduct, Matrix.smul_mulVec,
    Matrix.one_mulVec]

theorem forward_matchingHomotopyColumn (M K : ℕ) (s q : ℂ) (ρ : ℝ) :
    forwardProduct M s q K *ᵥ matchingHomotopyColumn M K s ρ q =
      ((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - M)) •
        ![(ρ : ℂ) * slowTailRatio q (M + 1) K s, 1] :=
  forward_backward_apply M s q K _

/-- The finite forward image of every homotopy column has nonpositive cone.
This is the input used by the counting-boundary Hermitian form. -/
theorem forward_matchingHomotopyColumn_cone (σ : ℝ) (ℓ K : ℕ) (q s : ℂ) (ρ : ℝ)
    (hσ : -(1 / 32 : ℝ) ≤ σ) (hK : 3 ≤ K)
    (hq : q.re = σ + (ℓ : ℝ) / 2) (hsre : s.re = 0) (hsim : s.im ≠ 0)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    coneForm ((ℓ : ℝ) + 5) s
      ((forwardProduct (ℓ + 5) s q K *ᵥ matchingHomotopyColumn (ℓ + 5) K s ρ q) 0)
      ((forwardProduct (ℓ + 5) s q K *ᵥ matchingHomotopyColumn (ℓ + 5) K s ρ q) 1) ≤ 0 := by
  have h := forward_matchingHomotopyColumn (ℓ + 5) K s q ρ
  push_cast at h
  rw [h]
  change coneForm ((ℓ : ℝ) + 5) s
    (((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - ((ℓ : ℂ) + 5))) *
      ((ρ : ℂ) * slowTailRatio q (ℓ + 5 + 1) K s))
    (((ascPochhammer ℂ K).eval q * (ascPochhammer ℂ K).eval (q - ((ℓ : ℂ) + 5))) * 1) ≤ 0
  rw [coneForm_scale, show ℓ + 5 + 1 = ℓ + 6 by omega]
  exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _)
    (slowTailRatio_homotopy_cone σ ℓ K q s ρ hσ hK hq hsre hsim hρ hρ1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

noncomputable def matrixCone (M : ℝ) (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℂ) : ℝ := coneForm M s ((T *ᵥ v) 0) ((T *ᵥ v) 1)

theorem matrixCone_smul (M : ℝ) (s a : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin 2 → ℂ) : matrixCone M s T (a • v) = Complex.normSq a * matrixCone M s T v := by
  simp only [matrixCone, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact coneForm_scale M s a _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HermitianBoundaryForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positivity of the two-dimensional Hermitian boundary form -/

namespace DefocusingNLS

noncomputable def hermitianPairForm (a d : ℝ) (c u v : ℂ) : ℝ :=
  a * Complex.normSq u + 2 * (c * star u * v).re + d * Complex.normSq v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ForwardHermitianForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Hermitian matrix represented by a finite forward cone -/

open Matrix

namespace DefocusingNLS

noncomputable def forwardFormEntry (M : ℝ) (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) : ℂ :=
  (M : ℂ) * star (T 0 i) * T 0 j +
    s * (star (T 0 i) * T 1 j - star (T 1 i) * T 0 j)

theorem star_eq_neg_of_re_zero (s : ℂ) (hs : s.re = 0) : star s = -s := by
  apply Complex.ext <;> simp [hs]

theorem forwardFormEntry_hermitian (M : ℝ) (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s.re = 0) (i j : Fin 2) : star (forwardFormEntry M s T j i) = forwardFormEntry M s T i j := by
  have hM : star (M : ℂ) = (M : ℂ) := Complex.conj_ofReal M
  simp only [forwardFormEntry, star_add, star_mul, star_sub, star_star,
    star_eq_neg_of_re_zero s hs, hM]
  ring

theorem forwardFormEntry_diagonal (M : ℝ) (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s.re = 0) (i : Fin 2) : forwardFormEntry M s T i i =
      ((forwardFormEntry M s T i i).re : ℂ) := by
  have h := congrArg Complex.im (forwardFormEntry_hermitian M s T hs i i)
  simp only [Complex.star_def, Complex.conj_im] at h
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

theorem coneForm_as_hermitian (M : ℝ) (s u v : ℂ) (hs : s.re = 0) :
    ((M : ℂ) * star u * u + s * (star u * v - star v * u)).re = 2 * coneForm M s u v := by
  simp only [coneForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hs]
  ring

theorem hermitianPairForm_eq_quadratic (a d : ℝ) (c u v : ℂ) :
    hermitianPairForm a d c u v =
      ((a : ℂ) * star u * u + c * star u * v + star c * star v * u +
        (d : ℂ) * star v * v).re := by
  simp only [hermitianPairForm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem forwardFormEntry_expansion (M : ℝ) (s u v : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    forwardFormEntry M s T 0 0 * star u * u +
      forwardFormEntry M s T 0 1 * star u * v +
      forwardFormEntry M s T 1 0 * star v * u +
      forwardFormEntry M s T 1 1 * star v * v =
    (M : ℂ) * star ((T *ᵥ ![u, v]) 0) * ((T *ᵥ ![u, v]) 0) +
      s * (star ((T *ᵥ ![u, v]) 0) * ((T *ᵥ ![u, v]) 1) -
        star ((T *ᵥ ![u, v]) 1) * ((T *ᵥ ![u, v]) 0)) := by
  simp [forwardFormEntry, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_add, star_mul]
  ring

/-- The Hermitian quadratic form is twice the forward cone form. -/
theorem forwardFormEntry_pairForm (M : ℝ) (s : ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : s.re = 0) (u v : ℂ) :
    hermitianPairForm (forwardFormEntry M s T 0 0).re (forwardFormEntry M s T 1 1).re
      (forwardFormEntry M s T 0 1) u v = 2 * matrixCone M s T ![u, v] := by
  rw [hermitianPairForm_eq_quadratic,
    ← forwardFormEntry_diagonal M s T hs 0, ← forwardFormEntry_diagonal M s T hs 1,
    forwardFormEntry_hermitian M s T hs 1 0, forwardFormEntry_expansion,
    coneForm_as_hermitian M s _ _ hs]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coherent spatial polynomial enclosed by the K=5 exterior computation. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate

noncomputable def inputS (z₀ : ℤ) : Polynomial ℂ :=
  C (Complex.I*(z₀ : ℂ))+X*C (Complex.I*(100000000 : ℂ))

noncomputable def inputT (n : ℕ) (b : ℝ) : Polynomial ℂ :=
  C (((100000000*(n : ℤ) : ℤ) : ℂ)-Complex.I*((100000000 : ℝ)*b : ℝ))

theorem inputT_eval_scaled (n : ℕ) (b v : ℝ) :
    (inputT n b).eval (v : ℂ) =
      (100000000 : ℂ)*(-Complex.I*(b : ℂ)+(n : ℂ)) := by
  simp only [inputT, eval_C]
  push_cast
  ring

theorem inputS_eval_scaled (z₀ : ℤ) (v : ℝ) :
    (inputS z₀).eval (v : ℂ) =
      (100000000 : ℂ)*(Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ)) := by
  simp only [inputS, eval_add, eval_mul, eval_C, eval_X]
  push_cast
  ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorFormPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified K=5 polynomials are the actual transported exterior form. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate

theorem forwardFormEntry_real_scaling (h a M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    forwardFormEntry (h*M) ((h : ℂ)*s) ((a : ℂ) • T) i j =
      ((h*a^2 : ℝ) : ℂ)*forwardFormEntry M s T i j := by
  simp only [forwardFormEntry, Matrix.smul_apply, smul_eq_mul, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomialDegree
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The K=5 spatial form has the coherent degrees used by its certificate. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate

theorem inputT_degree (n : ℕ) (b : ℝ) : (inputT n b).natDegree ≤ 0 := by
  change (C _).natDegree ≤ 0
  rw [natDegree_C]

theorem inputS_degree (z₀ : ℤ) : (inputS z₀).natDegree ≤ 1 := by
  change (C _+X*C _).natDegree ≤ 1
  apply natDegree_add_le_of_degree_le (by rw [natDegree_C]; omega)
  exact natDegree_mul_le.trans (by simp only [natDegree_X,natDegree_C,Nat.add_zero,le_refl])

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorLeadingCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two leading column coefficients needed for the imaginary-part cancellation. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate

theorem coeff_inputS_mul (z₀ : ℤ) (p : Polynomial ℂ) (n : ℕ) :
    (inputS z₀*p).coeff (n+1) = Complex.I*(z₀ : ℂ)*p.coeff (n+1)+
      (Complex.I*(100000000 : ℂ))*p.coeff n := by
  simp only [inputS,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul]

noncomputable def firstLeading (b : ℝ) : Fin 2 → ℂ :=
  ![-Complex.I*(100000000 : ℂ)*(b : ℂ),Complex.I*(100000000 : ℂ)]

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPositiveEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive coefficient enclosures imply the actual exterior inequalities. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate

theorem eval_re_eq_sum (p : Polynomial ℂ) (N : ℕ)
    (hdeg : p.natDegree < N) (v : ℝ) :
    (p.eval (v : ℂ)).re = ∑ n ∈ Finset.range N, (p.coeff n).re*v^n := by
  conv_lhs => rw [p.as_sum_range' N hdeg]
  simp only [eval_finsetSum,eval_monomial,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomialInequalities
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first two exterior certificate inequalities for the coherent polynomial family. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate

noncomputable def marginPolynomial (z₀ : ℤ) : Polynomial ℂ :=
  C ((1130*100000000^10*z₀ : ℤ) : ℂ)+X*C ((1130*100000000^11 : ℤ) : ℂ)

theorem margin_degree (z₀ : ℤ) : (marginPolynomial z₀).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C _).le.trans (by omega)
  · exact natDegree_mul_le.trans (by simp)

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorFormBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Three inequalities for the forward matrix on whole rays. -/

namespace DefocusingNLS.ExteriorCertificate
open Polynomial

noncomputable def exteriorForm (b Z : ℝ) (i j : Fin 2) : ℂ :=
  forwardFormEntry 5 (Complex.I*(Z : ℂ))
    (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5) i j

theorem margin_eval_re (z₀ : ℤ) (Z : ℝ) :
    ((marginPolynomial z₀).eval ((Z-(z₀ : ℝ)/100000000 : ℝ) : ℂ)).re =
      (100000000 : ℝ)^11*(1130*Z) := by
  norm_num [marginPolynomial,Complex.mul_re,Complex.mul_im]
  ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorHermitianDisk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completing the exterior Hermitian form gives its exact quotient disk. -/

namespace DefocusingNLS

theorem hermitianPairForm_last_square (a d : ℝ) (c u v : ℂ) :
    d*hermitianPairForm a d c u v =
      Complex.normSq ((d : ℂ)*v+star c*u)+
        (a*d-Complex.normSq c)*Complex.normSq u := by
  simp only [hermitianPairForm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem hermitianPairForm_first_ne_zero (a d : ℝ) (c u v : ℂ)
    (hd : 0 < d) (hform : hermitianPairForm a d c u v ≤ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) : u ≠ 0 := by
  intro hu
  have hv := huv.resolve_left (not_not.mpr hu)
  rw [hu] at hform
  simp only [hermitianPairForm,Complex.normSq_zero,mul_zero,star_zero,zero_mul,
    Complex.zero_re,add_zero,zero_add] at hform
  exact (mul_pos hd (Complex.normSq_pos.mpr hv)).not_ge hform

theorem hermitianPairForm_quotient_disk (a d R : ℝ) (c u v : ℂ)
    (hd : 0 < d) (hR : 0 ≤ R) (hu : u ≠ 0)
    (hform : hermitianPairForm a d c u v ≤ 0)
    (hdet : a*d-Complex.normSq c = -R^2) :
    ‖v/u+star c/(d : ℂ)‖ ≤ R/d := by
  let r := v/u+star c/(d : ℂ)
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he : (d : ℂ)*u*r = (d : ℂ)*v+star c*u := by
    dsimp only [r]
    field_simp [hu,hd0]
  have hsq : Complex.normSq ((d : ℂ)*v+star c*u) ≤ R^2*Complex.normSq u := by
    have h := hermitianPairForm_last_square a d c u v
    rw [hdet] at h
    have hs := mul_nonpos_of_nonneg_of_nonpos hd.le hform
    nlinarith
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hsq
  have hnorm : ‖(d : ℂ)*v+star c*u‖ ≤ R*‖u‖ := by
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp (by nlinarith)
  rw [← he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd] at hnorm
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hm : d*‖r‖ ≤ R := by
    apply (mul_le_mul_iff_left₀ hu0).mp
    nlinarith
  exact (le_div_iff₀ hd).mpr (by nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorFormDeterminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Determinant of the transported two-dimensional Hermitian form. -/

namespace DefocusingNLS

theorem forwardFormEntry_determinant_complex (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) :
    forwardFormEntry M s T 0 0*forwardFormEntry M s T 1 1-
      forwardFormEntry M s T 0 1*forwardFormEntry M s T 1 0 =
      s^2*T.det*star T.det := by
  simp only [forwardFormEntry,Matrix.det_fin_two,star_sub,star_mul]
  ring

theorem forwardFormEntry_determinant (M Z : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (forwardFormEntry M (Complex.I*(Z : ℂ)) T 0 0).re*
      (forwardFormEntry M (Complex.I*(Z : ℂ)) T 1 1).re-
      Complex.normSq (forwardFormEntry M (Complex.I*(Z : ℂ)) T 0 1) =
      -Z^2*Complex.normSq T.det := by
  have hs : (Complex.I*(Z : ℂ)).re = 0 := by simp
  have h := forwardFormEntry_determinant_complex M (Complex.I*(Z : ℂ)) T
  rw [forwardFormEntry_diagonal M _ T hs 0,
    forwardFormEntry_diagonal M _ T hs 1,
    ← forwardFormEntry_hermitian M _ T hs 1 0] at h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,pow_two,Complex.normSq_apply] at hr ⊢
  nlinarith [hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorForwardDeterminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The uniform determinant margin used by the exterior quotient disk. -/

open Matrix
namespace DefocusingNLS.ExteriorCertificate

theorem step_normSq (b : ℝ) (n : ℕ) :
    Complex.normSq ((-Complex.I*(b : ℂ)+(n : ℂ)) *
      (-Complex.I*(b : ℂ)+(n : ℂ)-5)) =
      ((n : ℝ)^2+b^2)*(((n : ℝ)-5)^2+b^2) := by
  rw [Complex.normSq_mul]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im,zero_mul,neg_zero,zero_add,
    add_zero]
  norm_num
  ring

theorem forward_det_normSq (b Z : ℝ) (K : ℕ) :
    Complex.normSq (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) K).det =
      ∏ n ∈ Finset.range K, ((n : ℝ)^2+b^2)*(((n : ℝ)-5)^2+b^2) := by
  induction K with
  | zero => simp [forwardProduct]
  | succ K ih =>
    rw [forwardProduct,Matrix.det_mul,Complex.normSq_mul,det_forwardMatrix,ih,
      Finset.prod_range_succ,step_normSq]
    ring

theorem exterior_forward_det_bound (b Z : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    ‖(forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det‖ < 1130 := by
  have hb' := abs_le.mp hb
  have hb2 : b^2 ≤ (335/1000 : ℝ)^2 := by nlinarith
  have hp : (∏ n ∈ Finset.range 5, ((n : ℝ)^2+b^2)*(((n : ℝ)-5)^2+b^2)) ≤
      ∏ n ∈ Finset.range 5,
        ((n : ℝ)^2+(335/1000 : ℝ)^2)*(((n : ℝ)-5)^2+(335/1000 : ℝ)^2) := by
    apply Finset.prod_le_prod
    · intro n _
      positivity
    · intro n _
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hconst : (∏ n ∈ Finset.range 5,
      ((n : ℝ)^2+(335/1000 : ℝ)^2)*(((n : ℝ)-5)^2+(335/1000 : ℝ)^2)) < 1130^2 := by
    norm_num [Finset.prod_range_succ]
  rw [← forward_det_normSq b Z 5,Complex.normSq_eq_norm_sq] at hp
  nlinarith [norm_nonneg (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det]

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorSlowCone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact outgoing jet lies in the certified exterior forward cone. -/

namespace DefocusingNLS.ExteriorCertificate

theorem slow_exterior_cone (b Z : ℝ) (hZ : Z ≠ 0) :
    matrixCone 5 (Complex.I*(Z : ℂ))
      (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5)
      (slowBoundaryColumn (-Complex.I*(b : ℂ)) 6 (Complex.I*(Z : ℂ))) ≤ 0 := by
  have hs : (Complex.I*(Z : ℂ)).re = 0 := by simp
  have hi : (Complex.I*(Z : ℂ)).im ≠ 0 := by simpa using hZ
  have hC := (normalizedMatching_tail_disk 0 0 5 (-Complex.I*(b : ℂ))
    (Complex.I*(Z : ℂ)) (by norm_num) (by decide) (by simp) hs hi).1
  have h := forward_matchingHomotopyColumn_cone 0 0 5 (-Complex.I*(b : ℂ))
    (Complex.I*(Z : ℂ)) 1 (by norm_num) (by decide) (by simp) hs hi
    (by norm_num) le_rfl
  norm_num only [Nat.cast_zero,zero_add] at h
  change matrixCone 5 (Complex.I*(Z : ℂ))
    (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5)
    (matchingHomotopyColumn 5 5 (Complex.I*(Z : ℂ)) 1 (-Complex.I*(b : ℂ))) ≤ 0 at h
  rw [matchingHomotopyColumn_one 5 5 _ _ (by decide) (by simp) hs hi hC,
    matrixCone_smul] at h
  by_contra hn
  have hp := mul_pos (Complex.normSq_pos.mpr (inv_ne_zero hC)) (lt_of_not_ge hn)
  linarith

theorem slow_exterior_pairForm (b Z : ℝ) (hZ : Z ≠ 0) :
    hermitianPairForm (exteriorForm b Z 0 0).re (exteriorForm b Z 1 1).re
      (exteriorForm b Z 0 1)
      (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ)))
      (-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ))) ≤ 0 := by
  have h := slow_exterior_cone b Z hZ
  have he := forwardFormEntry_pairForm 5 (Complex.I*(Z : ℂ))
    (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5)
    (by simp)
    (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ)))
    (-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))
  rw [slowBoundaryColumn_eq_jet _ _ _ (by simp) (by simp) (by simpa using hZ)] at h
  unfold exteriorForm
  simp only [neg_mul] at h he ⊢
  rw [he]
  linarith

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorQuotientBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified real and imaginary bounds for the outgoing quotient. -/

namespace DefocusingNLS.ExteriorCertificate

theorem quotient_component_re (c : ℂ) (d : ℝ) :
    (c/(d : ℂ)).re = c.re/d := by
  simp [div_eq_mul_inv, ← Complex.ofReal_inv,Complex.mul_re]

theorem quotient_component_im (c : ℂ) (d : ℝ) :
    (c/(d : ℂ)).im = c.im/d := by
  simp [div_eq_mul_inv, ← Complex.ofReal_inv,Complex.mul_im]

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform periodization bounds for the localization kernel

Fourteen powers of decay suffice in twelve dimensions. Lattice translation
reduces each continuous frequency to a bounded fundamental cell, and the
already proved lattice p-series controls the remaining sum.
-/

open scoped SchwartzMap

namespace DefocusingNLS

theorem schwartz_decay_fourteen
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M := by
  let M : ℝ := 2 ^ (14 : ℕ) *
    (Finset.Iic (14, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (14, 0)) (k := 14) (n := 0) (by decide) (by decide) K x
  have h' : (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using h
  exact h'.trans (le_max_left M 1)

theorem bounded_shift_decay
    (K : EuclideanSpace ℝ (Fin 12) → ℂ) (M : ℝ)
    (hdecay : ∀ x, (1 + ‖x‖) ^ 14 * ‖K x‖ ≤ M)
    (z : EuclideanSpace ℝ (Fin 12)) (hz : ‖z‖ ≤ 12)
    (n : EuclideanSpace ℝ (Fin 12)) :
    ‖K (z - n)‖ ≤ (13 ^ (14 : ℕ) * M) * ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹ := by
  have hn : ‖n‖ ≤ ‖z‖ + ‖z - n‖ := by
    calc
      ‖n‖ = ‖z - (z - n)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖z‖ + ‖z - n‖ := norm_sub_le _ _
  have hlin : 1 + ‖n‖ ≤ 13 * (1 + ‖z - n‖) := by
    nlinarith [norm_nonneg (z - n)]
  have hsq : 1 + ‖n‖ ^ 2 ≤ (1 + ‖n‖) ^ 2 := by nlinarith [norm_nonneg n]
  have hpow : (1 + ‖n‖ ^ 2) ^ (7 : ℕ) ≤
      13 ^ (14 : ℕ) * (1 + ‖z - n‖) ^ (14 : ℕ) := by
    calc
      _ ≤ ((1 + ‖n‖) ^ 2) ^ (7 : ℕ) := by gcongr
      _ = (1 + ‖n‖) ^ (14 : ℕ) := by ring
      _ ≤ (13 * (1 + ‖z - n‖)) ^ (14 : ℕ) := by gcongr
      _ = _ := by rw [mul_pow]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖n‖ ^ 2) ^ (7 : ℕ))).2
  calc
    _ = (1 + ‖n‖ ^ 2) ^ (7 : ℕ) * ‖K (z - n)‖ := mul_comm _ _
    _ ≤ (13 ^ (14 : ℕ) * (1 + ‖z - n‖) ^ (14 : ℕ)) * ‖K (z - n)‖ :=
      mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 13 ^ (14 : ℕ) * ((1 + ‖z - n‖) ^ (14 : ℕ) * ‖K (z - n)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdecay (z - n)) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_OddPowerNonlinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The odd-power defocusing nonlinearity

For an odd power `p = 2m + 1`, the scalar nonlinearity is a real polynomial
in a complex variable and its conjugate. Its real derivative has the two
circular components used in the linearized equation.
-/

namespace DefocusingNLS

noncomputable section

def oddPowerNonlinearity (m : ℕ) (z : ℂ) : ℂ := z ^ (m + 1) * star z ^ m

theorem contDiff_oddPowerNonlinearity (m : ℕ) :
    ContDiff ℝ ⊤ (oddPowerNonlinearity m) := by
  exact (contDiff_id.pow (m + 1)).mul
    ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.pow m)

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationWeightComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact expanding-weight comparisons for localization

The high-order localized norm produces a harmless additional zero-frequency
term. It is absorbed by the regularized low-order part of the exact Y_L weight.
-/

namespace DefocusingNLS

theorem localization_high_bessel_le (k r : ℝ) (hk : 0 ≤ k) (hr : 0 ≤ r) :
    (1 + r ^ 2) ^ k ≤ 2 ^ k * (1 + r ^ (2 * k)) := by
  have hbase : 1 + r ^ 2 ≤ 2 * max 1 (r ^ 2) := by
    linarith [le_max_left (1 : ℝ) (r ^ 2), le_max_right (1 : ℝ) (r ^ 2)]
  have hpow : (r ^ 2) ^ k = r ^ (2 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
    norm_num
  calc
    _ ≤ (2 * max 1 (r ^ 2)) ^ k := Real.rpow_le_rpow (by positivity) hbase hk
    _ = 2 ^ k * max 1 (r ^ (2 * k)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_max (by norm_num) (by positivity) hk, Real.one_rpow, hpow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSobolevLocalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted finite Fourier localization

This proves the weighted mixed Fourier bound in the verification of (lin:J-bound).
The kernel is a genuine Schwartz function; its positive Bessel-weighted modulus
is used only inside the Schur estimate. The later Fourier change of variables
must still carry the chosen Fourier normalization.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem localization_bessel_product (s : ℝ) (hs : 0 ≤ s)
    (x y : EuclideanSpace ℝ (Fin 12)) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤ 2 ^ (s / 2) *
      (1 + ‖y‖ ^ 2) ^ (s / 2) * (1 + ‖x - y‖ ^ 2) ^ (s / 2) := by
  have hn : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
    have hid : y + (x - y) = x := by abel
    simpa only [hid] using norm_add_le y (x - y)
  have hbase : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2) := by
    nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg (x - y),
      sq_nonneg (‖y‖ - ‖x - y‖), mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖x - y‖)]
  calc
    _ ≤ (2 * (1 + ‖y‖ ^ 2) * (1 + ‖x - y‖ ^ 2)) ^ (s / 2) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationFourierEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact homogeneous Fourier energy of a finite localized polynomial

The dilation identity supplies the factor L^(12-2s). The weighted mixed
estimate then controls both orders of Y by the exact Y_L coefficient norm.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousKernel_density_scale (s L : ℝ) (hL : 0 < L)
    (F : E → ℂ) (ξ : E) :
    ‖ξ‖ ^ (2 * s) * ‖(L ^ (12 : ℕ) : ℝ) • F (L • ξ)‖ ^ 2 =
      L ^ (24 - 2 * s) * (‖L • ξ‖ ^ (2 * s) * ‖F (L • ξ)‖ ^ 2) := by
  have hcoef : L ^ (24 - 2 * s) * L ^ (2 * s) = L ^ (24 : ℝ) := by
    rw [← Real.rpow_add hL]
    congr 1
    ring
  have hnat : (L ^ (12 : ℕ)) ^ 2 = L ^ (24 : ℝ) := by
    norm_num [← pow_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul,
    Real.norm_eq_abs, abs_of_pos hL, Real.mul_rpow hL.le (norm_nonneg ξ), mul_pow, hnat]
  calc
    _ = (L ^ (24 : ℝ) * ‖ξ‖ ^ (2 * s)) * ‖F (L • ξ)‖ ^ 2 := by ring
    _ = _ := by rw [← hcoef]; ring

theorem homogeneousKernel_dilation (s L : ℝ) (hL : 0 < L) (F : E → ℂ) :
    (∫ ξ, ‖ξ‖ ^ (2 * s) * ‖(L ^ (12 : ℕ) : ℝ) • F (L • ξ)‖ ^ 2) =
      L ^ (12 - 2 * s) * ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖F ξ‖ ^ 2 := by
  let H : E → ℝ := fun ξ => ‖ξ‖ ^ (2 * s) * ‖F ξ‖ ^ 2
  simp_rw [homogeneousKernel_density_scale s L hL F]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (volume : Measure E) H L (hR := hL.le), finrank_euclideanSpace_fin]
  change L ^ (24 - 2 * s) * ((L ^ (12 : ℕ))⁻¹ * ∫ ξ, H ξ) = _
  have hscale : L ^ (24 - 2 * s) * (L ^ (12 : ℕ))⁻¹ = L ^ (12 - 2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hL.le, ← Real.rpow_add hL]
    congr 1
    ring
  rw [← mul_assoc, hscale]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity and linearity of the radian Fourier integral

These statements apply directly to integrable physical functions, including
localized expanding-torus data.
-/

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integrable_radianFourierIntegrand {f : E → ℂ}
    (hf : Integrable f) (ξ : E) :
    Integrable (fun y => Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * f y) := by
  apply hf.bdd_mul (c := 1) (by fun_prop)
  exact Filter.Eventually.of_forall (fun y => (Complex.norm_exp_ofReal_mul_I _).le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact homogeneous scaling for the dyadic profile-membership estimate -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFourierDilation (a R : ℝ) (hR : 0 < R) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ((R ^ (12 - 2 * a) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      ((Units.mk0 R hR.ne') • ContinuousLinearEquiv.refl ℝ E)

@[simp] theorem homogeneousFourierDilation_apply (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousFourierDilation a R hR ψ ξ = (R ^ (12 - 2 * a) : ℝ) * ψ (R • ξ) := by
  simp [homogeneousFourierDilation]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Symbol estimates after normalization of a physical annulus

These estimates use the actual decay order `2 * a` of the profile.  The scale
factors cancel in every derivative, before applying a fixed annular cutoff.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def normalizedPhysicalProfile (a R : ℝ) (Q : E → ℂ) : E → ℂ :=
  fun x => (R ^ (2 * a) : ℝ) • Q (R • x)

theorem normalizedPhysicalProfile_contDiff (a R : ℝ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (normalizedPhysicalProfile a R Q) := by
  have hin : ContDiff ℝ ∞ (fun x : E => Q (R • x)) :=
    hQ.comp (contDiff_id.const_smul R)
  exact hin.const_smul (R ^ (2 * a))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationFatou
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Passing the localization energy bound to a Fourier-series limit

Fatou's lemma applies to the nonnegative Fourier energy densities indexed by
finite frequency sets. A uniform bound gives integrability of the limit as
well as the same numerical energy bound.
-/

open Filter MeasureTheory Topology

namespace DefocusingNLS

theorem localization_integral_limit
    (F : Finset frequencyLattice → EuclideanSpace ℝ (Fin 12) → ℝ)
    (f : EuclideanSpace ℝ (Fin 12) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hFI : ∀ S, Integrable (F S))
    (hFn : ∀ S x, 0 ≤ F S x) (hfn : ∀ x, 0 ≤ f x)
    (hlim : ∀ x, Tendsto (fun S => F S x) atTop (𝓝 (f x)))
    (hbound : ∀ S, (∫ x, F S x) ≤ C) :
    Integrable f ∧ (∫ x, f x) ≤ C := by
  have hm : AEStronglyMeasurable f := aestronglyMeasurable_of_tendsto_ae atTop
    (fun S => (hFI S).aestronglyMeasurable) (Eventually.of_forall hlim)
  have hlimE (x) : Tendsto (fun S => ENNReal.ofReal (F S x)) atTop (𝓝 (ENNReal.ofReal (f x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hlim x)
  have hFatou : (∫⁻ x, ENNReal.ofReal (f x)) ≤
      liminf (fun S => ∫⁻ x, ENNReal.ofReal (F S x)) atTop := by
    convert lintegral_liminf_le' (u := (atTop : Filter (Finset frequencyLattice))) (fun S =>
      (hFI S).aestronglyMeasurable.aemeasurable.ennreal_ofReal) using 1
    all_goals try with_reducible_and_instances rfl
    apply lintegral_congr
    intro x
    exact (hlimE x).liminf_eq.symm
  have hlimbound : liminf (fun S => ∫⁻ x, ENNReal.ofReal (F S x)) atTop ≤ ENNReal.ofReal C := by
    have hb (S : Finset frequencyLattice) : (∫⁻ x, ENNReal.ofReal (F S x)) ≤ ENNReal.ofReal C := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hFI S) (Eventually.of_forall (hFn S))]
      exact ENNReal.ofReal_le_ofReal (hbound S)
    simpa only [liminf_const] using
      liminf_le_liminf (f := (atTop : Filter (Finset frequencyLattice))) (Eventually.of_forall hb)
  have hL := hFatou.trans hlimbound
  have hI : Integrable f :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall hfn)).mp
      (ne_of_lt (hL.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hfn)] at hL
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hfn), ENNReal.toReal_ofReal hC] using hreal

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYLocalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual localization operator into the homogeneous completion

The operator is the Fourier realization of χ(y/L)v(y). Its norm has a bound
independent of L ≥ 1, with the exact manuscript Y and Y_L norms.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem norm_toLp_two_sq {f : E → ℂ} {μ : Measure E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingJetBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical jet control of expanding-torus sampling

A fixed finite set of physical Schwartz derivatives controls every sampled
vector, uniformly for all periods `L ≥ 1`.  The test function may vary with L.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def samplingDecaySeminorm : Seminorm ℝ 𝓢(E, ℂ) :=
  (Finset.Iic (12, 0)).sup (schwartzSeminormFamily ℝ E ℂ)

theorem samplingDecaySeminorm_continuous : Continuous samplingDecaySeminorm :=
  Seminorm.continuous_finsetSup fun p _ =>
    (schwartz_withSeminorms ℝ E ℂ).continuous_seminorm p

theorem decay_le_samplingDecaySeminorm (K : 𝓢(E, ℂ)) (x : E) :
    (1 + ‖x‖) ^ (12 : ℕ) * ‖K x‖ ≤ 2 ^ (12 : ℕ) * samplingDecaySeminorm K := by
  simpa only [samplingDecaySeminorm, schwartzSeminormFamily, norm_iteratedFDeriv_zero]
    using! SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (12, 0)) (k := 12) (n := 0) (by decide) (by decide) K x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzAnnulusSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling of physical symbol annuli

The Fourier sample of a physical radius-R annulus has norm O(R^(-a)),
uniformly for L ≥ R.  The constant uses finitely many symbol derivatives.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzPhysicalDilation (a R : ℝ) (hR : 0 < R) :
    𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  ((R ^ (-2 * a) : ℝ) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      ((Units.mk0 R⁻¹ (inv_ne_zero hR.ne')) • ContinuousLinearEquiv.refl ℝ E)

@[simp] theorem schwartzPhysicalDilation_apply (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    schwartzPhysicalDilation a R hR ψ y =
      (R ^ (-2 * a) : ℝ) * ψ (R⁻¹ • y) := by
  simp [schwartzPhysicalDilation]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCompactContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of smooth families with a common compact support

The support is fixed only after rescaling the physical cutoff.  No decay or
symbol hypothesis on the smooth coefficient is needed for this local result.
-/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- Spatial derivatives of a jointly smooth family vary jointly continuously. -/
theorem continuous_spatial_iteratedFDeriv (F : ℝ × E → ℂ)
    (hF : ContDiff ℝ ∞ F) (n : ℕ) :
    Continuous (fun p : ℝ × E => iteratedFDeriv ℝ n (fun x => F (p.1, x)) p.2) := by
  let J : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have he (t : ℝ) (x : E) :
      iteratedFDeriv ℝ n (fun y => F (t, y)) x =
        (iteratedFDeriv ℝ n F (t, x)).compContinuousLinearMap (fun _ => J) := by
    have h := J.iteratedFDeriv_comp_right
      (hF.comp (contDiff_const.add contDiff_id) :
        ContDiff ℝ ∞ (fun z : ℝ × E => F ((t, 0) + z))) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)
    simpa only [J, Function.comp_def, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add,
      iteratedFDeriv_comp_add_left] using h
  simp_rw [he]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin n => J)).continuous.comp (hF.continuous_iteratedFDeriv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

/-- Jointly continuous spatial jets and a fixed compact support give Schwartz continuity. -/
theorem continuous_schwartz_of_common_compact_support
    {P : Type*} [UniformSpace P] [WeaklyLocallyCompactSpace P]
    (f : P → 𝓢(E, ℂ)) (K : Set E) (hK : IsCompact K)
    (hs : ∀ t, tsupport (f t : E → ℂ) ⊆ K)
    (hj : ∀ n : ℕ, Continuous
      (fun p : P × E => iteratedFDeriv ℝ n (f p.1) p.2)) : Continuous f := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let B : ℝ := max R 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [continuous_iff_continuousAt]
  intro t
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds f (f t)).mpr
  rintro ⟨i, n⟩ ε hε
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hu : TendstoUniformly
      (fun s : P => fun x : K => iteratedFDeriv ℝ n (f s) x)
      (fun x : K => iteratedFDeriv ℝ n (f t) x) (𝓝 t) :=
    Continuous.tendstoUniformly _
      ((hj n).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) t
  have hd := (Metric.tendstoUniformly_iff.mp hu)
    (ε / (2 * B ^ i)) (by positivity)
  filter_upwards [hd] with s hst
  have hb : SchwartzMap.seminorm ℝ i n (f s - f t) ≤ ε / 2 := by
    apply SchwartzMap.seminorm_le_bound ℝ i n _ (by positivity)
    intro x
    by_cases hx : x ∈ K
    · have hdx : ‖iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x‖ <
          ε / (2 * B ^ i) := by
        simpa only [dist_eq_norm, norm_sub_rev] using hst ⟨x, hx⟩
      have hxB : ‖x‖ ≤ B := (hR x hx).trans (le_max_left _ _)
      have hdif : iteratedFDeriv ℝ n (f s - f t) x =
          iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x :=
        iteratedFDeriv_sub_apply ((f s).smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
          ((f t).smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      rw [hdif]
      calc
        _ ≤ B ^ i * ‖iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxB i) (norm_nonneg _)
        _ ≤ B ^ i * (ε / (2 * B ^ i)) :=
          mul_le_mul_of_nonneg_left hdx.le (by positivity)
        _ = ε / 2 := by field_simp
    · have hzero (u : P) : iteratedFDeriv ℝ n (f u) x = 0 := by
        by_contra hn
        exact hx (hs u (support_iteratedFDeriv_subset n hn))
      have hdif : iteratedFDeriv ℝ n (f s - f t) x =
          iteratedFDeriv ℝ n (f s) x - iteratedFDeriv ℝ n (f t) x :=
        iteratedFDeriv_sub_apply ((f s).smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
          ((f t).smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      rw [hdif, hzero s, hzero t, sub_self, norm_zero, mul_zero]
      positivity
  exact hb.trans_lt (by linarith)

/-- Multiplication of a jointly smooth family by a fixed compact cutoff. -/
noncomputable def compactSmoothFamily (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (F : ℝ × E → ℂ)
    (hF : ContDiff ℝ ∞ F) (t : ℝ) : 𝓢(E, ℂ) :=
  (hκ.mul_right (f' := fun x => F (t, x))).toSchwartzMap
    (κ.smooth'.mul (hF.comp (contDiff_const.prodMk contDiff_id)))

@[simp] theorem compactSmoothFamily_apply (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (F : ℝ × E → ℂ)
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (x : E) :
    compactSmoothFamily κ hκ F hF t x = κ x * F (t, x) := rfl

theorem continuous_compactSmoothFamily (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (F : ℝ × E → ℂ)
    (hF : ContDiff ℝ ∞ F) : Continuous (compactSmoothFamily κ hκ F hF) := by
  apply continuous_schwartz_of_common_compact_support _ (tsupport (κ : E → ℂ)) hκ
  · intro t
    exact tsupport_mul_subset_left
  · intro n
    exact continuous_spatial_iteratedFDeriv (fun p => κ p.2 * F p)
      ((κ.smooth'.comp contDiff_snd).mul hF) n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFiniteJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite derivative bounds used by the cutoff residual

The nonlinear estimate concerns the actual scalar odd-power polynomial.  The
annular estimate only uses derivatives where the compact coefficient lives.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def annularCoefficientProduct (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (f : E → ℂ) (hf : ContDiff ℝ ∞ f) :
    𝓢(E, ℂ) := (hκ.mul_right (f' := f)).toSchwartzMap (κ.smooth'.mul hf)

@[simp] theorem annularCoefficientProduct_apply (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (x : E) :
    annularCoefficientProduct κ hκ f hf x = κ x * f x := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact normalization of the cutoff residual

The residual has three terms. When
`p = 2m+1` and `2am = 1`, all three have the common physical factor L^(-2-2a).
-/

open scoped SchwartzMap Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem oddPowerNonlinearity_real_mul (m : ℕ) (c : ℝ) (z : ℂ) :
    oddPowerNonlinearity m ((c : ℂ) * z) =
      ((c ^ (2 * m + 1) : ℝ) : ℂ) * oddPowerNonlinearity m z := by
  simp only [oddPowerNonlinearity, mul_pow, star_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_pow]
  rw [show 2 * m + 1 = (m + 1) + m by omega, pow_add]
  ring

noncomputable def normalizedCutoffResidual (a L : ℝ) (m : ℕ)
    (χ : E → ℝ) (Q : E → ℂ) (x : E) : ℂ :=
  2 * (∑ j : Fin 12,
    (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
      ((L ^ (2 * a + 1) : ℝ) * fderiv ℝ Q (L • x) ((EuclideanSpace.basisFun (Fin 12) ℝ) j))) +
    (Δ χ x : ℂ) * ((L ^ (2 * a) : ℝ) * Q (L • x)) +
    ((χ x - χ x ^ (2 * m + 1) : ℝ) : ℂ) *
      oddPowerNonlinearity m ((L ^ (2 * a) : ℝ) * Q (L • x))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact annular coefficients of the cutoff residual -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffGradientCoefficient (χ : 𝓢(E, ℝ)) (j : Fin 12) : 𝓢(E, ℂ) :=
  (SchwartzMap.evalCLM ℝ E ℝ ((EuclideanSpace.basisFun (Fin 12) ℝ) j)
    (SchwartzMap.fderivCLM ℝ E ℝ χ)).postcompCLM Complex.ofRealCLM

@[simp] theorem cutoffGradientCoefficient_apply (χ : 𝓢(E, ℝ)) (j : Fin 12) (x : E) :
    cutoffGradientCoefficient χ j x =
      (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) := rfl

noncomputable def cutoffLaplacianCoefficient (χ : 𝓢(E, ℝ)) : 𝓢(E, ℂ) :=
  (Δ χ).postcompCLM Complex.ofRealCLM

@[simp] theorem cutoffLaplacianCoefficient_apply (χ : 𝓢(E, ℝ)) (x : E) :
    cutoffLaplacianCoefficient χ x = (Δ (χ : E → ℝ) x : ℂ) := by
  simp only [cutoffLaplacianCoefficient, SchwartzMap.postcompCLM_apply,
    SchwartzMap.laplacian_apply, Complex.ofRealCLM_apply]

noncomputable def cutoffPowerCoefficient (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ)) (m : ℕ) : 𝓢(E, ℂ) :=
  ((hχ.comp_left (g := fun t : ℝ => t - t ^ (2 * m + 1)) (by simp)).toSchwartzMap
    (χ.smooth'.sub (χ.smooth'.pow (2 * m + 1)))).postcompCLM Complex.ofRealCLM

@[simp] theorem cutoffPowerCoefficient_apply (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ)) (m : ℕ) (x : E) :
    cutoffPowerCoefficient χ hχ m x = ((χ x - χ x ^ (2 * m + 1) : ℝ) : ℂ) := rfl

theorem tsupport_annulus_of_zero (f : E → ℂ)
    (hz : ∀ x, ‖x‖ < 1 / 2 ∨ 2 < ‖x‖ → f x = 0) :
    ∀ x ∈ tsupport f, (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  have hs : tsupport f ⊆ {x : E | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
    apply closure_minimal
    · intro x hx
      constructor
      · by_contra hn
        exact hx (hz x (Or.inl (lt_of_not_ge hn)))
      · by_contra hn
        exact hx (hz x (Or.inr (lt_of_not_ge hn)))
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
  exact fun x hx => hs hx

theorem cutoff_eventually_constant (χ : 𝓢(E, ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) (x : E)
    (hx : ‖x‖ < 1 / 2 ∨ 2 < ‖x‖) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ (χ : E → ℝ) =ᶠ[nhds x] fun _ => c := by
  rcases hx with hx | hx
  · refine ⟨1, Or.inr rfl, ?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact hχone y hy
  · refine ⟨0, Or.inl rfl, ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hχzero y hy

theorem cutoffGradientCoefficient_annulus (χ : 𝓢(E, ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) (j : Fin 12) :
    ∀ x ∈ tsupport (cutoffGradientCoefficient χ j : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply tsupport_annulus_of_zero
  intro x hx
  obtain ⟨c, _, hc⟩ := cutoff_eventually_constant χ hχone hχzero x hx
  rw [cutoffGradientCoefficient_apply, hc.fderiv_eq]
  simp

theorem cutoffLaplacianCoefficient_annulus (χ : 𝓢(E, ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) :
    ∀ x ∈ tsupport (cutoffLaplacianCoefficient χ : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply tsupport_annulus_of_zero
  intro x hx
  obtain ⟨c, _, hc⟩ := cutoff_eventually_constant χ hχone hχzero x hx
  rw [cutoffLaplacianCoefficient_apply, (InnerProductSpace.laplacian_congr_nhds hc).eq_of_nhds]
  simp

theorem cutoffPowerCoefficient_annulus (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ)) (m : ℕ)
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) :
    ∀ x ∈ tsupport (cutoffPowerCoefficient χ hχ m : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply tsupport_annulus_of_zero
  intro x hx
  obtain ⟨c, hc, heq⟩ := cutoff_eventually_constant χ hχone hχzero x hx
  rw [cutoffPowerCoefficient_apply, heq.eq_of_nhds]
  rcases hc with rfl | rfl <;> simp

theorem hasCompactSupport_of_cutoff_annulus (f : E → ℂ)
    (hf : ∀ x ∈ tsupport f, (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    HasCompactSupport f := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) 2) (isClosed_tsupport f)
  intro x hx
  simpa only [Metric.mem_closedBall, dist_zero_right] using (hf x hx).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets of the normalized cutoff residual -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem normalizedPhysicalProfile_fderiv (a L : ℝ) (hL : 0 < L)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x v : E) :
    fderiv ℝ (normalizedPhysicalProfile a L Q) x v =
      (L ^ (2 * a + 1) : ℝ) * fderiv ℝ Q (L • x) v := by
  have hin : DifferentiableAt ℝ (fun y : E => Q (L • y)) x :=
    (hQ.comp (contDiff_id.const_smul L)).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
  have hp : L ^ (2 * a) * L = L ^ (2 * a + 1) := by
    calc
      _ = L ^ (2 * a) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := (Real.rpow_add hL _ _).symm
  unfold normalizedPhysicalProfile
  rw [fderiv_fun_const_smul hin, fderiv_comp_smul]
  simp only [smul_apply, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hp]

section Residual

variable (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
  (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
  (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)

include hχone hχzero in
theorem gradient_compact (j : Fin 12) :
    HasCompactSupport (cutoffGradientCoefficient χ j : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffGradientCoefficient_annulus χ hχone hχzero j)

include hχone hχzero in
theorem laplacian_compact :
    HasCompactSupport (cutoffLaplacianCoefficient χ : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffLaplacianCoefficient_annulus χ hχone hχzero)

include hχone hχzero in
theorem power_compact (m : ℕ) :
    HasCompactSupport (cutoffPowerCoefficient χ hχ m : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffPowerCoefficient_annulus χ hχ m hχone hχzero)

noncomputable def normalizedCutoffResidualSchwartz (a L : ℝ) (m : ℕ)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : 𝓢(E, ℂ) :=
  let f := normalizedPhysicalProfile a L Q
  let hf := normalizedPhysicalProfile_contDiff a L Q hQ
  let hdf := (contDiff_infty_iff_fderiv.mp hf).2
  (2 : ℂ) • (∑ j : Fin 12, annularCoefficientProduct
    (cutoffGradientCoefficient χ j) (gradient_compact χ hχone hχzero j)
    (fun x => fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 12) ℝ) j))
    (hdf.clm_apply contDiff_const)) +
  annularCoefficientProduct (cutoffLaplacianCoefficient χ) (laplacian_compact χ hχone hχzero)
    f hf +
  annularCoefficientProduct (cutoffPowerCoefficient χ hχ m) (power_compact χ hχ hχone hχzero m)
    (fun x => oddPowerNonlinearity m (f x))
    (((contDiff_oddPowerNonlinearity m).of_le (show (∞ : ℕ∞ω) ≤ ⊤ by simp)).comp hf)

theorem normalizedCutoffResidualSchwartz_apply (a L : ℝ) (m : ℕ) (hL : 0 < L)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L m Q hQ x =
      normalizedCutoffResidual a L m χ Q x := by
  simp only [normalizedCutoffResidualSchwartz, add_apply, smul_apply,
    sum_apply, annularCoefficientProduct_apply, cutoffGradientCoefficient_apply,
    cutoffLaplacianCoefficient_apply, cutoffPowerCoefficient_apply,
    normalizedPhysicalProfile_fderiv a L hL Q hQ, normalizedPhysicalProfile,
    Complex.real_smul, normalizedCutoffResidual, smul_eq_mul]

attribute [local irreducible] cutoffGradientCoefficient cutoffLaplacianCoefficient
  cutoffPowerCoefficient annularCoefficientProduct

end Residual
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact cutoff residual has expanding-torus norm O(L^(-2-a)) -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffResidualSchwartz (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (a L : ℝ) (hL : 0 < L) (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : 𝓢(E, ℂ) :=
  ((L ^ (-2 : ℝ) : ℝ) : ℂ) • schwartzPhysicalDilation a L hL
    (normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L m Q hQ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFamilyContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous cutoff-profile and residual paths

These are the actual sampled physical functions.  The fixed-support rescaling
makes their Schwartz and Hilbert continuity independent of any symbol bounds.
The symbol bounds remain responsible for the separate uniform norm estimates.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Scale" => {L : ℝ // 1 ≤ L}

noncomputable def compactDilationFamily (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : ℝ) : 𝓢(E, ℂ) :=
  compactSmoothFamily κ hκ (fun p => Q (p.1 • p.2))
    (hQ.comp (contDiff_fst.smul contDiff_snd)) L

@[simp] theorem compactDilationFamily_apply (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : ℝ) (x : E) : compactDilationFamily κ hκ Q hQ L x = κ x * Q (L • x) := rfl

theorem continuous_compactDilationFamily (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (compactDilationFamily κ hκ Q hQ) := by
  unfold compactDilationFamily
  exact continuous_compactSmoothFamily κ hκ _ _

theorem continuous_scale_rpow (b : ℝ) :
    Continuous (fun L : Scale => L.1 ^ b) :=
  continuous_subtype_val.rpow_const
    (fun L => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one L.2)))

noncomputable def normalizedCompactProfile (a : ℝ) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : Scale) : 𝓢(E, ℂ) :=
  (L.1 ^ (2 * a) : ℝ) • compactDilationFamily κ hκ Q hQ L.1

@[simp] theorem normalizedCompactProfile_apply (a : ℝ) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : Scale) (x : E) :
    normalizedCompactProfile a κ hκ Q hQ L x =
      κ x * ((L.1 ^ (2 * a) : ℝ) * Q (L.1 • x)) := by
  simp only [normalizedCompactProfile, smul_apply, compactDilationFamily_apply,
    Complex.real_smul]
  ring

theorem continuous_normalizedCompactProfile (a : ℝ) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (normalizedCompactProfile a κ hκ Q hQ) :=
  (continuous_scale_rpow (2 * a)).smul
    ((continuous_compactDilationFamily κ hκ Q hQ).comp continuous_subtype_val)

section Residual

variable (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
  (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
  (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)

include hχone hχzero in
theorem family_gradient_compact (j : Fin 12) :
    HasCompactSupport (cutoffGradientCoefficient χ j : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffGradientCoefficient_annulus χ hχone hχzero j)

include hχone hχzero in
theorem family_laplacian_compact :
    HasCompactSupport (cutoffLaplacianCoefficient χ : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffLaplacianCoefficient_annulus χ hχone hχzero)

include hχone hχzero in
theorem family_power_compact (m : ℕ) :
    HasCompactSupport (cutoffPowerCoefficient χ hχ m : E → ℂ) :=
  hasCompactSupport_of_cutoff_annulus _ (cutoffPowerCoefficient_annulus χ hχ m hχone hχzero)

/-- The normalized three-term residual is a continuous Schwartz family. -/
theorem continuous_normalizedCutoffResidualSchwartz (a : ℝ) (m : ℕ)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : Scale =>
      normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L.1 m Q hQ) := by
  let Qj (j : Fin 12) : E → ℂ :=
    fun x => fderiv ℝ Q x ((EuclideanSpace.basisFun (Fin 12) ℝ) j)
  have hQj (j : Fin 12) : ContDiff ℝ ∞ (Qj j) :=
    (contDiff_infty_iff_fderiv.mp hQ).2.clm_apply contDiff_const
  have hN : ContDiff ℝ ∞ (fun x => oddPowerNonlinearity m (Q x)) :=
    ((contDiff_oddPowerNonlinearity m).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp hQ
  let A (j : Fin 12) := compactDilationFamily (cutoffGradientCoefficient χ j)
    (family_gradient_compact χ hχone hχzero j) (Qj j) (hQj j)
  let B := compactDilationFamily (cutoffLaplacianCoefficient χ)
    (family_laplacian_compact χ hχone hχzero) Q hQ
  let C := compactDilationFamily (cutoffPowerCoefficient χ hχ m)
    (family_power_compact χ hχ hχone hχzero m)
    (fun x => oddPowerNonlinearity m (Q x)) hN
  have hcA (j : Fin 12) : Continuous (fun L : Scale =>
      (L.1 ^ (2 * a + 1) : ℝ) • A j L.1) :=
    (continuous_scale_rpow _).smul
      ((continuous_compactDilationFamily _ _ _ _).comp continuous_subtype_val)
  have hcB : Continuous (fun L : Scale => (L.1 ^ (2 * a) : ℝ) • B L.1) :=
    (continuous_scale_rpow _).smul
      ((continuous_compactDilationFamily _ _ _ _).comp continuous_subtype_val)
  have hcC : Continuous (fun L : Scale =>
      ((L.1 ^ (2 * a)) ^ (2 * m + 1) : ℝ) • C L.1) :=
    ((continuous_scale_rpow _).pow _).smul
      ((continuous_compactDilationFamily _ _ _ _).comp continuous_subtype_val)
  have he (L : Scale) : normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L.1 m Q hQ =
      (2 : ℂ) • (∑ j, (L.1 ^ (2 * a + 1) : ℝ) • A j L.1) +
        (L.1 ^ (2 * a) : ℝ) • B L.1 +
        ((L.1 ^ (2 * a)) ^ (2 * m + 1) : ℝ) • C L.1 := by
    ext x
    rw [normalizedCutoffResidualSchwartz_apply χ hχ hχone hχzero a L.1 m
      (lt_of_lt_of_le zero_lt_one L.2) Q hQ]
    simp only [add_apply, smul_apply, sum_apply, A, B, C, compactDilationFamily_apply,
      cutoffGradientCoefficient_apply, cutoffLaplacianCoefficient_apply,
      cutoffPowerCoefficient_apply, Complex.real_smul, Qj, normalizedCutoffResidual,
      oddPowerNonlinearity_real_mul]
    congr 1
    · congr 1
      · congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      · ring
    · ring
  simp_rw [he]
  exact ((continuous_finsetSum _ (fun j _ => hcA j)).const_smul (2 : ℂ)).add hcB |>.add hcC

end Residual

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The differential recurrence of the normalized outgoing solution -/

open Filter Topology

namespace DefocusingNLS

noncomputable def normalizedSlowSolution (q : ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  x ^ q * regularizedSlowSolution q m x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateRecipe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact K=34 recipe of the manuscript, Appendix `cert:profile`.
All operations here are rational. Its analytic interpretation is established
separately; no certificate comparison is assumed. -/

namespace DefocusingNLS.ProfileCertificate

def centerB : ℚ := 33477606871236 / 100000000000000
def centerZ : ℚ := 270506819293654 / 100000000000000
def radius : ℚ := 1 / 100000000

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual free-profile quotient on the certified disk. -/

namespace DefocusingNLS.ProfileCertificate

theorem disk_coordinates (w : Metric.closedBall (0 : ℂ) (radius : ℝ)) :
    |w.val.re| ≤ (radius : ℝ) ∧ |w.val.im| ≤ (radius : ℝ) := by
  have h : ‖w.val‖ ≤ (radius : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileProductMatching
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The four-real-dimensional degree step for simultaneous value and slope matching. -/

open Filter
namespace DefocusingNLS.ProfileCertificate

abbrev ProfileMatchingBall := Metric.closedBall (0 : ℂ × ℂ) (radius : ℝ)

noncomputable def profileMatchingParameter (z : ProfileMatchingBall) :
    Metric.closedBall (0 : ℂ) (radius : ℝ) :=
  ⟨z.val.2,by
    have hz : ‖z.val‖ ≤ (radius : ℝ) := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using z.property
    simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_snd_le z.val).trans hz⟩

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeInitialField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first-order system for the short free radial initial-value problem. -/

open Set
namespace DefocusingNLS

noncomputable def radialFreeCoefficient (r : ℝ) : ℂ :=
  ((11/r : ℝ) : ℂ)+Complex.I*((r/2 : ℝ) : ℂ)

noncomputable def radialFreeField (b r : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (x.2,-radialFreeCoefficient r*x.2-(b : ℂ)*x.1)

theorem radialFreeCoefficient_norm (r : ℝ) (hr : r ∈ Icc (3 : ℝ) (10/3)) :
    ‖radialFreeCoefficient r‖ ≤ 6 := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hdiv : 11/r ≤ (11/3 : ℝ) := (div_le_iff₀ hr0).mpr (by linarith [hr.1])
  have hn := norm_add_le (((11/r : ℝ) : ℂ)) (Complex.I*((r/2 : ℝ) : ℂ))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hr0),
    abs_of_pos (div_pos hr0 (by norm_num))] at hn
  exact hn.trans (by linarith [hr.2])

theorem radialFreeField_norm (b r : ℝ) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hr : r ∈ Icc (3 : ℝ) (10/3)) (x : ℂ × ℂ) :
    ‖radialFreeField b r x‖ ≤ 7*‖x‖ := by
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0]
    linarith [hb.2]
  have hs : ‖-radialFreeCoefficient r*x.2-(b : ℂ)*x.1‖ ≤ 7*‖x‖ := by
    calc
      _ ≤ ‖-radialFreeCoefficient r*x.2‖+‖(b : ℂ)*x.1‖ := norm_sub_le _ _
      _ = ‖radialFreeCoefficient r‖*‖x.2‖+‖(b : ℂ)‖*‖x.1‖ := by rw [norm_mul,norm_neg,norm_mul]
      _ ≤ 6*‖x.2‖+1*‖x.1‖ := by gcongr; exact radialFreeCoefficient_norm r hr
      _ ≤ 6*‖x‖+1*‖x‖ := by gcongr; exacts [norm_snd_le x,norm_fst_le x]
      _ = 7*‖x‖ := by ring
  change max ‖x.2‖ ‖-radialFreeCoefficient r*x.2-(b : ℂ)*x.1‖ ≤ _
  exact max_le ((norm_snd_le x).trans (by nlinarith [norm_nonneg x])) hs

theorem radialFreeField_sub (b r : ℝ) (x y : ℂ × ℂ) :
    radialFreeField b r (x-y)=radialFreeField b r x-radialFreeField b r y := by
  apply Prod.ext
  · rfl
  · change -radialFreeCoefficient r*(x.2-y.2)-(b : ℂ)*(x.1-y.1)=
      (-radialFreeCoefficient r*x.2-(b : ℂ)*x.1)-(-radialFreeCoefficient r*y.2-(b : ℂ)*y.1)
    ring

theorem radialFreeField_lipschitz (b r : ℝ) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hr : r ∈ Icc (3 : ℝ) (10/3)) : LipschitzWith 7 (radialFreeField b r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm]
  rw [← radialFreeField_sub]
  exact radialFreeField_norm b r hb hr (x-y)

theorem radialFreeField_continuousOn (b l u : ℝ) (hl : 0 < l) (x : ℂ × ℂ) :
    ContinuousOn (fun r => radialFreeField b r x) (Icc l u) := by
  have hdiv : ContinuousOn (fun r : ℝ => 11/r) (Icc l u) :=
    continuousOn_const.div continuousOn_id (fun r hr => ne_of_gt (hl.trans_le hr.1))
  have hc : ContinuousOn radialFreeCoefficient (Icc l u) :=
    (Complex.continuous_ofReal.comp_continuousOn hdiv).add
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).continuousOn))
  exact continuousOn_const.prodMk ((hc.neg.mul continuousOn_const).sub continuousOn_const)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeInitialExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded integral solution of the free initial-value problem on the manuscript's short shell. -/

open Set Metric MeasureTheory ODE
namespace DefocusingNLS

theorem exists_radial_free_initial (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ)) :
    ∃ X : ℝ → ℂ × ℂ, Continuous X ∧ X l=(1,0) ∧
      (∀ r ∈ Icc l u, X r=(1,0)+∫ t in l..r, radialFreeField b t (X t)) ∧
      (∀ r, ‖X r‖ ≤ 2) := by
  let t₀ : Icc l u := ⟨l,le_rfl,hlu⟩
  let x₀ : ℂ × ℂ := (1,0)
  have hX : ∀ x ∈ closedBall x₀ 1, ‖x‖ ≤ (2 : ℝ) := by
    intro x hx
    have hd : ‖x-x₀‖ ≤ 1 := mem_closedBall_iff_norm.mp hx
    calc
      ‖x‖ = ‖(x-x₀)+x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-x₀‖+‖x₀‖ := norm_add_le _ _
      _ ≤ 2 := by norm_num [x₀] at hd ⊢ <;> linarith
  have hPL : IsPicardLindelof (radialFreeField b) t₀ x₀ 1 0 14 7 := by
    constructor
    · intro t ht
      exact (radialFreeField_lipschitz b t hb ⟨hl.trans ht.1,ht.2.trans hu⟩).lipschitzOnWith
    · intro x _
      exact radialFreeField_continuousOn b l u (by linarith) x
    · intro t ht x hx
      exact (radialFreeField_norm b t hb ⟨hl.trans ht.1,ht.2.trans hu⟩ x).trans (by
        have hh := hX x hx
        change 7*‖x‖ ≤ (14 : ℝ)
        linarith)
    · change (14 : ℝ)*max (u-l) (l-l) ≤ 1-0
      rw [sub_self,max_eq_left (sub_nonneg.mpr hlu)]
      linarith
  have hx : x₀ ∈ closedBall x₀ (0 : NNReal) := mem_closedBall_self le_rfl
  obtain ⟨α,hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx
  have he : ∀ r ∈ Icc l u, α.compProj r=ODE.picard (radialFreeField b) l x₀ α.compProj r := by
    intro r hr
    rw [ODE.FunSpace.compProj_of_mem hr]
    exact (ODE.FunSpace.isFixedPt_next_iff hPL hx).mp hα ⟨r,hr⟩
  refine ⟨α.compProj,α.continuous_compProj,?_,?_,?_⟩
  · simpa only [ODE.picard_apply,intervalIntegral.integral_same,add_zero] using he l ⟨le_rfl,hlu⟩
  · intro r hr
    exact he r hr
  · intro r
    exact hX (α.compProj r) (α.compProj_mem_closedBall hPL.mul_max_le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Scalar integral equations for the actual complex free profile. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialFreeField_continuousOn_curve (b l u : ℝ) (hl : 0 < l)
    (X : ℝ → ℂ × ℂ) (hX : Continuous X) :
    ContinuousOn (fun t => radialFreeField b t (X t)) (Icc l u) := by
  have hdiv : ContinuousOn (fun t : ℝ => 11/t) (Icc l u) :=
    continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (hl.trans_le ht.1))
  have hc : ContinuousOn radialFreeCoefficient (Icc l u) :=
    (Complex.continuous_ofReal.comp_continuousOn hdiv).add
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).continuousOn))
  exact hX.snd.continuousOn.prodMk
    ((hc.neg.mul hX.snd.continuousOn).sub (continuousOn_const.mul hX.fst.continuousOn))

theorem exists_radial_free_components (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ)) :
    ∃ F G : ℝ → ℂ, Continuous F ∧ Continuous G ∧
      (∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t) ∧
      (∀ r ∈ Icc l u, G r=∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t) ∧
      (∀ r, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) := by
  obtain ⟨X,hX,_,he,hB⟩ := exists_radial_free_initial b l u hb hl hu hlu hwidth
  have hfi (r : ℝ) (hr : r ∈ Icc l u) :
      IntervalIntegrable (fun t => radialFreeField b t (X t)) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((radialFreeField_continuousOn_curve b l u (by linarith) X hX).mono
        (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  refine ⟨fun r => (X r).1,fun r => (X r).2,hX.fst,hX.snd,?_,?_,?_⟩
  · intro r hr
    have hf := congrArg Prod.fst (he r hr)
    have hi := (ContinuousLinearMap.fst ℂ ℂ ℂ).intervalIntegral_comp_comm (hfi r hr)
    change (∫ t in l..r, (X t).2)=(∫ t in l..r, radialFreeField b t (X t)).1 at hi
    change (X r).1=1+(∫ t in l..r, radialFreeField b t (X t)).1 at hf
    rwa [← hi] at hf
  · intro r hr
    have hg := congrArg Prod.snd (he r hr)
    have hi := (ContinuousLinearMap.snd ℂ ℂ ℂ).intervalIntegral_comp_comm (hfi r hr)
    change (∫ t in l..r, -radialFreeCoefficient t*(X t).2-(b : ℂ)*(X t).1)=
      (∫ t in l..r, radialFreeField b t (X t)).2 at hi
    change (X r).2=0+(∫ t in l..r, radialFreeField b t (X t)).2 at hg
    simpa only [← hi,zero_add] using hg
  · intro r
    exact ⟨(norm_fst_le (X r)).trans (hB r),(norm_snd_le (X r)).trans (hB r)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeShortBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative bootstrap on the short free shell: |F′|≤.35(r-l), |F-1|≤.175(r-l)². -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radialFreeForcing_norm (b r : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hr : r ∈ Icc (3 : ℝ) (10/3))
    (z w : ℂ) : ‖-radialFreeCoefficient r*w-(b : ℂ)*z‖ ≤ 6*‖w‖+(335/1000 : ℝ)*‖z‖ := by
  have hbn : ‖(b : ℂ)‖ ≤ (335/1000 : ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [hb.1])]
    exact hb.2
  calc
    _ ≤ ‖-radialFreeCoefficient r*w‖+‖(b : ℂ)*z‖ := norm_sub_le _ _
    _ = ‖radialFreeCoefficient r‖*‖w‖+‖(b : ℂ)‖*‖z‖ := by rw [norm_mul,norm_neg,norm_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (radialFreeCoefficient_norm r hr) (norm_nonneg w))
      (mul_le_mul_of_nonneg_right hbn (norm_nonneg z))

theorem radial_complex_integral_bound (l r C : ℝ) (hlr : l ≤ r) (f : ℝ → ℂ)
    (hf : ∀ t ∈ Icc l r, ‖f t‖ ≤ C) : ‖∫ t in l..r, f t‖ ≤ C*(r-l) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
    hf t ⟨(uIoc_of_le hlr ▸ ht).1.le,(uIoc_of_le hlr ▸ ht).2⟩)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hlr)] using h

theorem radial_free_short_bounds (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (_hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (F G : ℝ → ℂ)
    (hF : ∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t)
    (hG : ∀ r ∈ Icc l u, G r=∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l u, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) :
    ∀ r ∈ Icc l u, ‖G r‖ ≤ (35/100 : ℝ)*(r-l) ∧
      ‖F r-1‖ ≤ (175/1000 : ℝ)*(r-l)^2 := by
  have hs (r : ℝ) (hr : r ∈ Icc l u) : r ∈ Icc (3 : ℝ) (10/3) :=
    ⟨hl.trans hr.1,hr.2.trans hu⟩
  have hg₁ : ∀ r ∈ Icc l u, ‖G r‖ ≤ 14*(r-l) := by
    intro r hr
    rw [hG r hr]
    apply radial_complex_integral_bound l r 14 hr.1
    intro t ht
    have htU : t ∈ Icc l u := ⟨ht.1,ht.2.trans hr.2⟩
    have h := radialFreeForcing_norm b t hb (hs t htU) (F t) (G t)
    have hf := (hB t htU).1
    have hg := (hB t htU).2
    linarith
  have hf₁ : ∀ r ∈ Icc l u, ‖F r-1‖ ≤ (14/1000 : ℝ)*(r-l) := by
    intro r hr
    have he : F r-1=∫ t in l..r, G t := by rw [hF r hr]; ring
    rw [he]
    apply radial_complex_integral_bound l r (14/1000) hr.1
    intro t ht
    have hg := hg₁ t ⟨ht.1,ht.2.trans hr.2⟩
    have hw : t-l ≤ (1/1000 : ℝ) := by linarith [ht.2,hr.2]
    linarith
  have hf₂ : ∀ r ∈ Icc l u, ‖F r‖ ≤ 1+(14/1000000 : ℝ) := by
    intro r hr
    have hn : ‖F r‖ ≤ ‖F r-1‖+1 := by
      have h := norm_add_le (F r-1) (1 : ℂ)
      simpa only [sub_add_cancel,norm_one] using h
    have hf := hf₁ r hr
    have hw : r-l ≤ (1/1000 : ℝ) := by linarith [hr.2]
    linarith
  have hg₂ : ∀ r ∈ Icc l u, ‖G r‖ ≤ (42/100 : ℝ)*(r-l) := by
    intro r hr
    rw [hG r hr]
    apply radial_complex_integral_bound l r (42/100) hr.1
    intro t ht
    have htU : t ∈ Icc l u := ⟨ht.1,ht.2.trans hr.2⟩
    have hg := hg₁ t htU
    have hw : t-l ≤ (1/1000 : ℝ) := by linarith [ht.2,hr.2]
    have hf := hf₂ t htU
    have hn := radialFreeForcing_norm b t hb (hs t htU) (F t) (G t)
    linarith
  have hg₃ : ∀ r ∈ Icc l u, ‖G r‖ ≤ (35/100 : ℝ)*(r-l) := by
    intro r hr
    rw [hG r hr]
    apply radial_complex_integral_bound l r (35/100) hr.1
    intro t ht
    have htU : t ∈ Icc l u := ⟨ht.1,ht.2.trans hr.2⟩
    have hg := hg₂ t htU
    have hw : t-l ≤ (1/1000 : ℝ) := by linarith [ht.2,hr.2]
    have hf := hf₂ t htU
    have hn := radialFreeForcing_norm b t hb (hs t htU) (F t) (G t)
    linarith
  intro r hr
  refine ⟨hg₃ r hr,?_⟩
  have he : F r-1=∫ t in l..r, G t := by rw [hF r hr]; ring
  rw [he]
  have hi : (∫ t in l..r, (35/100 : ℝ)*(t-l))=(175/1000 : ℝ)*(r-l)^2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => l)
      (continuous_id.intervalIntegrable l r) (continuous_const.intervalIntegrable l r),
      integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hi]
  apply intervalIntegral.norm_integral_le_of_norm_le hr.1
    (Eventually.of_forall (fun t ht => hg₃ t ⟨ht.1.le,ht.2.trans hr.2⟩))
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable l r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeTaylor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform second-order Taylor remainder for the short free initial-value solution. -/

open Set MeasureTheory Filter
namespace DefocusingNLS

theorem radialFreeForcing_remainder (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hwidth : u-l ≤ (1/1000 : ℝ))
    (F G : ℝ → ℂ)
    (hB : ∀ r ∈ Icc l u, ‖G r‖ ≤ (35/100 : ℝ)*(r-l) ∧
      ‖F r-1‖ ≤ (175/1000 : ℝ)*(r-l)^2) :
    ∀ r ∈ Icc l u, ‖-radialFreeCoefficient r*G r-(b : ℂ)*F r+(b : ℂ)‖ ≤ (3/1000 : ℝ) := by
  intro r hr
  have he : -radialFreeCoefficient r*G r-(b : ℂ)*F r+(b : ℂ)=
      -radialFreeCoefficient r*G r-(b : ℂ)*(F r-1) := by ring
  rw [he]
  have hn := radialFreeForcing_norm b r hb ⟨hl.trans hr.1,hr.2.trans hu⟩ (F r-1) (G r)
  have hb' := hB r hr
  have hw : r-l ≤ (1/1000 : ℝ) := by linarith [hr.2]
  have hw0 : 0 ≤ r-l := sub_nonneg.mpr hr.1
  have hs : (r-l)^2 ≤ (1/1000 : ℝ)^2 := pow_le_pow_left₀ hw0 hw 2
  nlinarith [hb'.1,hb'.2]

theorem radial_integral_affine (b : ℂ) (l r : ℝ) :
    (∫ t in l..r, b*((t-l : ℝ) : ℂ))=b/2*((r-l : ℝ) : ℂ)^2 := by
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => l) (continuous_id.intervalIntegrable l r)
      (continuous_const.intervalIntegrable l r),integral_id,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem radial_free_taylor (b l u : ℝ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000)) (hl : (3 : ℝ) ≤ l)
    (hu : u ≤ (10/3 : ℝ)) (hlu : l ≤ u) (hwidth : u-l ≤ (1/1000 : ℝ))
    (F G : ℝ → ℂ) (hFc : Continuous F) (hGc : Continuous G)
    (hF : ∀ r ∈ Icc l u, F r=1+∫ t in l..r, G t)
    (hG : ∀ r ∈ Icc l u, G r=∫ t in l..r, -radialFreeCoefficient t*G t-(b : ℂ)*F t)
    (hB : ∀ r ∈ Icc l u, ‖F r‖ ≤ 2 ∧ ‖G r‖ ≤ 2) :
    ∀ r ∈ Icc l u,
      ‖G r+(b : ℂ)*((r-l : ℝ) : ℂ)‖ ≤ (3/1000 : ℝ)*(r-l) ∧
      ‖F r-1+(b : ℂ)/2*((r-l : ℝ) : ℂ)^2‖ ≤ (3/2000 : ℝ)*(r-l)^2 := by
  have hs := radial_free_short_bounds b l u hb hl hu hlu hwidth F G hF hG hB
  have hRem := radialFreeForcing_remainder b l u hb hl hu hwidth F G hs
  have hfInt (r : ℝ) (hr : r ∈ Icc l u) :
      IntervalIntegrable (fun t => -radialFreeCoefficient t*G t-(b : ℂ)*F t) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc hr.1
      ((radialFreeField_continuousOn_curve b l u (by linarith) (fun t => (F t,G t))
        (hFc.prodMk hGc)).snd.mono (fun t ht => ⟨ht.1,ht.2.trans hr.2⟩))
  have hGe : ∀ r ∈ Icc l u, ‖G r+(b : ℂ)*((r-l : ℝ) : ℂ)‖ ≤ (3/1000 : ℝ)*(r-l) := by
    intro r hr
    have he : G r+(b : ℂ)*((r-l : ℝ) : ℂ)=
        ∫ t in l..r, (-radialFreeCoefficient t*G t-(b : ℂ)*F t)+(b : ℂ) := by
      rw [intervalIntegral.integral_add (hfInt r hr) (continuous_const.intervalIntegrable l r),
        intervalIntegral.integral_const,← hG r hr,Complex.real_smul]
      ring
    rw [he]
    exact radial_complex_integral_bound l r (3/1000) hr.1 _
      (fun t ht => hRem t ⟨ht.1,ht.2.trans hr.2⟩)
  intro r hr
  refine ⟨hGe r hr,?_⟩
  have he : F r-1+(b : ℂ)/2*((r-l : ℝ) : ℂ)^2=
      ∫ t in l..r, G t+(b : ℂ)*((t-l : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_add (f := G) (g := fun t : ℝ => (b : ℂ)*((t-l : ℝ) : ℂ)) (hGc.intervalIntegrable l r)
      ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))).intervalIntegrable l r),
      radial_integral_affine]
    linear_combination hF r hr
  rw [he]
  have hi : (∫ t in l..r, (3/1000 : ℝ)*(t-l))=(3/2000 : ℝ)*(r-l)^2 := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => l)
      (continuous_id.intervalIntegrable l r) (continuous_const.intervalIntegrable l r),
      integral_id,intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [← hi]
  exact intervalIntegral.norm_integral_le_of_norm_le hr.1
    (Eventually.of_forall (fun t ht => hGe t ⟨ht.1.le,ht.2.trans hr.2⟩))
    ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable l r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialBoundaryGap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The manuscript's boundary modulus gap follows from the quantitative free Taylor estimate. -/

open Set
namespace DefocusingNLS

theorem radial_free_boundary_gap (b h : ℝ) (z : ℂ)
    (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hh : h ∈ Icc (1/10000-1/100000000 : ℝ) (1/10000+1/100000000))
    (he : ‖z-1+(b : ℂ)/2*(h : ℂ)^2‖ ≤ (3/2000 : ℝ)*h^2) :
    1-(1/5 : ℝ)*(1/10000)^2 < ‖z‖ ∧
      ‖z‖ < 1-(3/20 : ℝ)*(1/10000)^2 := by
  have hh0 : 0 ≤ h := by linarith [hh.1]
  have hslo : (1/10000-1/100000000 : ℝ)^2 ≤ h^2 :=
    pow_le_pow_left₀ (by norm_num) hh.1 2
  have hshi : h^2 ≤ (1/10000+1/100000000 : ℝ)^2 :=
    pow_le_pow_left₀ hh0 hh.2 2
  have hb0 : 0 ≤ b := by linarith [hb.1]
  have hbhi : b/2*h^2 ≤ (335/2000 : ℝ)*h^2 :=
    mul_le_mul_of_nonneg_right (by linarith [hb.2]) (sq_nonneg h)
  have hblo : (334/2000 : ℝ)*h^2 ≤ b/2*h^2 :=
    mul_le_mul_of_nonneg_right (by linarith [hb.1]) (sq_nonneg h)
  have ht : 0 ≤ 1-b/2*h^2 := by nlinarith
  have heq : z-((1-b/2*h^2 : ℝ) : ℂ)=z-1+(b : ℂ)/2*(h : ℂ)^2 := by
    push_cast
    ring
  have hnorm : ‖((1-b/2*h^2 : ℝ) : ℂ)‖=1-b/2*h^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hup := norm_sub_norm_le z (((1-b/2*h^2 : ℝ) : ℂ))
  have hlo := norm_sub_norm_le (((1-b/2*h^2 : ℝ) : ℂ)) z
  rw [hnorm,heq] at hup
  rw [hnorm,norm_sub_rev,heq] at hlo
  constructor <;> nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPaperRadius
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact inner boundary radius fixed in the manuscript. -/

namespace DefocusingNLS

noncomputable def innerBoundaryRadius : ℝ :=
  2*Real.sqrt (ProfileCertificate.centerZ : ℝ)+1/10000

theorem innerBoundaryRadius_bounds : 1 ≤ innerBoundaryRadius ∧ innerBoundaryRadius^2 ≤ 11 := by
  have hz : (27/10 : ℝ) ≤ (ProfileCertificate.centerZ : ℝ) ∧
      (ProfileCertificate.centerZ : ℝ) ≤ (271/100 : ℝ) := by
    norm_num [ProfileCertificate.centerZ]
  have hz0 : 0 ≤ (ProfileCertificate.centerZ : ℝ) := le_trans (by norm_num) hz.1
  have hs := Real.sq_sqrt hz0
  have hsn := Real.sqrt_nonneg (ProfileCertificate.centerZ : ℝ)
  have hsl : (3/2 : ℝ) ≤ Real.sqrt (ProfileCertificate.centerZ : ℝ) := by nlinarith [hz.1]
  have hsu : Real.sqrt (ProfileCertificate.centerZ : ℝ) ≤ (33/20 : ℝ) := by nlinarith [hz.2]
  unfold innerBoundaryRadius
  constructor <;> nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialBoundaryGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! All certified parameter radii lie in the short shell used by the boundary-modulus estimate. -/

open Set
namespace DefocusingNLS

theorem radial_boundary_shell_geometry (Z : ℝ)
    (hZ : |Z-(ProfileCertificate.centerZ : ℝ)| ≤ (1/100000000 : ℝ)) :
    (3 : ℝ) ≤ 2*Real.sqrt Z ∧ innerBoundaryRadius ≤ (10/3 : ℝ) ∧
      innerBoundaryRadius-2*Real.sqrt Z ∈
        Icc (1/10000-1/100000000 : ℝ) (1/10000+1/100000000) := by
  have hz := abs_le.mp hZ
  have hc : (27/10 : ℝ) ≤ (ProfileCertificate.centerZ : ℝ) ∧
      (ProfileCertificate.centerZ : ℝ) ≤ (271/100 : ℝ) := by norm_num [ProfileCertificate.centerZ]
  have hZ0 : 0 ≤ Z := by linarith [hz.1,hc.1]
  have hC0 : 0 ≤ (ProfileCertificate.centerZ : ℝ) := by linarith [hc.1]
  have hsq := Real.sq_sqrt hZ0
  have hcq := Real.sq_sqrt hC0
  have hn := Real.sqrt_nonneg Z
  have hcn := Real.sqrt_nonneg (ProfileCertificate.centerZ : ℝ)
  have hZl : (3/2 : ℝ) ≤ Real.sqrt Z := by nlinarith [hz.1,hc.1]
  have hCl : (3/2 : ℝ) ≤ Real.sqrt (ProfileCertificate.centerZ : ℝ) := by nlinarith [hc.1]
  have hCu : Real.sqrt (ProfileCertificate.centerZ : ℝ) ≤ (33/20 : ℝ) := by nlinarith [hc.2]
  have hid : (Real.sqrt Z-Real.sqrt (ProfileCertificate.centerZ : ℝ))*
      (Real.sqrt Z+Real.sqrt (ProfileCertificate.centerZ : ℝ))=Z-(ProfileCertificate.centerZ : ℝ) := by
    nlinarith
  have hab : |Real.sqrt Z-Real.sqrt (ProfileCertificate.centerZ : ℝ)| *
      (Real.sqrt Z+Real.sqrt (ProfileCertificate.centerZ : ℝ)) ≤ (1/100000000 : ℝ) := by
    rw [← abs_of_nonneg (add_nonneg hn hcn),← abs_mul,hid]
    exact hZ
  have hs : |Real.sqrt Z-Real.sqrt (ProfileCertificate.centerZ : ℝ)| ≤ (1/300000000 : ℝ) := by
    nlinarith [abs_nonneg (Real.sqrt Z-Real.sqrt (ProfileCertificate.centerZ : ℝ))]
  have hsd := abs_le.mp hs
  unfold innerBoundaryRadius
  constructor
  · linarith
  constructor
  · linarith
  · constructor <;> linarith [hsd.1,hsd.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonsingular radial Green kernel in dimension twelve. -/

open MeasureTheory Set intervalIntegral
namespace DefocusingNLS

noncomputable def radialAverage (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, f (t*s)*s^11

/-- This is the regular form of
`∫ t in r..R, t⁻¹¹ * ∫ s in 0..t, s¹¹*f s`. -/
noncomputable def radialDirichletKernel (R : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in r..R, t*radialAverage f t

theorem radialAverage_norm_le (f : ℝ → ℝ) (R C t : ℝ)
    (ht : 0 ≤ t) (htR : t ≤ R) (hf : ∀ u ∈ Icc 0 R, ‖f u‖ ≤ C) :
    ‖radialAverage f t‖ ≤ C/12 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s : ℝ => f (t*s)*s^11) (g := fun s : ℝ => C*s^11)
    (by norm_num : (0 : ℝ) ≤ 1) (Filter.Eventually.of_forall fun s hs => ?_)
    ((continuous_const.mul (continuous_id.pow 11)).intervalIntegrable 0 1)
  · have hv : (∫ s in (0 : ℝ)..1, C*s^11)=C/12 := by
      rw [intervalIntegral.integral_const_mul,integral_pow]
      norm_num
      ring
    rw [hv] at h
    exact h
  · have hs0 : 0 ≤ s := hs.1.le
    have hts : t*s ∈ Icc 0 R :=
      ⟨mul_nonneg ht hs0,(mul_le_of_le_one_right ht hs.2).trans htR⟩
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs0 _)]
    exact mul_le_mul_of_nonneg_right (hf _ hts) (pow_nonneg hs0 _)

theorem radialDirichletKernel_norm_le (f : ℝ → ℝ) (R C r : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : ∀ u ∈ Icc 0 R, ‖f u‖ ≤ C) :
    ‖radialDirichletKernel R f r‖ ≤ C*(R^2-r^2)/24 := by
  have hbound : IntervalIntegrable (fun t : ℝ => (C/12)*t) volume r R :=
    (continuous_const.mul continuous_id).intervalIntegrable r R
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => t*radialAverage f t) (g := fun t : ℝ => (C/12)*t)
    hrR (Filter.Eventually.of_forall fun t ht => ?_) hbound
  · calc
      ‖radialDirichletKernel R f r‖ ≤ ∫ t in r..R, (C/12)*t := h
      _ = C*(R^2-r^2)/24 := by
        rw [intervalIntegral.integral_const_mul,integral_id]
        ring
  · have ht0 : 0 ≤ t := hr.trans ht.1.le
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht0]
    calc
      t*‖radialAverage f t‖ ≤ t*(C/12) :=
        mul_le_mul_of_nonneg_left (radialAverage_norm_le f R C t ht0 ht.2 hf) ht0
      _ = (C/12)*t := mul_comm _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Green kernel solves the twelve-dimensional Poisson equation. -/

open MeasureTheory Set Filter Topology intervalIntegral
namespace DefocusingNLS

theorem continuous_radialAverage (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (radialAverage f) := by
  have hc : Continuous (fun p : ℝ × ℝ => f (p.1*p.2)*p.2^11) :=
    (hf.comp (continuous_fst.mul continuous_snd)).mul (continuous_snd.pow 11)
  exact continuous_parametric_intervalIntegral_of_continuous' hc 0 1

theorem hasDerivAt_radialDirichletKernel (R : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (radialDirichletKernel R f) (-r*radialAverage f r) r := by
  have hc : Continuous (fun t : ℝ => t*radialAverage f t) :=
    continuous_id.mul (continuous_radialAverage f hf)
  convert! integral_hasDerivAt_left (hc.intervalIntegrable r R)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt using 1
  all_goals try with_reducible_and_instances rfl
  simp only [neg_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletLinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity and linearity of the radial Dirichlet inverse. -/

open MeasureTheory Set
namespace DefocusingNLS

theorem radialAverage_add (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    radialAverage (f+g) r=radialAverage f r+radialAverage g r := by
  unfold radialAverage
  simp only [Pi.add_apply,add_mul]
  apply intervalIntegral.integral_add
  · exact ((hf.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1
  · exact ((hg.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1

theorem radialAverage_smul (c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialAverage (c • f) r=c*radialAverage f r := by
  unfold radialAverage
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,intervalIntegral.integral_const_mul]

theorem radialDirichletKernel_add (R r : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    radialDirichletKernel R (f+g) r=
      radialDirichletKernel R f r+radialDirichletKernel R g r := by
  unfold radialDirichletKernel
  simp_rw [radialAverage_add f g hf hg,mul_add]
  apply intervalIntegral.integral_add
  · exact (continuous_id.mul (continuous_radialAverage f hf)).intervalIntegrable r R
  · exact (continuous_id.mul (continuous_radialAverage g hg)).intervalIntegrable r R

theorem radialDirichletKernel_smul (R r c : ℝ) (f : ℝ → ℝ) :
    radialDirichletKernel R (c • f) r=c*radialDirichletKernel R f r := by
  unfold radialDirichletKernel
  simp_rw [radialAverage_smul]
  have he : (fun t => t*(c*radialAverage f t)) = fun t => c*(t*radialAverage f t) := by
    funext t
    ring
  rw [he,intervalIntegral.integral_const_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGreenOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial Dirichlet inverse as a bounded positive operator. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

def radialClamp (R r : ℝ) : ℝ := max 0 (min R r)

theorem continuous_radialClamp (R : ℝ) : Continuous (radialClamp R) := by
  unfold radialClamp
  fun_prop

theorem radialClamp_mem (R r : ℝ) (hR : 0 ≤ R) : radialClamp R r ∈ Icc 0 R := by
  exact ⟨le_max_left _ _,max_le hR (min_le_left _ _)⟩

theorem radialClamp_eq (R r : ℝ) (hr : r ∈ Icc 0 R) : radialClamp R r=r := by
  simp only [radialClamp,min_eq_right hr.2,max_eq_right hr.1]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonsingular amplitude-to-velocity formula and its inner-ball potential bounds. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def radialVelocityRatio (c : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  c*radialAverage (fun t => (A t)^2) r/(A r)^2

noncomputable def radialAmplitudePotential (c b : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  b+r^2/16-r^2*(radialVelocityRatio c A r)^2/4

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual radial velocity obeys the amplitude-divergence equation. -/

namespace DefocusingNLS

noncomputable def radialVelocity (c : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  r*radialVelocityRatio c A r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration of the nonsingular radial phase velocity. -/

open MeasureTheory
namespace DefocusingNLS

noncomputable def radialPhase (c : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, (radialVelocity c A t-t/2)/2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVolterraWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A Bielecki estimate for the nonsingular radial initial-value integral. -/

open MeasureTheory Set
namespace DefocusingNLS

noncomputable def radialVolterra (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, t*radialAverage f t

theorem radialVolterra_eq_neg_kernel (f : ℝ → ℝ) (r : ℝ) :
    radialVolterra f r= -radialDirichletKernel 0 f r := by
  unfold radialVolterra radialDirichletKernel
  rw [intervalIntegral.integral_symm]

theorem hasDerivAt_radialVolterra (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) :
    HasDerivAt (radialVolterra f) (r*radialAverage f r) r := by
  have he : radialVolterra f=fun t => -radialDirichletKernel 0 f t :=
    funext (radialVolterra_eq_neg_kernel f)
  rw [he]
  convert! (hasDerivAt_radialDirichletKernel 0 f hf r).neg using 1
  all_goals try with_reducible_and_instances rfl
  simp

theorem radialVolterra_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    radialVolterra (f-g) r=radialVolterra f r-radialVolterra g r := by
  simp_rw [radialVolterra_eq_neg_kernel]
  rw [sub_eq_add_neg,radialDirichletKernel_add 0 r f (-g) hf hg.neg]
  have hn : (-g : ℝ → ℝ)=(-1 : ℝ) • g := by ext t; simp
  rw [hn,radialDirichletKernel_smul]
  ring

theorem radialVolterra_norm_le (f : ℝ → ℝ) (C r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, ‖f t‖ ≤ C) : ‖radialVolterra f r‖ ≤ C*r^2/24 := by
  simpa only [radialVolterra,radialDirichletKernel,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    sub_zero] using radialDirichletKernel_norm_le f r C 0 le_rfl hr hf

theorem radialAverage_exponential_bound (f : ℝ → ℝ) (C η r : ℝ)
    (hC : 0 ≤ C) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, ‖f t‖ ≤ C*Real.exp (η*t)) :
    ‖radialAverage f r‖ ≤ C*Real.exp (η*r)/12 := by
  apply radialAverage_norm_le f r _ r hr le_rfl
  intro t ht
  exact (hf t ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hη)) hC)

theorem integral_exp_scale (η r : ℝ) (hη : 0 < η) :
    (∫ t in (0 : ℝ)..r, Real.exp (η*t))=(Real.exp (η*r)-1)/η := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.exp)
    (a := (0 : ℝ)) (b := r) η
  rw [integral_exp] at h
  simp only [mul_zero,Real.exp_zero] at h
  apply (eq_div_iff hη.ne').2
  simpa only [mul_comm] using h

theorem radialVolterra_exponential_bound (f : ℝ → ℝ) (C η r : ℝ)
    (hC : 0 ≤ C) (hη : 0 < η) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, ‖f t‖ ≤ C*Real.exp (η*t)) :
    ‖radialVolterra f r‖ ≤ C*r/(12*η)*Real.exp (η*r) := by
  have hi : IntervalIntegrable (fun t : ℝ => (C*r/12)*Real.exp (η*t)) volume 0 r :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 r
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ => t*radialAverage f t)
    (g := fun t : ℝ => (C*r/12)*Real.exp (η*t)) hr
    (Filter.Eventually.of_forall fun t ht => ?_) hi
  · calc
      ‖radialVolterra f r‖ ≤ ∫ t in (0 : ℝ)..r, (C*r/12)*Real.exp (η*t) := h
      _ = (C*r/12)*((Real.exp (η*r)-1)/η) := by
        rw [intervalIntegral.integral_const_mul,integral_exp_scale η r hη]
      _ ≤ C*r/(12*η)*Real.exp (η*r) := by
        have hp : 0 ≤ C*r/(12*η) := by positivity
        have he : Real.exp (η*r)-1 ≤ Real.exp (η*r) := by linarith
        convert mul_le_mul_of_nonneg_left he hp using 1
        all_goals try with_reducible_and_instances rfl
        ring
  · have ht0 : 0 ≤ t := ht.1.le
    have ha := radialAverage_exponential_bound f C η t hC hη.le ht0
      (fun s hs => hf s ⟨hs.1,hs.2.trans ht.2⟩)
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht0]
    calc
      t*‖radialAverage f t‖ ≤ t*(C*Real.exp (η*t)/12) :=
        mul_le_mul_of_nonneg_left ha ht0
      _ ≤ r*(C*Real.exp (η*t)/12) :=
        mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = (C*r/12)*Real.exp (η*t) := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVolterraCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Locality and the radial differential equation of the Volterra integral. -/

open Set
namespace DefocusingNLS

theorem radialAverage_congr (f g : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hfg : EqOn f g (Icc 0 r)) : radialAverage f r=radialAverage g r := by
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
  dsimp only
  rw [hfg ⟨mul_nonneg hr hs.1,mul_le_of_le_one_right hr hs.2⟩]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialDifference
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative dependence of the actual inner potential on its amplitude. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialAmplitudePotential_congr (c b R : ℝ) (A B : ℝ → ℝ)
    (hAB : EqOn A B (Icc 0 R)) (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialAmplitudePotential c b A r=radialAmplitudePotential c b B r := by
  have hav := radialAverage_congr (fun t => (A t)^2) (fun t => (B t)^2) r hr.1 (by
    intro t ht
    change (A t)^2=(B t)^2
    rw [hAB ⟨ht.1,ht.2.trans hr.2⟩])
  simp only [radialAmplitudePotential,radialVelocityRatio,hav,hAB hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialClampedPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous positive extension defines the phase without altering the inner velocity. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def radialClampedAmplitude (R : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  A (radialClamp R r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInitialValueMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted Picard map for the radial amplitude initial-value problem. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialInitialForcing (R η : ℝ) (N : ℝ → ℝ → ℝ)
    (v : ℝ →ᵇ ℝ) (r : ℝ) : ℝ :=
  N (radialClamp R r) (Real.exp (η*radialClamp R r)*v (radialClamp R r))

noncomputable def radialInitialPicard (R η a₀ : ℝ) (N : ℝ → ℝ → ℝ)
    (v : ℝ →ᵇ ℝ) (r : ℝ) : ℝ :=
  Real.exp (-η*radialClamp R r)*(a₀+radialVolterra (radialInitialForcing R η N v) (radialClamp R r))

theorem continuous_radialInitialForcing (R η : ℝ) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N)) (v : ℝ →ᵇ ℝ) :
    Continuous (radialInitialForcing R η N v) := by
  unfold radialInitialForcing
  exact hN.comp ((continuous_radialClamp R).prodMk
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_radialClamp R))).mul
      (v.continuous.comp (continuous_radialClamp R))))

theorem radialInitialForcing_difference (R η L : ℝ) (hL : 0 ≤ L)
    (N : ℝ → ℝ → ℝ)
    (hN : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (u v : ℝ →ᵇ ℝ) (t : ℝ) (ht : t ∈ Icc 0 R) :
    ‖radialInitialForcing R η N u t-radialInitialForcing R η N v t‖ ≤
      (L*‖u-v‖)*Real.exp (η*t) := by
  simp only [radialInitialForcing,radialClamp_eq R t ht]
  calc
    _ ≤ L*‖Real.exp (η*t)*u t-Real.exp (η*t)*v t‖ := hN t ht _ _
    _ = (L*Real.exp (η*t))*‖u t-v t‖ := by
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      ring
    _ ≤ (L*Real.exp (η*t))*‖u-v‖ :=
      mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm t)
        (mul_nonneg hL (Real.exp_pos _).le)
    _ = _ := by ring

theorem continuous_radialInitialPicard (R η a₀ : ℝ) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N)) (v : ℝ →ᵇ ℝ) :
    Continuous (radialInitialPicard R η a₀ N v) := by
  have hf := continuous_radialInitialForcing R η N hN v
  have hV : Continuous (radialVolterra (radialInitialForcing R η N v)) :=
    (show Differentiable ℝ (radialVolterra (radialInitialForcing R η N v)) from
      fun r => (hasDerivAt_radialVolterra _ hf r).differentiableAt).continuous
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_radialClamp R))).mul
    (continuous_const.add (hV.comp (continuous_radialClamp R)))

theorem radialInitialPicard_bound (R η a₀ M : ℝ) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M) (v : ℝ →ᵇ ℝ) (r : ℝ) :
    ‖radialInitialPicard R η a₀ N v r‖ ≤ ‖a₀‖+M*R^2/24 := by
  let t := radialClamp R r
  obtain ⟨ht,htR⟩ := radialClamp_mem R r hR
  have hf : ∀ s ∈ Icc 0 t, ‖radialInitialForcing R η N v s‖ ≤ M := by
    intro s hs
    simp only [radialInitialForcing,radialClamp_eq R s ⟨hs.1,hs.2.trans htR⟩]
    exact hN s ⟨hs.1,hs.2.trans htR⟩ _
  have hV := radialVolterra_norm_le (radialInitialForcing R η N v) M t ht hf
  have he : Real.exp (-η*t) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith
  change ‖Real.exp (-η*t)*(a₀+radialVolterra _ t)‖ ≤ _
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ 1*‖a₀+radialVolterra _ t‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ ‖a₀‖+‖radialVolterra _ t‖ := by simpa only [one_mul] using norm_add_le a₀ _
    _ ≤ ‖a₀‖+M*t^2/24 := add_le_add_right hV _
    _ ≤ ‖a₀‖+M*R^2/24 := by gcongr

theorem radialInitialPicard_lipschitz (R η a₀ L : ℝ) (hR : 0 ≤ R)
    (hη : 0 < η) (hL : 0 ≤ L) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (u v : ℝ →ᵇ ℝ) (r : ℝ) :
    ‖radialInitialPicard R η a₀ N u r-radialInitialPicard R η a₀ N v r‖ ≤
      (L*R/(12*η))*‖u-v‖ := by
  let t := radialClamp R r
  obtain ⟨ht,htR⟩ := radialClamp_mem R r hR
  have hu := continuous_radialInitialForcing R η N hN u
  have hv := continuous_radialInitialForcing R η N hN v
  have hd := radialVolterra_exponential_bound
    (radialInitialForcing R η N u-radialInitialForcing R η N v)
    (L*‖u-v‖) η t (mul_nonneg hL (norm_nonneg _)) hη ht
    (fun s hs => radialInitialForcing_difference R η L hL N hLip u v s ⟨hs.1,hs.2.trans htR⟩)
  change ‖Real.exp (-η*t)*(a₀+radialVolterra _ t)-
    Real.exp (-η*t)*(a₀+radialVolterra _ t)‖ ≤ _
  rw [← mul_sub,add_sub_add_left_eq_sub,← radialVolterra_sub _ _ hu hv,norm_mul,
    Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (-η*t)*((L*‖u-v‖)*t/(12*η)*Real.exp (η*t)) :=
      mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    _ = (L*t/(12*η))*‖u-v‖ := by
      rw [show -η*t= -(η*t) by ring,Real.exp_neg]
      field_simp [hη.ne',ne_of_gt (Real.exp_pos (η*t))]
    _ ≤ (L*R/(12*η))*‖u-v‖ := by gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInitialValueExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence and uniqueness for the truncated radial amplitude shooting equation. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def boundedRadialInitialPicard (R η a₀ M : ℝ)
    (hR : 0 ≤ R) (hη : 0 ≤ η) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (v : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (radialInitialPicard R η a₀ N v)
    (continuous_radialInitialPicard R η a₀ N hN v) (‖a₀‖+M*R^2/24)
    (radialInitialPicard_bound R η a₀ M hR hη hM N hBound v)

theorem radialInitialPicard_contracting (R a₀ L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖) :
    ContractingWith ⟨1/12, by norm_num⟩
      (boundedRadialInitialPicard R (1+L*R) a₀ M hR
        (by positivity) hM N hN hBound) := by
  have hη : 0 < 1+L*R := by positivity
  have hc : L*R/(12*(1+L*R)) ≤ (1/12 : ℝ) := by
    apply (div_le_iff₀ (by positivity : 0 < 12*(1+L*R))).2
    linarith
  refine ⟨by change (1/12 : ℝ) < 1; norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  change ‖_‖ ≤ (1/12 : ℝ)*‖u-v‖
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro r
  exact (radialInitialPicard_lipschitz R (1+L*R) a₀ L hR hη hL N hN hLip u v r).trans
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTruncatedNonlinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded polynomial truncation used in the positive radial Dirichlet problem. -/

open Set
namespace DefocusingNLS

def radialAmplitudeClamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem radialAmplitudeClamp_eq (lo hi x : ℝ) (hx : x ∈ Icc lo hi) :
    radialAmplitudeClamp lo hi x=x := by
  simp only [radialAmplitudeClamp,min_eq_right hx.2,max_eq_right hx.1]

theorem radialAmplitudeClamp_lipschitz (lo hi : ℝ) :
    LipschitzWith 1 (radialAmplitudeClamp lo hi) :=
  (LipschitzWith.id.const_min hi).const_max lo

noncomputable def radialTruncatedNonlinearity (p : ℕ) (lo hi : ℝ)
    (V : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (radialAmplitudeClamp lo hi x)^p-V r*radialAmplitudeClamp lo hi x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorErrorField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The precise constant matrix and normalized nonlinear increment in the exterior error equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorMatrixBound (ν : ℂ) : ℝ :=
  1+‖2*ν+10‖+‖ν*(ν+10)‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial residuals for the exterior expansion in x = r⁻². -/

open Polynomial
namespace DefocusingNLS

noncomputable def radialPolynomialEuler (P : ℂ[X]) : ℂ[X] :=
  C (-2)* (X*P.derivative)

noncomputable def radialPolynomialPower (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  P^(n+1)*(Polynomial.mapRingHom (starRingEnd ℂ) P)^n

noncomputable def radialExteriorPolynomialResidual (ν : ℂ) (n : ℕ) (P : ℂ[X]) : ℂ[X] :=
  radialPolynomialEuler (radialPolynomialEuler P)+C (2*ν+10)*radialPolynomialEuler P+
    C (ν*(ν+10))*P-C Complex.I*P.derivative-radialPolynomialPower n P

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The triangular exterior coefficient construction and its exact residual order. -/

open Polynomial
namespace DefocusingNLS

noncomputable def radialExteriorExpansion (ν : ℂ) (n : ℕ) (m : ℂ) : ℕ → ℂ[X]
  | 0 => C m
  | j+1 => let P := radialExteriorExpansion ν n m j
    P+monomial (j+1) ((radialExteriorPolynomialResidual ν n P).coeff j /
      (Complex.I*(j+1 : ℕ)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansionEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite exterior expansion has the precise differential residual required by the tail equation. -/

open Polynomial
namespace DefocusingNLS

noncomputable def radialExteriorPolynomialFunction (P : ℂ[X]) (t : ℝ) : ℂ :=
  P.eval (Real.exp (-2*t) : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUnweight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the nonlinear exterior error equation. -/

namespace DefocusingNLS

noncomputable def radialExteriorUnweight (κ : ℝ) (v : ℝ → ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  Real.exp (-κ*t) • v t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorJetLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual exterior value/derivative jets on a fixed tail. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialPolynomialJet (P : ℂ[X]) (t : ℝ) : ℂ × ℂ :=
  (radialExteriorPolynomialFunction P t,radialExteriorPolynomialFunction (radialPolynomialEuler P) t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A precise outgoing class selected by the nonlinear asymptotic expansion. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialExteriorODEField (ν : ℂ) (n : ℕ) (t : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (z.2,-(2*ν+10+Complex.I*(Real.exp (2*t)/2 : ℝ))*z.2-
    ν*(ν+10)*z.1+oddPowerNonlinearity n z.1)

/-- A finite but sufficiently accurate outgoing expansion, including the velocity. -/
def HasRadialOutgoingExpansion (ν : ℂ) (n : ℕ) (m : ℂ) (Z : ℝ → ℂ × ℂ) : Prop :=
  ∃ j : ℕ, ∃ v : ℝ →ᵇ ℂ × ℂ, ∃ T : ℝ,
    radialExteriorMatrixBound ν+(2*(n : ℝ)+1)*‖m‖^(2*n) < 2*(j : ℝ) ∧
    ∀ t, T ≤ t → Z t=radialPolynomialJet (radialExteriorExpansion ν n m j) t+
      radialExteriorUnweight (2*(j : ℝ)) v t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCanonical
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical choice of the genuine outgoing solution on a prescribed exterior ray. -/

open Set Filter
namespace DefocusingNLS

def HasRadialExterior (ν : ℂ) (n : ℕ) (m : ℂ) (L : ℝ) : Prop :=
  ∃ Z : ℝ → ℂ × ℂ, Continuous Z ∧ HasRadialOutgoingExpansion ν n m Z ∧
    ∀ t, L ≤ t → (Z t).1 ≠ 0 ∧ HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t

noncomputable def radialExteriorCanonical (ν : ℂ) (n : ℕ) (m : ℂ) (L : ℝ) : ℝ → ℂ × ℂ := by
  classical
  exact if h : HasRadialExterior ν n m L then Classical.choose h else fun _ => 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual H solution in the logarithmic slow exterior coordinates. -/

namespace DefocusingNLS

noncomputable def radialFreeSlowArgument (t : ℝ) : ℂ :=
  -Complex.I*(Real.exp (2*t)/4 : ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeAnnulus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A genuine subunit annulus for the boundary-normalized free exterior. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialFreeBoundaryCoefficient (b h : ℝ) : ℂ :=
  (h : ℂ)/normalizedSlowSolution (-Complex.I*(b : ℂ)) 6
    (radialFreeSlowArgument (Real.log innerBoundaryRadius))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Boundary normalization for the physical profile, including its radial phase. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialFreePhysicalBoundaryCoefficient (b h : ℝ) : ℂ :=
  Complex.exp (-(2*Complex.I*(b : ℂ)*(Real.log innerBoundaryRadius : ℂ)))*
    radialFreeBoundaryCoefficient b h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeShootingData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuous boundary jet of the actual free inner IVP on the certified disk. -/

open Set Filter
namespace DefocusingNLS

abbrev RadialShootingDisk := Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ)

noncomputable def radialShootingB (w : RadialShootingDisk) : ℝ :=
  (ProfileCertificate.centerB : ℝ)+w.val.re

noncomputable def radialShootingZ (w : RadialShootingDisk) : ℝ :=
  (ProfileCertificate.centerZ : ℝ)+w.val.im

noncomputable def radialShootingR (w : RadialShootingDisk) : ℝ :=
  2*Real.sqrt (radialShootingZ w)

theorem radialShooting_geometry (w : RadialShootingDisk) :
    radialShootingB w ∈ Icc (334/1000 : ℝ) (335/1000) ∧
    (3 : ℝ) ≤ radialShootingR w ∧ innerBoundaryRadius ≤ (10/3 : ℝ) ∧
    radialShootingR w ≤ innerBoundaryRadius ∧
    innerBoundaryRadius-radialShootingR w ≤ (1/1000 : ℝ) ∧
    innerBoundaryRadius-radialShootingR w ∈
      Icc (1/10000-1/100000000 : ℝ) (1/10000+1/100000000) := by
  have hb := (ProfileCertificate.disk_coordinates w).1
  have hz := (ProfileCertificate.disk_coordinates w).2
  have hZ : |radialShootingZ w-(ProfileCertificate.centerZ : ℝ)| ≤ (1/100000000 : ℝ) := by
    simpa [radialShootingZ,ProfileCertificate.radius] using hz
  obtain ⟨hR,hu,hwidth⟩ := radial_boundary_shell_geometry (radialShootingZ w) hZ
  have hb' := abs_le.mp hb
  refine ⟨?_,hR,hu,?_,?_,hwidth⟩
  · dsimp [radialShootingB]
    norm_num [ProfileCertificate.centerB,ProfileCertificate.radius] at hb' ⊢
    constructor <;> linarith [hb'.1,hb'.2]
  · change 2*Real.sqrt (radialShootingZ w) ≤ innerBoundaryRadius
    linarith [hwidth.1]
  · change innerBoundaryRadius-2*Real.sqrt (radialShootingZ w) ≤ _
    linarith [hwidth.2]

theorem exists_radialFreeInnerJet (w : RadialShootingDisk) :
    ∃ J : ℝ → ℂ × ℂ, Continuous J ∧
      (∀ r ∈ Icc (radialShootingR w) innerBoundaryRadius,
        (J r).1=1+∫ t in (radialShootingR w)..r, (J t).2) ∧
      (∀ r ∈ Icc (radialShootingR w) innerBoundaryRadius,
        (J r).2=∫ t in (radialShootingR w)..r,
          -radialFreeCoefficient t*(J t).2-(radialShootingB w : ℂ)*(J t).1) ∧
      (∀ r, ‖(J r).1‖ ≤ 2 ∧ ‖(J r).2‖ ≤ 2) ∧
      1-(1/5 : ℝ)*(1/10000)^2 < ‖(J innerBoundaryRadius).1‖ ∧
      ‖(J innerBoundaryRadius).1‖ < 1-(3/20 : ℝ)*(1/10000)^2 := by
  obtain ⟨hb,hl,hu,hlu,hw,hshell⟩ := radialShooting_geometry w
  obtain ⟨F,G,hF,hG,hFI,hGI,hB⟩ := exists_radial_free_components
    (radialShootingB w) (radialShootingR w) innerBoundaryRadius hb hl hu hlu hw
  have he := (radial_free_taylor (radialShootingB w) (radialShootingR w) innerBoundaryRadius
    hb hl hu hlu hw F G hF hG hFI hGI (fun r _ => hB r)
    innerBoundaryRadius ⟨hlu,le_rfl⟩).2
  exact ⟨fun r => (F r,G r),hF.prodMk hG,hFI,hGI,hB,
    radial_free_boundary_gap _ _ _ hb hshell he⟩

noncomputable def radialFreeInnerJet (w : RadialShootingDisk) : ℝ → ℂ × ℂ :=
  Classical.choose (exists_radialFreeInnerJet w)

theorem radialFreeInnerJet_spec (w : RadialShootingDisk) :
    Continuous (radialFreeInnerJet w) ∧
      (∀ r ∈ Icc (radialShootingR w) innerBoundaryRadius,
        (radialFreeInnerJet w r).1=1+∫ t in (radialShootingR w)..r, (radialFreeInnerJet w t).2) ∧
      (∀ r ∈ Icc (radialShootingR w) innerBoundaryRadius,
        (radialFreeInnerJet w r).2=∫ t in (radialShootingR w)..r,
          -radialFreeCoefficient t*(radialFreeInnerJet w t).2-
            (radialShootingB w : ℂ)*(radialFreeInnerJet w t).1) ∧
      (∀ r, ‖(radialFreeInnerJet w r).1‖ ≤ 2 ∧ ‖(radialFreeInnerJet w r).2‖ ≤ 2) ∧
      1-(1/5 : ℝ)*(1/10000)^2 < ‖(radialFreeInnerJet w innerBoundaryRadius).1‖ ∧
      ‖(radialFreeInnerJet w innerBoundaryRadius).1‖ < 1-(3/20 : ℝ)*(1/10000)^2 :=
  Classical.choose_spec (exists_radialFreeInnerJet w)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact shooting data for simultaneous complex value and slope matching. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingValue (z : ProfileMatchingBall) : ℂ :=
  (radialFreeInnerJet (profileMatchingParameter z) innerBoundaryRadius).1+z.val.1/100

noncomputable def radialShootingQ (z : ProfileMatchingBall) : ℂ :=
  -Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)

noncomputable def radialShootingM (z : ProfileMatchingBall) : ℂ :=
  radialShootingValue z*radialFreePhysicalBoundaryCoefficient
    (radialShootingB (profileMatchingParameter z)) 1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing boundary family on the full compact matching ball. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialShootingNu (n : ℕ) (z : ProfileMatchingBall) : ℂ :=
  -2*radialShootingQ z-1/(n : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous dependence on the central amplitude for radial shooting. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialInitialPicard_initial_difference (R η a b M : ℝ) (hR : 0 ≤ R)
    (hη : 0 ≤ η) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M) (v : ℝ →ᵇ ℝ) :
    dist (boundedRadialInitialPicard R η a M hR hη hM N hN hBound v)
      (boundedRadialInitialPicard R η b M hR hη hM N hN hBound v) ≤ ‖a-b‖ := by
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro r
  obtain ⟨hr,-⟩ := radialClamp_mem R r hR
  have he : Real.exp (-η*radialClamp R r) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith
  change ‖Real.exp (-η*radialClamp R r)*(a+radialVolterra _ _)-
    Real.exp (-η*radialClamp R r)*(b+radialVolterra _ _)‖ ≤ _
  rw [← mul_sub,add_sub_add_right_eq_sub,norm_mul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) he

noncomputable def radialShootingState (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a : ℝ) : ℝ →ᵇ ℝ :=
  (radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip).fixedPoint
    (boundedRadialInitialPicard R (1+L*R) a M hR (by positivity) hM N hN hBound)

theorem radialShootingState_fixed (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a r : ℝ) :
    radialShootingState R L M hR hL hM N hN hBound hLip a r=
      radialInitialPicard R (1+L*R) a N
        (radialShootingState R L M hR hL hM N hN hBound hLip a) r := by
  exact congrArg (fun v : ℝ →ᵇ ℝ => v r)
    (radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip).fixedPoint_isFixedPt.symm

theorem radialShootingState_lipschitz (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖) :
    LipschitzWith ⟨12/11, by norm_num⟩
      (radialShootingState R L M hR hL hM N hN hBound hLip) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have hPa := radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip
  have h := hPa.dist_fixedPoint_fixedPoint_of_dist_le'
      (boundedRadialInitialPicard R (1+L*R) b M hR (by positivity) hM N hN hBound)
      (radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip).fixedPoint_isFixedPt
      (radialInitialPicard_contracting R b L M hR hL hM N hN hBound hLip).fixedPoint_isFixedPt
      (radialInitialPicard_initial_difference R (1+L*R) a b M hR (by positivity) hM N hN hBound)
  change dist _ _ ≤ (12/11 : ℝ)*dist a b
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  rw [dist_eq_norm]
  change (12/11 : ℝ)*‖a-b‖=‖a-b‖/(1-(1/12 : ℝ))
  norm_num
  ring

theorem continuous_radialShootingEndpoint (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖) :
    Continuous (fun a => Real.exp ((1+L*R)*R)*
      radialShootingState R L M hR hL hM N hN hBound hLip a R) := by
  exact continuous_const.mul
    ((BoundedContinuousFunction.lipschitz_eval_const R).continuous.comp
      (radialShootingState_lipschitz R L M hR hL hM N hN hBound hLip).continuous)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical family of actual radial solutions for the shooting argument. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

noncomputable def radialShootingAmplitude (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a r : ℝ) : ℝ :=
  a+radialVolterra (radialInitialForcing R (1+L*R) N
    (radialShootingState R L M hR hL hM N hN hBound hLip a)) r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerOutput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical scalar outputs and their contraction estimate for the actual inner potential. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

def RadialInnerOutputSpec (p : ℕ) (R lo c b : ℝ) (A H : ℝ → ℝ) : Prop :=
  Differentiable ℝ H ∧
  (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv H) r) ∧
  H R=lo ∧ HasDerivAt H 0 0 ∧
  (∀ r ∈ Icc 0 R, H r ∈ Icc lo 1 ∧ (H r)^(p-1) ≤ (1/2 : ℝ)) ∧
  (∀ r ∈ Ioo 0 R, -deriv (deriv H) r-11/r*deriv H r+(H r)^p=
    radialAmplitudePotential c b A r*H r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerFixedPoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A genuine fixed point of the coupled inner amplitude equation. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

/-- Only numerical parameter conditions; no analytic conclusion is part of the data. -/
structure RadialInnerData where
  p : ℕ
  R : ℝ
  lo : ℝ
  c : ℝ
  b : ℝ
  m : ℝ
  hp : 400 ≤ p
  hR : 1 ≤ R
  hR2 : R^2 ≤ 11
  hlo : 1-(1/10000 : ℝ)^2/5 ≤ lo
  hlo1 : lo ≤ 1
  hSmall : lo^(p-1) ≤ (3/10 : ℝ)
  hm : (999/1000 : ℝ) ≤ m
  hm1 : m ≤ 1
  hmp : m^(p-1)=(1/5 : ℝ)
  hc : c ∈ Icc (599/100 : ℝ) 6
  hb : b ∈ Icc (334/1000 : ℝ) (335/1000)

theorem RadialInnerData.lo_lower (P : RadialInnerData) : (999/1000 : ℝ) ≤ P.lo := by
  linarith [P.hlo]

noncomputable def radialInnerClampedInput (P : RadialInnerData) (A : ℝ →ᵇ ℝ) : ℝ → ℝ :=
  fun r => radialAmplitudeClamp P.lo 1 (A r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarLargePower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform large-power threshold for the prescribed-potential scalar inner problem. -/

open Set Filter Topology
namespace DefocusingNLS

theorem scalar_boundary_power_small (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p : ℕ, P ≤ p →
      ∀ lo : ℝ, 0 ≤ lo → lo ≤ q → lo^(p-1) ≤ (3/10 : ℝ) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have he : ∀ᶠ n : ℕ in atTop, q^n < (3/10 : ℝ) :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 3/10))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N+2,by omega,?_⟩
  intro p hp lo hlo hloq
  exact (pow_le_pow_left₀ hlo hloq (p-1)).trans (hN (p-1) (by omega)).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Numerical data for the actual inner profiles at every sufficiently large odd power. -/

open Set Filter
namespace DefocusingNLS

theorem exists_radialInnerShootingData :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w : RadialShootingDisk,
      ∃ P : RadialInnerData, P.p=2*n+1 ∧ P.R=innerBoundaryRadius ∧
        P.lo=‖(radialFreeInnerJet w innerBoundaryRadius).1‖ ∧
        P.c=6-1/(n : ℝ) ∧ P.b=radialShootingB w := by
  obtain ⟨P₁,_,hP₁⟩ := scalar_boundary_power_small (1-3*(1/10000 : ℝ)^2/20)
    (by norm_num) (by norm_num)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 999/1000) (by norm_num : (999/1000 : ℝ) < 1)
  obtain ⟨P₂,hP₂⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/5)))
  refine ⟨max 200 (max P₁ P₂),?_⟩
  intro n hn w
  have hn200 : 200 ≤ n := (le_max_left _ _).trans hn
  have hnP₁ : P₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnP₂ : P₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  let lo := ‖(radialFreeInnerJet w innerBoundaryRadius).1‖
  have hlo := (radialFreeInnerJet_spec w).2.2.2.2
  have hlo0 : 0 ≤ lo := norm_nonneg _
  have hsmall : lo^((2*n+1)-1) ≤ (3/10 : ℝ) :=
    hP₁ (2*n+1) (by omega) lo hlo0 (by dsimp [lo] <;> linarith [hlo.2])
  have hleft : (999/1000 : ℝ)^(2*n) ≤ (1/5 : ℝ) := (hP₂ (2*n) (by omega)).le
  have htarg : (1/5 : ℝ) ∈ Icc ((999/1000 : ℝ)^(2*n)) ((1 : ℝ)^(2*n)) :=
    ⟨hleft,by norm_num⟩
  obtain ⟨m,hm,hmp⟩ := intermediate_value_Icc (by norm_num : (999/1000 : ℝ) ≤ 1)
    (continuous_id.pow (2*n)).continuousOn htarg
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hinv : 1/(n : ℝ) ≤ (1/100 : ℝ) := (div_le_iff₀ hnpos).mpr (by
    have hh : (200 : ℝ) ≤ n := by exact_mod_cast hn200
    linarith)
  let c : ℝ := 6-1/(n : ℝ)
  refine ⟨({ p := 2*n+1
             R := innerBoundaryRadius
             lo := lo
             c := c
             b := radialShootingB w
             m := m
             hp := by omega
             hR := innerBoundaryRadius_bounds.1
             hR2 := innerBoundaryRadius_bounds.2
             hlo := by dsimp [lo]; linarith [hlo.1]
             hlo1 := by dsimp [lo]; linarith [hlo.2]
             hSmall := hsmall
             hm := hm.1
             hm1 := hm.2
             hmp := by simpa using hmp
             hc := ⟨by dsimp [c] <;> linarith,by
               dsimp [c]
               have := one_div_nonneg.mpr hnpos.le
               linarith⟩
             hb := (radialShooting_geometry w).1 } : RadialInnerData),rfl,rfl,rfl,rfl,rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivatives of the actual complex amplitude-phase reconstruction. -/

namespace DefocusingNLS

noncomputable def radialPolar (A φ : ℝ → ℝ) (r : ℝ) : ℂ :=
  (A r : ℂ)*Complex.exp (Complex.I*(φ r : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical nonlinear inner family and its continuous complex boundary map. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialInnerShootingThreshold : ℕ := Classical.choose exists_radialInnerShootingData

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical inner and outer boundary values and derivatives agree. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialPhysicalExterior (ν : ℂ) (Z : ℝ → ℂ × ℂ) (r : ℝ) : ℂ :=
  Complex.exp (ν*(Real.log r : ℂ))*(Z (Real.log r)).1

noncomputable def radialShootingExteriorProfile (n : ℕ) (z : ProfileMatchingBall) : ℝ → ℂ :=
  radialPhysicalExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
    (radialExteriorCanonical (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))

end DefocusingNLS

end OAI
end


