-- Prove2me | Definitions.hex_72.hex_bf.Def_OAIQ533NLS002
-- name    : OAIQ533NLS002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T04:54:15.23122+00:00
-- url     : https://prove2.me/theorems/72bf042a-b1f6-526c-9f49-f10081d167a7
-- title:
--   Definitions bundle OAIQ533NLS002 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 341 declarations of OpenAI's Lean: 155 definitions, 9 inductive types or structures, 5 instances and 172 theorems. The definitions and types are `OAI.DefocusingNLS.HasCartesianSymbol`, `OAI.DefocusingNLS.HasContractingCoordinateInverse`, `OAI.DefocusingNLS.HasFiniteContourGenerator`, `OAI.DefocusingNLS.HasLogJetBound`, `OAI.DefocusingNLS.HasPhysicalCoordinateFrame`, `OAI.DefocusingNLS.HasPhysicalDiagonalFrame`, `OAI.DefocusingNLS.HasRadialEnergyDecay`, `OAI.DefocusingNLS.HasSymmetryContourGenerator`, `OAI.DefocusingNLS.HasSymmetryRangeGenerator`, `OAI.DefocusingNLS.HasUniformLogJetBound`, `OAI.DefocusingNLS.HomogeneousSpectralExpr`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.differentiate`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.eval`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.pow`, `OAI.DefocusingNLS.HorizontalParameters`, `OAI.DefocusingNLS.IsHarmonicRadialEigenpair`, `OAI.DefocusingNLS.IsHarmonicRadialSourcePair`, `OAI.DefocusingNLS.IsRadialLogGaugeEigenpair`, `OAI.DefocusingNLS.IsRadialLogGaugeSourcePair`, `OAI.DefocusingNLS.PhysicalPositiveRadius`, `OAI.DefocusingNLS.PhysicalRealPolynomial`, `OAI.DefocusingNLS.PhysicalUnitSphere`, `OAI.DefocusingNLS.ProfileCertificate.CMatrix`, `OAI.DefocusingNLS.ProfileCertificate.CentralBounds`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage0`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage12`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage16`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage20`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage24`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage28`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage32`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage34`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage4`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage8`, `OAI.DefocusingNLS.ProfileCertificate.Dominates`, `OAI.DefocusingNLS.ProfileCertificate.Matrix2`, `OAI.DefocusingNLS.ProfileCertificate.Matrix2.add`, `OAI.DefocusingNLS.ProfileCertificate.Matrix2.map`, `OAI.DefocusingNLS.ProfileCertificate.Matrix2.mul`, `OAI.DefocusingNLS.ProfileCertificate.Matrix2.one` and 124 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_FreeRadialEquation`, `DefocusingNLS_Certificates_FreeRadialProfile`, `DefocusingNLS_Certificates_HorizontalContinuity`, `DefocusingNLS_Certificates_RationalComplexMatrix`, `DefocusingNLS_Certificates_RectangleRoucheInput`, `DefocusingNLS_Certificates_SeparatorArithmetic`, `DefocusingNLS_Linear_ContinuousYoung`, `DefocusingNLS_Linear_HomogeneousConjugation`, `DefocusingNLS_Linear_HomogeneousContourGenerator`, `DefocusingNLS_Linear_HomogeneousConvolutionWeights`, `DefocusingNLS_Linear_HomogeneousEnergyComponents`, `DefocusingNLS_Linear_HomogeneousFreeContinuity`, `DefocusingNLS_Linear_HomogeneousFreeFourier`, `DefocusingNLS_Linear_HomogeneousFreeGroup`, `DefocusingNLS_Linear_HomogeneousFreeOperator`, `DefocusingNLS_Linear_HomogeneousHarmonicEigenmode`, `DefocusingNLS_Linear_HomogeneousInvariantSemigroup`, `DefocusingNLS_Linear_HomogeneousLogJetBound`, `DefocusingNLS_Linear_HomogeneousOrderedDerivatives`, `DefocusingNLS_Linear_HomogeneousPhysicalDerivative`, `DefocusingNLS_Linear_HomogeneousPhysicalFrame`, `DefocusingNLS_Linear_HomogeneousPhysicalInjective`, `DefocusingNLS_Linear_HomogeneousPolarL2`, `DefocusingNLS_Linear_HomogeneousPolynomialLaplacian`, `DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier`, `DefocusingNLS_Linear_HomogeneousSchwartzConvolution`, `DefocusingNLS_Linear_HomogeneousSpectralGrowth`, `DefocusingNLS_Linear_HomogeneousSymmetryGenerator`, `DefocusingNLS_Linear_HomogeneousTranslation`, `DefocusingNLS_Linear_HomogeneousWeightedDuhamel`, `DefocusingNLS_Nonlinear_DiagonalRealCoordinates`, `DefocusingNLS_Nonlinear_FiniteInvariantInverse`, `DefocusingNLS_Nonlinear_FiniteSymmetryCoordinates`, `DefocusingNLS_Nonlinear_FiniteSymmetryDecomposition`, `DefocusingNLS_Nonlinear_PhysicalCoordinateFrame`, `DefocusingNLS_Nonlinear_PhysicalStartingData`, `DefocusingNLS_Nonlinear_StableGraphFrameBounds`, `DefocusingNLS_Nonlinear_StableGraphReconstruction`, `DefocusingNLS_Nonlinear_SymmetryRangeGenerator`, `DefocusingNLS_Profile_CartesianDirectionalCalculus`, `DefocusingNLS_Profile_CartesianTransportCalculus`, `DefocusingNLS_Profile_ProfileCentralEnclosures`, `DefocusingNLS_Profile_ProfileCertificateComparisons`, `DefocusingNLS_Profile_ProfileCertificateRecipe`, `DefocusingNLS_Profile_ProfileCertificateValues`, `DefocusingNLS_Profile_ProfileDenominatorGap`, `DefocusingNLS_Profile_ProfileJetError`, `DefocusingNLS_Profile_ProfileLinearMap`, `DefocusingNLS_Profile_ProfileMatrixMajorant`, `DefocusingNLS_Profile_ProfileMatrixProduct`, `DefocusingNLS_Profile_ProfileNormalizedBounds`, `DefocusingNLS_Profile_ProfileQuotientAlgebra`, `DefocusingNLS_Profile_ProfileStateInterpretation`, `DefocusingNLS_Profile_ProfileTaylorStep`, `DefocusingNLS_Profile_RadialCoreBarrier`, `DefocusingNLS_Profile_RadialInnerOutput`, `DefocusingNLS_Profile_RadialJordanChannels`, `DefocusingNLS_Profile_RadialLinearComparison`, `DefocusingNLS_Profile_RadialLinearOperator`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialMatchedGaugeEquation`, `DefocusingNLS_Profile_RadialMatchedSourceGauge`, `DefocusingNLS_Profile_RadialMinimumPrinciple`, `DefocusingNLS_Profile_RadialODEGrowthBound`, `DefocusingNLS_Profile_RadialODEGrowthExpression`, `DefocusingNLS_Profile_RadialOutgoingBoundary`, `DefocusingNLS_Profile_RadialPotentialDifference`, `DefocusingNLS_Profile_RadialPowerSlope`, `DefocusingNLS_Profile_RadialPressureMeasure`, `DefocusingNLS_Profile_RadialScalarComparison`, `DefocusingNLS_Profile_RadialScalarCore`, `DefocusingNLS_Profile_RadialScalarDifference`, `DefocusingNLS_Profile_RadialSmallInverse`, `DefocusingNLS_Profile_RadialSmoothBarrier`, `DefocusingNLS_Profile_RadialSmoothBarrierRegular`, `DefocusingNLS_Profile_RadialSmoothRamp`, `DefocusingNLS_Profile_RadialSmoothRampBounds`, `DefocusingNLS_Profile_RadialSpectralMode`, `DefocusingNLS_Profile_RadialSpliceDerivative`, `DefocusingNLS_Profile_RadialSymbolProducts`, `DefocusingNLS_Profile_RadialTruncatedNonlinearity`, `DefocusingNLS_Spectrum_SpectralAngularMeasure`, `DefocusingNLS_Spectrum_SpectralCircularExistence`, `DefocusingNLS_Spectrum_SpectralCircularField`, `DefocusingNLS_Spectrum_SpectralCoerciveInverse`, `DefocusingNLS_Spectrum_SpectralCoercivePenalty`, `DefocusingNLS_Spectrum_SpectralComplexLinear`, `DefocusingNLS_Spectrum_SpectralHarmonicEnergy`, `DefocusingNLS_Spectrum_SpectralHarmonicForm`, `DefocusingNLS_Spectrum_SpectralHarmonicObservation`, `DefocusingNLS_Spectrum_SpectralHarmonicPenalty`, `DefocusingNLS_Spectrum_SpectralHarmonicPhase`, `DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier`, `DefocusingNLS_Spectrum_SpectralL2Multiplier`, `DefocusingNLS_Spectrum_SpectralPenaltyFamily`, `DefocusingNLS_Spectrum_SpectralPolynomialEquation`, `DefocusingNLS_Spectrum_SpectralPolynomialExpansion`, `DefocusingNLS_Spectrum_SpectralRadialCoreSpace`, `DefocusingNLS_Spectrum_SpectralRadialEnergySpace`, `DefocusingNLS_Spectrum_SpectralRadialObservation`, `DefocusingNLS_Spectrum_SpectralRadialTraceKernel`, `DefocusingNLS_Spectrum_SpectralRemoteSymbol`.
--
--   **Imports.** It imports no bundle or statement, only Mathlib.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLS005`, `OAIQ533NLS006` and `OAIQ533NLS007`; the statement `OAI.DefocusingNLS.spectralRemote_uniform_robin`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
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
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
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
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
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
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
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
import Mathlib.Analysis.Normed.Group.InfiniteSum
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.UnionLift
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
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
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

section
-- module Solutions.OAIQ533NLS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem ite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a b : α} (h : ¬c) :
    (if c then a else b) = b := if_neg h
/-- Mathlib d13f23b's `Complex.hasTemperateGrowth_exp_mul_I`; ours has no such lemma (LipschitzHilbert, oaiq-090). -/
theorem hasTemperateGrowth_exp_mul_I : (fun x : ℝ => Complex.exp (x * Complex.I)).HasTemperateGrowth := by
  have hit : ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => Complex.exp (Complex.I * (x:ℂ)))
      = fun x : ℝ => Complex.I ^ n * Complex.exp (Complex.I * (x:ℂ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x:ℂ)))
          (Complex.exp (Complex.I * (x:ℂ)) * Complex.I) x := by
        have := ((hasDerivAt_id x).ofReal_comp.const_mul Complex.I).cexp
        simpa using this
      have h2 := h1.const_mul (Complex.I ^ n)
      rw [h2.deriv]
      ring
  refine ⟨?_, fun n => ⟨0, 1, fun x => ?_⟩⟩
  · exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  · have h : (fun x : ℝ => Complex.exp (x * Complex.I)) = fun x : ℝ => Complex.exp (Complex.I * (x:ℂ)) := by
      funext x; rw [mul_comm]
    rw [h, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hit]
    simp [norm_pow, Complex.norm_exp]
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_SeparatorArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer arithmetic for the low-angular separators

The polynomial recurrence and integer sign inequalities in Appendix
`cert:winding` use Gaussian integer coefficients in ascending order.
-/

namespace DefocusingNLS
namespace SeparatorArithmetic

def addCoefficients : List GaussianInt → List GaussianInt → List GaussianInt
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addCoefficients xs ys

end SeparatorArithmetic
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RationalComplexMatrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact complex rational arithmetic for the finite profile certificate. -/

namespace DefocusingNLS.ProfileCertificate

abbrev RationalComplex := QuadraticAlgebra ℚ (-1) 0

namespace RationalComplex

def normSq (z : RationalComplex) : ℚ := z.re ^ 2 + z.im ^ 2

def absOne (z : RationalComplex) : ℚ := |z.re| + |z.im|

def quotient (z w : RationalComplex) : RationalComplex :=
  ⟨(z.re * w.re + z.im * w.im) / normSq w,
    (z.im * w.re - z.re * w.im) / normSq w⟩

noncomputable def toComplex : RationalComplex →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by apply Complex.ext <;> simp
  map_mul' z w := by apply Complex.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

@[simp] theorem toComplex_re (z : RationalComplex) : (toComplex z).re = z.re := rfl
@[simp] theorem toComplex_im (z : RationalComplex) : (toComplex z).im = z.im := rfl

@[simp] theorem normSq_toComplex (z : RationalComplex) :
    Complex.normSq (toComplex z) = (normSq z : ℝ) := by
  simp [Complex.normSq_apply, normSq, pow_two]

theorem norm_toComplex_le_absOne (z : RationalComplex) :
    ‖toComplex z‖ ≤ (absOne z : ℝ) := by
  have h := Complex.norm_le_abs_re_add_abs_im (toComplex z)
  simpa [absOne] using h

@[simp] theorem toComplex_quotient (z w : RationalComplex) :
    toComplex (quotient z w) = toComplex z / toComplex w := by
  apply Complex.ext <;> simp [quotient, Complex.div_re, Complex.div_im, normSq, Complex.normSq_apply, pow_two, add_div, sub_div]

end RationalComplex

/-- A computational four-entry matrix, avoiding dependent finite-index evaluation. -/
@[ext] structure Matrix2 (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  deriving DecidableEq

namespace Matrix2

variable {R S : Type*}

def zero [Zero R] : Matrix2 R := ⟨0, 0, 0, 0⟩
def one [Zero R] [One R] : Matrix2 R := ⟨1, 0, 0, 1⟩
def add [Add R] (x y : Matrix2 R) : Matrix2 R :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mul [Add R] [Mul R] (x y : Matrix2 R) : Matrix2 R :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d,
   x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def scale [Mul R] (r : R) (x : Matrix2 R) : Matrix2 R :=
  ⟨r*x.a, r*x.b, r*x.c, r*x.d⟩
def map (f : R → S) (x : Matrix2 R) : Matrix2 S :=
  ⟨f x.a, f x.b, f x.c, f x.d⟩
def toMatrix (x : Matrix2 R) : Matrix (Fin 2) (Fin 2) R :=
  !![x.a, x.b; x.c, x.d]

@[simp] theorem toMatrix_zero [Zero R] : toMatrix (zero : Matrix2 R) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem toMatrix_one [Zero R] [One R] : toMatrix (one : Matrix2 R) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem toMatrix_add [Add R] (x y : Matrix2 R) :
    toMatrix (add x y) = toMatrix x + toMatrix y := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem toMatrix_mul [Semiring R] (x y : Matrix2 R) :
    toMatrix (mul x y) = toMatrix x * toMatrix y := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toMatrix, mul, Matrix.mul_apply, Fin.sum_univ_two]
@[simp] theorem toMatrix_scale [Mul R] (r : R) (x : Matrix2 R) :
    toMatrix (scale r x) = r • toMatrix x := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp] theorem toMatrix_map (f : R → S) (x : Matrix2 R) :
    toMatrix (map f x) = (toMatrix x).map f := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end Matrix2

end DefocusingNLS.ProfileCertificate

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

abbrev QMatrix := Matrix2 RationalComplex
abbrev RMatrix := Matrix2 ℚ

def parameterB : QMatrix := ⟨⟨0,-1⟩,0,⟨0,-1⟩,⟨0,-1⟩⟩
def parameterZ : QMatrix := ⟨⟨0,-1⟩,⟨0,-1⟩,0,0⟩
def majorant : RMatrix :=
  Matrix2.add (Matrix2.map RationalComplex.absOne parameterB)
    (Matrix2.map RationalComplex.absOne parameterZ)

structure State where
  value : QMatrix
  derivB : QMatrix
  derivZ : QMatrix
  error : RMatrix
  deriving DecidableEq

def initial : State := ⟨Matrix2.one, Matrix2.zero, Matrix2.zero, Matrix2.zero⟩

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateValues
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact intermediate rational values for Appendix `cert:profile`.
Every recurrence transition is proved by kernel reduction. -/

namespace DefocusingNLS.ProfileCertificate

namespace Computed

def stage0 : State := initial

def stage4 : State :=
  ⟨⟨⟨(473389420852990707572186868228319438689556581787110448672331 / 1391280000000000000000000000000000000000000000000000000000000), (-198945475349241026349725618423338174880102869 / 347820000000000000000000000000000000000000000)⟩, ⟨(-441582866941409870531620824937178850545486283864520617543779 / 6956400000000000000000000000000000000000000000000000000000000), (-5426960103024316165938611734703791888798785749 / 23188000000000000000000000000000000000000000000)⟩, ⟨(3169782311878258141059438968639710402297456373369641752718669 / 1159400000000000000000000000000000000000000000000000000000000), (-800608655957435165075463877997182759885899849 / 1054000000000000000000000000000000000000000000)⟩, ⟨(972842845388836007879461141977205173998878198800012143484239 / 1159400000000000000000000000000000000000000000000000000000000), (-2521074013990028302536379271597301784152012991 / 5797000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-8480554333646519489248190005101608001801416791 / 139128000000000000000000000000000000000000000000), (-888109323670835572732184546177 / 14880000000000000000000000000000)⟩, ⟨(-1698890840959916742338477076003840540220564043 / 69564000000000000000000000000000000000000000000), (3046487860483509309306891580669 / 695640000000000000000000000000000)⟩, ⟨(-3563405351001194225766137576057663933387802767 / 46376000000000000000000000000000000000000000000), (-1033600914412567082966625349760339 / 2782560000000000000000000000000000)⟩, ⟨(-109324909410330167355840651874435034933823431 / 2529600000000000000000000000000000000000000000), (-304135182570127222288273134192733 / 2782560000000000000000000000000000)⟩⟩,
  ⟨⟨(-4677278459610142289136650683318649950491206273 / 69564000000000000000000000000000000000000000000), (-92672902469844071045916831500589 / 463760000000000000000000000000000)⟩, ⟨(-190618357901348654040067231783614693781841987 / 4347750000000000000000000000000000000000000000), (-310756104777524771758736594949 / 3710080000000000000000000000000)⟩, ⟨(-782498052664642686452446660130663612801820423 / 23188000000000000000000000000000000000000000000), (-108364622927518301865524842322771 / 463760000000000000000000000000000)⟩, ⟨(-19918634007967368381672849191191557526685317 / 748000000000000000000000000000000000000000000), (-6165876735406141363227127646669 / 42160000000000000000000000000000)⟩⟩,
  ⟨(62896937679620465573448570917263 / 1391280000000000000000000000000000), (124065067854642798027976046219 / 5610000000000000000000000000000), (146308627690004873387965277270821 / 2782560000000000000000000000000000), (2255526301392935884909707274057 / 81840000000000000000000000000000)⟩⟩

def stage8 : State :=
  ⟨⟨⟨(-19183182109167059028153871103976209245897701785040553712618576418784797308325928042083077948467753760162710101687144321881 / 28596021300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-141140608647260434668577809928917967347467790238711645042885124510409542448039116086793243996380049420848177 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-9620061580367327930488936173686715316909442375047654763422119772296265869162013669787350610814879074691556598647166389331 / 28596021300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-140873859225544709302290692288343668102881174887352537030061446016972346884421942371003301769295043948409 / 706074600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(418850044548804336415501124027308674694714815693054471165460546299030547571422575934677275955850985498710639426952698099 / 185688450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-131840797987759622391185858488994612650044958022946337223469354097647618937820817272414238178072299258588833 / 35745026625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(21664448810679976317235747345658271275317334971748361583410119569400526671477740510748573739814168763525643313066813783 / 190640142000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-186858159417180029080806613432467772127667362295851754108798468357068156644272237368737707894205187182487123 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-31861017031315643610688542078351262352452847068283523663272448784322590378892381063491246229612851600042787 / 114384085200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (308687211900335695252224095930946457502135288790473195807037512143292837951422760916123303421 / 2287681704000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1139079464362801452147793966874326878209775181347632228922786108183898488179931942371003301769295043948409 / 19064014200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (536027232394205861173053572784865314417172308427882185387430261949500281713903321518406141 / 7060746000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-78125292492416664691454742549145214430038200112552382006044356569662090407366957656796203946227206454047819 / 81702918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-242522208908998223527785759840708553996984886525228522536478656654757324350586343963965729641 / 326811672000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-38321590398979937665364971999108384253046283119452950578389941058841349673614349409265226418997081336352333 / 114384085200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-151556340006502770948494852907428553589977126746235624873104819928785580553172509178530696333 / 2287681704000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-161480006239858270570763608118163724754062259203493349408545349332400757135692914728757414692913675794637167 / 285960213000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1203516872447373928029126443531668828367614538053529065270769320857107131819264844410544312749 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-32444798450018820830905114775575655882605294126775857460865299931991137241842735462568816293473070105592061 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (233918706278213991533733776598711126334933656208122223292673520324153553585553447501729829 / 42364476000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-7408957354066064543488415886119370782607403824964421564519882519427157071575806093162724357811092921857409 / 8665461000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-6348322884931932448708662311208771853978691210283829769473667700270208945957007100132837290279 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-2733884644335666217055492173226883358273478927247102177609575146514747718891049306747106269021500790743401 / 6354671400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-2171121187196341565561547351917425734301659978697049784325342667324174679171488988081281224331 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(566377511226608322590788655581111570939234590556101389296058267590569060364922035583195729779 / 1143840852000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62751803148721883837745463911114657466688108951100501583656818847142411930966332911603854607 / 317733570000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3665126292590030638454098321814836766532331612765827065586676277803626657385116117897938963729 / 3812802840000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (154605938264545326722169208504872674322375535688897628790295031710117514454139625726382938437 / 381280284000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage12 : State :=
  ⟨⟨⟨(-42484418223416255090294860159839434217681137411147716312471732235809512494183990402665627678913946927278841115836317485658922521472085323038060657729070753982479414746019975803198563 / 21375525921750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6966997465219026101914172225404643101494298088816653869307271511738149247743713279089664768368400551956928660781257094744236196245764784438273584421680313987872372141 / 160316444413125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-7075253213814904339133152906026649939148685813472099912875620199188920014208595210165079558882757728771582220780871264010984956495700688717486285388169235874300369414096547286479271 / 12825315553050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (677541494117065040402758303939425264248802606881536520035026646869145249128849950310550440261464894561861124564384505346259300116212482879382447464874124518738226423 / 2331875555100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-40848842254399201394886159914550133814115754309853422240584998770949126287241600031935816435609894674823676393529068836371157802722904422343935580187465751854179895292369067807833 / 14947920225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-24143893048040500409616694051930849689933723983800037947917757598433170800231613395017235226191435115256354946113647309278166803852026314787794353323936135077563760491 / 4164063491250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4652591904293269723259190407655048462683336631215670981447554968182239763847309125684412167278066491631471595126946971242613569489333191821476289658231236707997108962162599589872697 / 2914844443875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-9027730972903265681630548049301994620757044022036650826206827204110763273671567943025452016110742521584584392675038413227087062029073159294801014487775616489493455653 / 7287111109687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-43731757336431408185744825002197502401620881745305894821601963537355667398314552098845004729256452267867284125500737971916641463234094121094789625125295316699612297901 / 427510518435000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (21556879454232536650722244932181267255211950724814519304035382660168802456633257254270626402167081451947867968733833598048081412617728322361904828617826781 / 25650631106100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(55398841126128541594939071126371123569210940742593729498994090440709799276998920476778483382793594974081836443891969113861764676146160767923206922113615369706120490653 / 641265777652500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6831862255240670062659496718458134309844747873686343796705698584083994387691752425998001243647460578448163509403958274222353957452587136782556105534397 / 28500701229000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-3467256881291405367491312508451969548979772785840223154388754864186296411604482984207319935738104124232400181702925224895033450969371801666381010010560069533580629476461 / 1282531555305000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3281579810811850298428779094995859688389116441335818247338379921864921872765614651559845114707396077730514244619936680794647722846013589480586972333114267 / 3664375872300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-771965697931090163972418670416464053721221830842597777095489225647108348138820522929497212687661414738387680672330858275801152502745661547130782719603116689511077875009 / 1282531555305000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (15854573535930956870659860391596157482350327154837544983877101194975703922044426615476320754061154777869393402172544080075700842859641142370335978856625019 / 25650631106100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-3249879480001982534452540793570599828198532088347963940624108756616652008428062949234249987841104542760667244189723946128997058814325200500063800559834050096404915173 / 2955141832500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (9211214684455638121411547624571102167298792399370900782032601416915478568406673864261854831836507500508269722069430808113728738822559603970963965825683 / 9327502220400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-12390161460726012745507222936898840098345282389106488797450066677185989635524621361553213158766242561320345380825553525603405606623971958060329675650744311474775848491 / 53438814804375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4516029613107629550359930073087442117657060966883449057382694308820249652616997969456959012809037285379870209450064186899714000009425611283567439268103 / 9327502220400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-73715092799361505290563519831538740436514800581821587699385042513583643489025775996400975207321538572508688718751960734399375973310210064744549328501066801393656467981 / 19432296292500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1362317944572998663384497311834564156280204427857950700694941930937397250243941615622238826514413492470930526144513718009277052913960587133091518549891 / 3587500854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4620902872114092473137672543285862579516353010541102921769866867946630527010585263250475932018729047583647919985500148930310001173437899532967318789706187878195488827 / 3429228757500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (14056998408111109022335559726602202298961626174761240800113555768752867165055600348366617696601523610041008537518196527214904665003389285047367765348573 / 46637511102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(515690778751742816774697244736674736127071069669067327621965312905780892043383361242957743183579824371754721175918761818537639212233825942912833821179693 / 213755259217500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12236893499581549749540093062357068182149223065373156438633936004771674651590697999757182163712976475989800594582169143642624484818362083651412742507897 / 13940560383750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (13546558837111894241263046248883614419817204444360313570499723978081330889118963015579157735739699383319303885063302655883464041354514078730211548654055589 / 2331875555100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (898215070246969769292802072238376068751588569140560658864015170398213972485310928084069535688021473730479052357926190283841680791533844261028108087434513 / 413719856550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage16 : State :=
  ⟨⟨⟨(-2707619760753738454307902183909268677156195658964499964710960735334808143359959856326587173753169270089487622007267941934579009261781892127920633774803571612382216891124950406155012786815395731168756218309912234150084297683369919796704348979 / 2010368212940587500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1040020918002184614014192814072990027710003086092421349284075397411041969596452943542388920039660777793041131705300389439223125241000199965518521904604528861750493271267562177518441221169193371843791839617903425370612746466456301 / 351814437264602812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(165801568608801284577758256068806210283168045235807469771315721118793243384878860459457994971415977856123913707946770788140221897689622986350580256946863936809257563243886212843515037619727733136001779742356188949082481939804627313352110333 / 4138993379583562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2085320544774925786622606194471052847078514233851275664386170854484842792730824414850335057177693424397781161468322343958190691656621533963522917723164921089416357866445658549699177393655215819848561689814373160505757330394399 / 2039503984142625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-5379570885566818917498352445778788943919163797509479920681273321568691847094278560399292033787222061626216773106741759813546156146409835404392286804245874902631955892189999287549738746085157038558664082096838218691266325275819378174787588151 / 558435614705718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-8072387735802273469179792924466376054077677536324568976838834758889519153505196545146569673305272862498070506370761949098881058998846757523037565961347467096887032785615533656361038018749586874846345305851135865823657659746893 / 19545246514700156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-984464652511578340957437775249117925618109792946661470728851829644424138009373065108385409592436628264081079709406417254757326990908516023360415662211317068278428049712466374314138222240153360721953073843097052773042184908558716450563828737 / 355368118449093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1250530996393692989968027919055355105616079287223796187221176026630293134887785431017191647581065054889101536531148663796462564257645198591347944137132759879403661247449800388330843137447815855126892722878366300035833695718261 / 1002320334087187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(265627265201626917920765880734316261663795466852007827558191914731399074388067134459802226708459278173900498083617492713748559872738961936326072510911361043187236281533536782154039115524929129410964025621654003544641869692334297 / 156361972117601250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (108885705064951501930333955616649199373978108097789681033743550802721026396525480960601498018181133090565671519216792606115485107031980459422478699728006327278145143511901833628723514380327552029062180248549921117 / 98754929758485000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(357294473756576956593056303531900999273169179426038025663661526281183597025750138124291949271087448129685742401414547082414099671456399623117675890360852214907835303119267881016960805631656819511697428269313248895132806548079 / 579118415250375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3968840893684899367218595569441309660510055651639586124461051659165732790829196842958770481352880336534803302457629492477167715296987043128484183070910511090777079639497877084932203922136421727088240377480710571 / 61185119524278750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-490084360120248810464344772410312791418262061632202168734457198694947086850565224364379193877656088496070134124406390402819193057120779430480183379404363991751736062837079092623203283568844369274351682713507924849242310028248559 / 469085916352803750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4933176489328475289493597644381727946300279422642456437958903240327713703654526089790013575654007650849225871413655910148019021398880551419994613075560107470713278984323116089434720247933359152639618002253787898247 / 804147285176235000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(114154324414697151884190946167172449088472269868531499890237132654265956838154820502666220399406217239681324545540134349535591074553537297448753992474740697567939963593397016183031984241668461401848239985779262440943443902739529 / 201036821294058750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2052452000525635597418401262290246618923530889495891132764626031329052217012268885429551277412136590317520973738324676332768881613767453421305167555110813074056779714348574052648660948239537772218087465435278797039 / 1125806199246729000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(733915627174850832515290104963903546304589125892782306822084673294059795157154331747589681803195318045240853431151670849250745407436707427739837675815568390391637368623441685609234683515281384228214083113590564338512474286565749 / 703628874529205625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1496005112810105512283356304032613101219439792495790606853157888517859755542570609901748137980537433785644654432478492659236260612543683899553572331242450557689328413614057327032430005391060487509571420173104119 / 465593961640500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(272626141085609069441063559227066726967387726484788497653028397301774677077899436373921214798237071496280288988165378841637768958284724126986206252170813958167484813472647213417260425718308363374982473272519233089261205551836377 / 351814437264602812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (632965700892176319101315366287332060341404061799065255958966627551701924532538537360902586112029208236973046188340146336173846537309619263809996424568770510332873786617653816138241999503580679176381157180190847 / 715615433032500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4704394415982362091023585528140628884733900885659502255762279790286752394767094712620727373486322348129539447737265536776306187063459561114935621568398464557382913218748359362689064563909888407610186184421882058102040925900013 / 919776306574125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (421316563904520898581084499847608766711035784168587436581419455603598094387632057244041251527445637974459405365566518954365465117185593867671934864831249611004077396267783609155571788656353972496233922010745026413 / 62544788847040500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-12604418761955453392422966683492617183103796806830461669800369612567138609640301810065031693679037446583894881156404569656132347426273086454838935380099125473947690026080502995635941565664257651932831965143286707555776373713489 / 15636197211760125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (295480970636049706736504545410113261173345774051233396336694343563580118782171117808213681484550946525161183586077729808059022821358086263700881169847753852402661493165217456481227911960075881810032178475400940559 / 104241314745067500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(1575895865659289765883939253258524114307628688832425409914465656903982218503851203940436711695496169864077543957743297389068578361379091358336941480098358706040227753630187364934869174048781218676745127614211957761 / 161753764259587500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (786645301185692209022066502308792271167588035798591414166564577817085151812594840592010817579735760208810191178193366095088118345694979084918317879652626623529564733494984555676180514797663524815838404472202736481 / 226977056299743750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (17763730459860019262276333196128080492374185779647234328156536705061972482076521420919793252874203348499986211185990718265279315079554541789750786838832607189390841542334656343840287088109518346391358828279098038457 / 721670640542775000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (850014007685852101222383936413398641255998673717517290310667288889343307722267735198696213469911262310981686638760909220826991758320878736139931892419325465294591414442610162921661307091131445298543642135066767527 / 95731819663837500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage20 : State :=
  ⟨⟨⟨(11625499508978271248454596670654453965246218257327216870039766074595324490988155967706733062952244765179081350397773512957356840843926328200084115290426737729741221357345762460684170994338542926656633003941618103108483769193061233630946847002255224162920600578720175022943509196685551377776783558134789 / 2936051394626412562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (71137893277403653417982000452002671321298979103667519167984993494817159346108496165680210039661037873688008369162027758380906732195802356106469199178656683791183505025304756497205632141454174690237787932115556249673119277779989289243094099441978410056488540269650111204620902195988327201 / 20185353338056586367187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2742212839913491781654551508430538869047484056804833207917426949272562100345652614789024514863470878967567848022194643465421319346081432797440801611375471785333943226922876006361331941535237070513568953788123670879957880474168877995966571949185609465364510260920034965679669009100312952071478301528911 / 1699819228467923062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (947096949575511770984994608641664203238293519305243585184874491120113440503028533599759006411158383462189389330665898973927877267812141592627186004902016329758560380157543007638297160604988692455078166103278710817893437306267400324921990347344953617492255481398411723236339828582169107 / 2197045261285070625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-88139582872010484288638376643847983990800026533676528873503466235129994345807172445627561057732879011192806425050018832888025442501417494383958546876518042311610768341354042393814905814710719152734733067626013914212800274879020846757187396342707714094354318494945124816555665112786552070790681205329497 / 16148282670445269093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2108157469428115911470131799345015721213764594127680227498798369051596812072373878687411440490615153988639713064055609067664344579660317046295815868442892543702372667502769098637527950815629543905120182327843006357978400083058521754770621556161703860934004310204888449063253518160782447819 / 161482826704452690937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(336521298660008682244874845395195795596756810151088145136153053684848028246580662888786558680109380983517725677190915522670730515532736250811289001679089950240921904489984180126022838031871513798645118333422700402282693797282539084202478041787697798833549743273929411510862166354503968872884380347779 / 1076552178029684606250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (359005610079406549477499676705997838723118168883868351647614420636072221382298927940388602908146954296629451431009494868261773903002688625847416409801136326933219963656854632220797069937425023035904170801198275556614341337387355875604975687082179073959388967045892028860910408662648987521 / 80741413352226345468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(771379792617987248501056432110630465922294887029269412519641446526775376654877735195973706317172206411420551904916358811527892986540251077650982852140448312973615795854248354763353412095877875640120556797549219047373408382758906685918396643334852229541845492262754546317989174993460127683 / 215310435605936921250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-37944157389127075420542983877954197118863228394577474340270043291117355267272788913676599029952398193590990688999221333405401491243756254199223212312390763039971054698800269564324299904251463951881843149167103528007967061417491673483260318123053803334300391992656191609265931 / 12918626136356215275000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(26625178198778386270032120433410142819312104471974658497661709407443789349554889468770890356355606323535645118059491258751573415988500627634243517602431526425843337605754642509366281091655339871853537084873660079100124969066249924983569429573370788206118891031398411723236339828582169107 / 46137950486986483125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-201366700606776836162810669373490559652264267910200646852037757708277561632111097453154050606523427145212835464049595293817697503757760835008734433892351196018714811642980739241308119771318844712280924303539894200673953091108338866172586644344606100460839757880407772940823 / 153793168289954943750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(308959485130570336282155761281466235079749153886188926087491781947448282755849289046008307122689707116213551203022406367671255733652101877130430084655187053082974273689713466391353783097463760712647921077407803031391244158062387031854685823609744444107318794002142486411527049520345275813 / 28083969861643946250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (666246305790961266003340313517652212470873384763262118712824831433728881948145619616961418277543361490844325074458103917873819934072051209204996263322049607572628067738642286463339385415325963608516063714102486271826055316373956265702087039885776461946990318380862087873809 / 103349009090849722200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2540699682288037883383820770486018315306222364190939877816912526648568552700704660868373194415161623923248978027156592828145912881423485324407394492080423363526595911633310229895395542877258449873454313929983417845582683657171343503860119653333620821899473858268685874828658767380230015551 / 645931306817810763750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (280955802822715894540187681418926329731675314967094142288568204620541518316792448539338463139078911776145103402303925387790108669122875486145063804176895035466640706800199310669493671664280405256614845424112161729225562062427841005961069453254193818124202894802375061024601 / 1174420557850565025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(102157420214497203427209735647481359759931659433093843056095462406084432934354713492154294238686542272663694839096597199947864052050478346044302907922669295131611020905943938348974358012766458174362017643141222284071085914156656748663128298748951307883616285011386313330642278955960018769 / 14041984930821973125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-221073131608605657604035877485299020021539744506128921805802544467924816651858631911089974106251346814059449564093864861744467090207794190541826130846145832834569338730053128997135802441991748361410195647913027770232911720031335114072581069866187632232442603840351611426153 / 922759009739729662500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(12832401997028899871784559261619821555832690069874568699339128241673372269344174395230819285480842647656234407415782562138449278926613621103867026941019066225614064136547468083857049163674298450124664973081416901774409835281009759452719464607673334673113449058075525610953493066976465459 / 5767243810873310390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-331450261342439692781386201586667371808737027102993939675625974069956879601267957406882643441283970819847520758717230360596051311170823869214475322119178364697740301999231439779384758063423491192856489592585859316181247316038920732164192266948424633175013705175895249288783 / 307586336579909887500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(312627941165736201402115483450050665384066537541631793260040058310820357047152666377654351566250741195662612142521490442129914846314198111374306180576416527773342875271393672616768539325632385668659435043132250919820205147314806001744704958268726869026736441818977492295300177948102603683 / 35885072600989486875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62082145476651974429126945258902538817024405834504342381956280370816940817739752802875899246336292385627044042042760431311473554220591237414575054802003125657608105703287984173292448173896864846381106633354932100387974132417086099745376716555142528480270277572035502727169 / 4252345667003362500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(166951004377909504714544092498282176448451981866404532222521047316147137622826374291443286918682051912526349805396564921567734635551245857004895644110105311027675443519017142643999826286310661738737734615930031652294166724869080624396531294436560234815741318632739530265708533804044262887 / 35885072600989486875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (287461490229771178155971124694012527343829254703678790293869459856209410074599793804872452956244904697352454652777137179164760026111737075830135351338166714719316907630437006238220045338352980277495021804868744058822991541750918245121194995157232343205702401792883716915943 / 83887182703611787500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(239714755608071352485759976940805846623513802257221579566646898574118813731971144979326153460248916227942519705186769256945536282067215086377239298084371673281910768099987898450021062997536482270610609366344938295409957571425679177458713939928266241008507788969515285514578143 / 6459313068178107637500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (41962757033530163451228245166131687635033011514081880626697593962398330019820009229714566579467184050796615040813363955735273304189603803654253124022200478711472179858663505362487554920899299665838197519884839467626188308139667180392124684628630534044158482920744884825392491 / 3229656534089053818750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1188215970751998323933417973015504442375057626238968322654400697265012337693057019382962401749504566245105794883339677119532529027301372491534028912546806337542127975676745480916676403409548403644971213341816957161921221077485899938559542482098800719091662606960292721156227641 / 12918626136356215275000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (13085323214808388771534763344753364933332929613382372121932531508005536388998153442232207660702039179344874896476271443330122015149173682070460145764568048650902929937895534191027047555726363834365153301635514004565344265481008100971834367626062014874298086269763352764559439 / 403707066761131727343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage24 : State :=
  ⟨⟨⟨(60596564469092365838713598561676392431237500414448617039923760013765016227498053675448415018082585790696747279303309650410124626429826638418530493538329969827161099202044529261903625554724556915364708042606486550273561528019300579168753831223279757432434584910889899917689836387412776606908620819227375011858731988709528803891408749067703646274463711746667437 / 10040019225537710784375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-991228806043853635415591452100814529015263517030413197257075045042517552442086627211851820757912211741493551620332283012097621088684822151263348212354375005360369919910372905999801783591677989885521246202998967316032633282737540900712784344527871968161325963449898969611003751415467677330775050408592925483859802058253587645383940278962159304539 / 169556968039675325484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(844358357658461427316343370873873666900819605178994249818791041804197970192350197650145514783314929346341098855075970517064737721460283793328346827467586022844982747075839773159835116610967884743775243770758439195317702866560388357196448424618392224074131981332244641084272767023155118904976100939758382084066713021046146732847581350125038853387075315215468233 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-375277670277158209929986004872177828297962040739863826366477441155652856633260442797088203109941408664819235617278238426486370082688858648469574705663485435527671285586637407011508784120027150296340273391961636475891171915048347110554119245147320882066611057343270693023211025089237869803958918598561021945671507020590668365241452580855001764567 / 150134033620269792843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2690035221902950000334882509955044438984458164368257746761470217033458156751063655659549638430080455296094310451689473085390972651306206452111147663479598708969251638858016086519185949018253823817226664674949392445314489924020799967450025675539178443046164934990784351214342751081264055683724005242447635680813249919412942753028748330297326437099109405448567737 / 161644309531157143628437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (15552837360420356152950348710931284139886990634976393660980047100089557052141826106733265051065628145867324568922392769295442178267581721272304373507119236137344475748440863465429049199085308270128254882467583381404333130454622341866264382957697480208214156985022982184507144220306103148062669856764483691608585289761984524823504219531989912187799 / 1515415401854598221516601562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(79560972901191582473129826116312520223631361162251296145717201853595086256411582963245691135829077080330157383359973081088357175656170998491991651913710342480285900867995044050179712108819369732463460213483422543191551732428026252386892324801449441371740229744419021658133449626718901740632825737385137397453450821012364491353887732069721034448210150260863719 / 12966121085386936654687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12889437664653081629065103398155278856634353982235536140738465277773358128888411911374433733729065047868777035854970344005247851952916428055748687217071950832352290084142449535980472157556238094901079133612087490329627825238675788779146760540094653172031208097071032070588540658253097919213383900199223988520031638076075675668520210537604375861353 / 24246646429673571544265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-185888515016560817127469898210317262693957343787198335254816083721062015735746564938892359293746103044855877534908493614799133193106998775716710534707914120727993487413399267555590962917548006527613355730699090609005295183383090750776805753216857774001479988709676500539308397177773021846660443522488851082335651004291393168372206240040774287356677 / 32328861906231428725687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1491351650638882131875763304829895818538752501637402994186844178457640412669399687051288959483549192815992028855024152082096850260972050203954993764089509680030442408090085107738956935011961751877027044315559454249946885117202496478599621552232454397359926935744507939521954819825930329616301413680897783162573184828692791774243779069 / 176339246761262338503750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-44914040536755352124091130315798455814884416039107800437435679656559820974771040356708671719953726905170858276613155939058821962931421850590208908255237103164122709392294448297547195656631733911140571736919567561873785621725012495299920285610491363736007168792104320840270385655256152991513048799377297246140682580001830454069701564624845009999213 / 16164430953115714362843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-7854693222250611836996402635961400034101910709977281317358303277006355168199770009912756998055113865460437526513738748617934818473884663266847102775133291204972702877560855337579885503385005609799179702604178645301150119467799261324801831262872492286818427316155563331484124877592306270500415728340725674639756149965759819045287201 / 5104557143089172956687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(1526857154888135054452154041860016798814601884068634518127854350962854405670906772592364184889874274543616215017764344447365089086080158083139725607073646221125739783149811873169577874602800779970368814049082257917275964478019658925330739993132997532956517832517499179188157965141047576567283428916678501078061361832295077265934758520673954401955443 / 96986585718694286177062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-36370655699116408353417642279963190967932517400040731127000731171906521086108629406090404484867280916513111909621316275845300782509832192236907086741593408229541636221921995653756964442964160697958748991731409319427808957529035579027282884921113703127274435768684276966045564742981071293140651676335340253879753026673060457163043768123 / 1939731714373885723541250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(12947620004353554125588573699442338637819365962480208607603750042926525725713799287309447417582226005202532850043316377222253339974185487227823497470017750911836533634345371752558841825301347849721905110399984894787110573311360948781701121875278354489144003902755544942431048928177210757165883933268998700543104811279769478407814666740519015225019 / 7460506593745714321312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-14366948511634963916000946141553687834508395059520494789916591172449511048607980163482612727057135687687505829804225760170263390535269560407013540719946924233128168629838557111006336970269290758086938990189674802292442429468733685442562712466299694181011658871393760637243367413420410608924671731026371129132358888162677297040546991121 / 1939731714373885723541250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(17944793658077500365646338680622193409309938548271420472524204719970710934171299784383500949953386851243714217884792210683684186417038445601366436333316670615079868572489789100824689753877346425138954620912570008337357871266681931481837951113826217606498144613966857215072698437484745656240983971603877078167853675896621940204534950137907884971353 / 48493292859347143088531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-119299435665523265678689073601500599850279941662707411901458439146866604613616764519959849466141394606331024277884785698222189194026680532432602306054268993191079282820058774323098772155241710842252963144737080113717556129131808534226373002121327575705680437452027337703998545129470789008405503664037383865474416132211063902766237933 / 8015420307330106295625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-403477807340607849667796126584491397845479310162741770808982109849528893195826887975973378774224914337769685963029624926277071323163199772922268847430220243745209609974568232035430284932592872666929387064308381126853317287656592716301952225684049224680315370074980786827532756396838990165912110240238798895766785526550373729372959597173561710701 / 207236294270714286703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-233438673959252076541824502918049552658201186604026300863929467221860007198586357324149681836196571771332596925776567315226201330726631910755244198840513883441615743814473110215226765586290800664162447705568668601419784085938644606596907591602928361660392620460169014729320525705529006656027315299968401295783197185269668109673994471 / 51045571430891729566875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(42545498780128768270542214338146859684645317369835181180452708847263672827207056329279222802340929825547918138265723914658807813237151093427967303343114796286066248926596630211387579011905193080927888697265585461576586456638179657895069850110134301328579606879136477964783681120703123883326744232226460204339006045099472699879100397866681388003663 / 1469493723010519487531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1541444975981854572038972858470828659083255210352936379473037695734295785311710989553110241891253955061005157564474746350880236693311714791716276412364265452967030326632654910674212280845417007386912118386380079877458235044972805070403070843767479598406639622952593408276789122813750097391124767259698818520300142709820082647912770761 / 138552265312420408824375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(4631460832524913728100156064026157871336243712262015651594561821280437653106709581787291050859894596738652553814232328950418808433077521540415055265256553393879664215116688527360522495525586646285564215449452850159154520916953713245093663316574128382019113634696078814650189792793486207556676453028777473549126164414283044063348149297097679549031 / 629783024147365494656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-7073671517187919695204167289254636103223028761037021207429378464584140807227433122730659318134039137550147764533769025483729670847678165630250786938554285185708627105010314848915832168830912009394982568404159498626558214288437421812111340599533862308630987278568829773499802409264858031348764799284283983829243931376678157021341984099 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(139408285570234215414216136638255274456625235788770519180850633932830098133488835211880083315062929374701789769308370594598454365799435357891039990005993435693457292678301455310753664184206629242887863980129479424371776821196090624033125786752733958562448497448859653257335476604686488517417625049774783958583194373091788978376611183513 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (16056120952351056845887742521347457932255524022941219613223038229402976093436612410969011398334432046678289458174324819538276800194307449229669719159564542694177723654634435554261998634609839468200946908911889970326265469035492165334432057948595507014072323274619917385275794304364640229304708181890869770099215049103043239127014192261 / 323288619062314287256875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (212844812574669033787546260012970354585585964006260886991283003206521670427525069691425123393894368238817385930109204457462168899694877657461991481493419956800226811470350764180023482877840050917893751876166442930094377474664160556921772459047404685062164045798664462255759766861324552002327271887959192800612107272662926261914617078739 / 646577238124628574513750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (479329493887530717140121989367771455556246502796804196329669365372585772887207357170850575754160615955075581967424353022579576498351688197434108697066986876556615417273916231177783609640013369767360122551989089557896559126905158580210321977263291445950011023972326502489172608934595858495941385067536396538126468225336947422579852079 / 4198553494315769964375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage28 : State :=
  ⟨⟨⟨(-325713703920998326864834323330094020094919109573420556972747141938398342877145147050756324189151162201490138101587348892884850991571778308310034808663058472145336496765712871202404796546442089554405367654626708135866962409523076740860894262936543721422534717880315986111680619160144180679395828445260129334716578285815526698989724311908901032068500048679752759567877269876745075190728410473379482624706613291799863881237 / 30550774501388700145774687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-58029580904963293398121412772543961947242382706580668012142571255521758027908694490298216404999298922639657751030155725051472152708004918406370405743605061868806061765940522702712222578548491282835982702627306804244495970093110820248754108798382214241800509023729086521862847316161437903344855339102681269066063219656453982677752998860024321805845409125791406541769938369953596615631618256578051682343399 / 10910990893353107194919531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-81900332722590568240999049578649722085881621100126598502982778127698620344538024666038766982146865894017252332546757016935462193774161218968035532401393603848310101181193284943343721344122574536237482370579730575204997051621578963491812832345871648958786711058629757808827589407334068322872422635255640692084690884448900265742729060824469357623835818340238759683438586954346279279431444462765706436818805563797495857957 / 21821981786706214389839062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (55679988616838696201928447901719140065805927183442848839111432255694717838787307807415667160988587795037481414032896689200262248452415997686410250796127251769712794718089384727907418324247799877047072304692437694159570794927603619864096455510645586140268200523806480563629270567744097153250041271460232973761094212928651594316378284406292139827471907283340180179284895972312673991466894026114968398073 / 4278819958177689096046875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(77276812905087640472627683300203329083795916625314703319555499077513481279292043721876258350901455799041396294817322389351725377326213148193638001407699733411693813609652056151059225153459527237042438023380503782296038640979396080305462639803495171460824758088906984317406004118472689178983455881576347484631283901807330162372592020359637139714581871469049321307217281383220532319705316302288181033220909319270167997 / 9301782517777584991406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-257852955784167397526168967736437050061666538651103802930335210666914859738687505118155378608938268630808715684276290664238098701238224655868378747797412512179417312054655125664074186990294178813873720521308005941748397155560904295255035096378807347248631795776860848676775597536099110695334331539072772659537592951120874188647239981271881916003862071494257344111068055497594210328825723281805442385602501 / 12123323214836785772132812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-17155430734902670796369302143091607430554747811516207867575667304806024953630193350343092731005160997303614261258577870027377684462076513493090342763478915880260033209782395720819060092543473407480409751181065277967004729375464070724232812600793345642584883075195891593122370366918877405795840652958303911502250868929836042957633415518819300892517126148760919824870988582932103394872272266290411344300237918736141400081 / 25458978751157250121478906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1162757727932989472840588024734085970184588722477270998466925252445866178008921409398934547022904071453455147749153530589804534319276138050282410077805174486702279720729011273275494850269392337765061585691756332195749340872064711678621926176304389441491956793703082449827091143498406911031604226666173940059079254919353517725650026555177000161618970925531392599242079226475184769021892329717599948607249 / 162365935912992666591064453125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-3617366852787727375028991047862636457264981118294742750230272171678068273666787055351824354838897965346304976902523127788305552853007218292194113893798713968621323545803593145124644937450247043800430049717088860324515987527396634363267019210256878911648567465198039741971257889892610793662213437039505545425360545909842329822300970067808552271809301862005434154894501131291343515927975593116239489349235093 / 277734313648988183143406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1010719151975918812013083579555830261819639171905050746592398173488392017278407047160046916512728896814405175321952513505792926881846989561741784101535153115378237785383787363833041856620577032573053771448841688006130439130567507344215854597102437922065808069575336556063160971183877561188705450583970761689642887356876981309327987305828134661795528735365954872052179239829790387093126968087309 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1990272665748926740141048348499297535884643836345414636884289697462532138051470112012325946007900686060079690251590322258820235320367155201415759920900598574764065367946427474799426603651786663987580792489113512125799044681977364998790407037867076591067636693651965518958636397679204768298885914837940345601045684224601743348491019562152439412528038335291160322967592739971390992853325869356095490173467 / 1526012712357077929359375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (5783855347757241569358974476461595524452300692459101348504383065053551767758098453407058592919755678179941012036759900282868888393325817724376146748578822459636247265500795466278149997133463406303169333339111234617043683526677085087673049724799080763080009990516106728408757849211814930808199202624930673425251423756940625734711166036291005727134095003574345343972207859807545699850076114349 / 898552191217314710169843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-575307674530760051427714822041805190580562025724384703933788339513918172312955828211652910445641523060675233886161439017988022449324965815061482037849247509947983361531912903011262201438894141652946179267892110001363013416325827584000229398079774236235790916526678180619573185910247126098550277757817542121993681775107956919635030938030796354229863872215177999264671690356656049784223311380678506518493937 / 16164430953115714362843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-8055129134926526134072347874262395540601801434577838111346580271053052893666278681523162944369478784440726475846182589548054574696281474120434079115753240543159926073826299428665854705142890733907358403014732936457682105558705528329239838387448110316560037065030645738497244081954658470227752963243395766909631309408465624172119385517834945877089693752587944038659863160636513422606825786947 / 379512726725325467649375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-39406665240273618007256601995962495348674653523363382276807498251577601855547343845545772302788134227602909022202513307389631237916512936070354399248720535065506199156446845051413183206486020685868428742747762251672229260069667941229357558341251762509289748799345558197158725946994407887726627263925005961389047514152436807251268830072337568002670520630351143388352177460352499507515373133827731211514305089 / 3055077450138870014577468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-55499482779281339519858168215158787356380403558995210407470728288803644941636023064427466036909885827223504672693367416441617590689063039038563581036505364853668394703032205018681670455550364860818299681268996993114740408060335785935756471001703471080731112483502176879885408205498802919633312979390727442588393924795163802137423289016143115543088332460772630088362431324315868746757932571477 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-807478219918440272415497357089038096043055966178156729928776408960803979151311195940426025783979954814599863183290937113199767864933457003272927037399599358716608502489370303485463993311719093940452350223522276104356530453495064576076538831835380017867761039585576272791538065321326309277528962317890512067776868199268107306469767647597869133808831047437756845575548984121045014257275190689933020994066021 / 31174259695294591985484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62199835754599123176027783471108598536537523332422311484878577687218418842474995517958433030290282839295660731028898265620316241496159242263525870109424113265155865570568872264578930059870105215129561986737862971971659273833709433361058476807344403052336581354299561750136130946705435851502851925206942806765381094998836455697435275683103010554679446711011386866771931620345020198729281233 / 6960759740576144940937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-70864117725960624492609837410557082802076781881735122899087097349165237243778952355243103847831457458762997164118092938143129999707400316648844140873255128543675791974266351993466068477512102570230549660221279194373728548550292994705473634021023352950238918374076930105184840882642990079681617443750822492682929444213639075837578484542303033609750435440932611803990723298813641004401154138786255315438681 / 10910990893353107194919531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (535990257175093354013081158246428639067747380757291046816812809005825016303312340850011810181790805050631725901641823588741612269660642130626068844700087506264886137669702323394567851422320875915333099993146974793018767751732897501298618726210807936144239889552671020898329798321070608887091649949184277581095709929821830914312996254709766086552333670920102726401351503085673460345959677981 / 85576399163553781920937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-600014318450607179724481670603519689074893141855289248304039172512060303543456188426442010245228851595791172029653259549517770097045022627644255695692862235953313676927958314634842409688471529106639299294314512402806105041814768721213078845018574105794917916943570995847948493692825134225521594489094100828382231615576412983677217669194798199297112116008835612043411852509918485190062527507235088570274787 / 24246646429673571544265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-59038319406650851812363222730544976089178620592785343509488800226173555956054399211003594991317859414343107282335691730815081060201935370234342779712255185436496068359186745990884183752203372695759854350101078505061014110410112628191380214900787348527176976141496146922350797522719060844814890107540289309398608180582876647950698257021845334398176875547089642008145635387608213782866904769097 / 1454798785780414292655937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-134528914103281175835105424783628697959296705546433475443217503260859406272144574427166342745387976123658622335459779105240352420671950840808363637394034292380020098347028827388449495208715610888828040955283828843274407091203269185883196026315957607075369528919738032119555150535676782018244917144582302206313938888665179443434524142200430634099899958175317809127400705129709722129185869145419335269032787 / 10391419898431530661828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-12803809987373438741372588490861576229877081871825366636757018065244985900333535133128006481561788968974153442924031871728333898620388736061870256725536636997934456818075487184381438959368355192833741552304732693566934738149837471381276785491426750216968972644758764140638765045406241596903586928033468952290440551060283361238764831551251701967022722386252206276474350428553516950905543436973 / 1454798785780414292655937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(146152986997116658687332040023142049681922907804163457525886308340150623441732993936827027249888637314369266041974446979559050102445499858858417544929948949276137139811599621707852160498647823219643743459371165387309349326124651108460428415971277053024606302437050385247205324937686527777159629418481088660784002646175736145329821195269143508970100495811896798137185996416371557967842205682559 / 244406196011109601166197500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (81536781133720523142749763854610196703895685669515781974352127922532402720856781199987543433300974030211345651691351954506321774665996417895929359539182254369827611528528078296330344128023018425155910396004551245439068970183124771920308416510541261807307710683448740130283110718483061746408068065641030662930346370073862667905064538030943619487345262628675210200864288527829516310255597065827 / 396763305212840261633437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (71427957226354754151094399948100303688513837336295083030047296678146658803810706861719073285702243243702679913838621446255925180590103468826351023487233638146586690732962964926835968132990918636812228057591280710906826844258031241746989796957383847771421500584646268576410630566989275635093473493518140462405551511297586345176342602240983580149781567094430860631139576490411946867389005660378679 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1227408979536104882473074424383708580642752437652842628395776056266355996098434773976940191841896766867195807839806766831226337772529227029857845184639648492463702255346697750525202760470505514903629987682332634883169835622948824952862906812448378334839215842540213131874869929009564612683343906873443175088349016493583191900372549315899971747523679440999236420503390712250309102694699652818883 / 3055077450138870014577468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage32 : State :=
  ⟨⟨⟨(2823973687931382034756608865595296660285455993506001431313643076830386549436307373147077932241987058568843046676156803228073437564551604231572374655836002893643383871716266878518389441977105686151693802311215795388712307086298941208738499587196953595815035196055498840797879960291431649494394102555835732284447443733697569248441368487472627780978416623486921239511215526323947512581473663972226384724128076543411356684716845131992515525426269181991569164384988675247118144996039 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6006648643474982113792876576379650873819873974116029029591053920777106110299286033574569431970264015652955353994762091993107707697125219287053935905572698572699691106468583182925313716103223444954437481169121511811075978027079328640350844602483942778475474235546179052290723183265907827850412581982119338196866555786623336651450726832534069429278707370907345538969125000817841945850049855945909974451729598306331688248869193848521578447450194815429125471696593801 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(964750179890541759030493167979133850405272129352374242105544447087662450539911851110749185745366941670833597132546788117376894875684882587792348716230643321677172410519758388281326574645878631811831193797630408402966201026026582431798818524888116317629190163242793733764424711832815739664787953122813566205952915287480649735651088201923718945934491352680091673658044654020831018916892215490143488220651433104115512291646739328498520691835969269150516464520315413692441806804749 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-535168290420482493887744123645939850154075083377018670425188729979940867017923314859439226977709624387140587832768468375409304039656619199030076971604409207147889077977425981040494281113612873372380939305819893248743128677417757416112990203729551199388646771131186924833445230093152728658553819127106203373091893285018399407398189454059779700203619590019310654439994736183273369720182629747450923068910968978235533299216038491355961680244110846597953052871771 / 2975724789096301962250781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1733624921126474291335061560630703028240711415643924251321554620858488237624721472476162970776700786824427986368717682403681562471730463229997088628243133736268387092730724506606338681892951048662369979822579791901940899691394647496862541305947473080118669326554185878117892632273389210885278854045750835365962808415481955266316694530982777103425341966502956804429633618545079963245693378679027941168445090620186091234358881696909623272007468054829887994654844291868125913827017 / 171848106570311438319982617187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6484821672917416202556972104224139212043775425047547067361672053378426668915739763303728349633963955609730458456535413170872260097784476684106386119684436765875263322341036018423781855353968410467855340009378470071757379630863003602884251046125843572216857708519044814251814145747503032710815967662630005172371168452687491012084723141208318166595164794443859679675502128696679077864801747339528053794176868051517956312562244184304281068831579819606032014670173957 / 859240532851557191599913085937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-2253248191218757010025345855283606547702449350356075020814889694460986706276390850893468564427072732313417549280410732781114364024889472809529684831974980093502050828783117350465344471116272313827715314730729655814510569846242462015480700052314003798149731528125716968105915978759823116244441670655756436473484583618445810188488349015173993263504133099784796982268599041245767951173019418896547697626181279859157629701211230848693923354642283763091934444945654586834532080773 / 1272948937557862506073945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6104291952068128077697633064889846982392871587340489107003511564081256676184419086745790677363652283137391675495437870887990478752676290289872344184323487609808055805888821169055214374996315019228082819338747045609186043895740343584496008408003989344924699796114855046330789185550963305461703280202852547581731080121637871918620046877277719637928531739992789137280554846005254828524464660807591538242662033875609575272592507264163166732273703533579630800964383399 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(1541444951448626700688759126405495204258530848345692258880830100367651443939232992321552329664745600416419181015876335004111128109669901383596789046631174313453407517399989148715970330526177836391267666331351363428346869630412891310291745417782412289293331427190913358923693558401765656092532870379140772769767237033730709835540001451693723163247126503434567443740114501352583126249535322406655768169866394431939159552885944742338974771698729559465345697266853523 / 75537629261675357503289062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-39435331010748088252000306459827207859790705113948108586195968282314432191013792581796671695438727965600527082844781148670471653262464198581774208542688391705798318392565922721863880294561212276932609597433450766954126883252356525593544980842971029776800407775539045311194244765643463008401671503673942071618276769480781492866653221322954971572077709526881974221157464572137952246753289384899506215751075997898809562951525677145959877613876467850613 / 1833046470083322008746481250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(9227951616457703729534554712357446505797511097146768753090273072273902597149791918741121603020559355714223873399111352041279779642742980198364775655157930243668928723096612462733866848511228909359275433436099200272187985618469237369758709435806840965215826020729405471051693606656823285280152798178033458731439686436294158909494461732851877478119350127907335697267486862656778727180424423660566543532158840670570032805504723682097169700621203464811957614928873633 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-10426253245147680685744824148153429659604988224935590417040149975002714097393633230375451272775020348821254994820325616031648724417470721842480786456330040428564774384610798885478243140601357031806697262535234766616836611088337021012804208824932411067201064129104132087442798246132676706089005797002922342459109661012658601324822006662905803697847727895945590276889775751635184222494342664183299839503342786943138400577835842574780435193706487147 / 1172024597239975708917187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(39323957035610599397773012739090478336832679698236304758760059068103705704889302256454383680441967179502849069863278296117109609501900375522831868510236983799076428242254091402312031049274969674699455523944800014071094677282035972496521232315108593040910747665956536886560966071828926806132366137441208127560014067012480218427391338334041682728156636061933124180096083633775306693314585686212673484552993863040671668835708971563373223032704168203297064027442060177 / 2291308087604152510933101562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12760600988035387763517003329418273809681935983863745250029257989382741190416263963912769607147553611126812258663928882563203043454735660718803066871549728209688242828872955398964601406700610965168457245861387095512752685162675184731811520437506527835649959555368770901168936444043962837227529005818808049257270574836362186781868360772040381478530213512686019182721829254132527889614062851174126080061583920604605750863520730313949436936499273938177 / 339453050015430001619718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(69442534617893871177074349245662043338158892321625510716310633420615105467455552565475061278683138263860006216606245552672187217062254382813904969391102842517353100567886700947934582637080233881147502601235017825096847564910902845159600452198811202771971263267140314573634682180523787457597889538632165591891300367837109579555231993762903619376574739444127912182190722955537200678433682556695125467417051774817915576721909435580627467823341982981722543221425923327 / 6873924262812457532799304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (74247005815039750404747611557516047356365463908705670450216360336023223797054119582838748452204118399849624846991762504104586342652121064713157351258200205633558110496260104485024190182202970323240213365050091700139374960379863712324357103958500228401644353823998220073972673940213148273081938159815165495888302815372626673903402411897828575368426816441004807648973736156863835648799193208038159183178469514660936923393031704329679355837568997398921 / 9165232350416610043732406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(8658514376287947790768824241560079383717251625102708241869313351850534362627540837192289402280491157808402715312993070510042703329392837907891543113777051458975829133521033811077691768747713414989258839335840582087184512417568051465868633726369354441093264723819190870134297853964567107289461326633647742156335495481301955630996652267432370174061252758293034283487359770325414399479444607177052364093274811483609799316210935926503541656197656693664492057582042071 / 312451102855111706036332031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-37944003376165151250819386589514717774719008490880366598408202738024711955357282243245278454686080055257351726922570262609909111712087524090620415331034385279118433281536105753180576789795692654545838440276033684497630134050918419347990423988423999468180717671085997075177912995657167338778682846363954586654761922268881930847070995985077774942293907924596238578651550010230826866461655688550466492930996787122733034936362534206803862129839371144503 / 2988662722961938057738828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2182155791592987956077523056874453548799123933107635327416794941748769153666448870841080397412328255620430719197707308246958957894220639721346258664907004372613007999035389052990159758460170800197728439516709250819588103856296180209168215535758884080683274944668534045939350912325340921065171144869326590374370114730742774096628105854866741065975758194166785967691418852125615358205769598938136690733047725662539341785070843191196097631161074901295634093057451777 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-11576457887116152386111195559398297778888561813680058788217112857329591010156799643722807077037318860573132359772062637887377327184126068671868019289943135498623315985524549844216075606059840464442335049886117883597662330101702533308645720109590671723413773496612539089878875137400820703637952476818548057164367202114766403685556471662533712936029277511466231914694409683998526238807551982642828991696931311429138546773968362032337469635716592524157 / 1527538725069435007288734375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(80044323995664964692829090102203964482824094260692491057672090965607616535076903729814909491838325742915151365560687426560063637701603283360626606485965193239400847891757974560759216436864359692762975177280271152535044598941897884656731980547947323771158603635486364530933403646005062697332222952660987902140344635348386505951775940694900705702224183827306149048295930487886930953430236331105675738113627308809266213506438054003525792371959539983290452421422379 / 49811045382698967628980468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (359865973376742990504848723951216680066421497090965271746224718720497619461750722340352787399411577233932610866942247049819280162875703083883408171256313982827071194954992294954446526504352901210390856378296268573294691106251204843897925686983716317346221265986201814050300490597886369317616760325436021824020554587910285300027666839145669350384935112256244519300723452896261788127832561132639658330550801687258594364439682999443280121404625613569827 / 9819891804017796475427578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(6294292011709550026104353928419917243186571305689744205860111880493215722861778505567106249861851488046581076797384624637856532036679850416343745123917085390139288739988101793265579972728016645980673298627467375173306310785123939584014083951439126701657697874291716230469373445802682854202931907308491003413452621872133825237589679141575825847681273314465884191939866248965566944805973616788895498356214506505141226396223073666336822177187824872451023900942648337 / 1145654043802076255466550781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (726469405725153552430648641082166058162450561340119597074608347612469742766008032330570648786881719664174990413199723439427933419147094495345855156881949485442677659581918656231514720212401170599962665210621703006048091105437527406789575006961183631414208249015060485475018032829270574548780204907334252628369119462717455006210023196270977202961777234445790895585732780411101483794855409358809264516864706295515906617674212073812940531714287627993489 / 68739242628124575327993046875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(35118225826605488628245564873459279091731637717828587881823096696533135046188914553088190250560823949714891414725566672410841797620940377755680252557757315561655918183660165676574036920451340239729826656477767847500013323949662578635699010603987232861319642833654729097344020179875031402672178857959549811188662122246650887713654415136624441491311759514959746739901879128299657206991712325572162177133677479012563298724042765974687736698277689608713611 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3332528443534707659991577275158647570837384151112216294563124258625829219533076137467284152863170499145769239723258450219995555271439924705200000352652915427989089499484296939646370248018838047221337164343439370993530713815052786161396173568819334409934427827213516263958523172905637369110176450889685635864614419410305905419477429868629372493193761067184869272937629359351484841851953686327555646212194293132858905710342087991220876518521219985823859 / 954711703168396879555458984375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (737574444377057111331064175618365402934403003560612451562248163318815659277150972105528625805467504402041514531822794807644907176094845786931147559222477040103996976503365312802425196232287560386104685292433901496910809224967016582820117990229722955462053596882708930944533478524352392243348551021481510592197944516689731424322157892434002226308472966434671686639175625640015090227847379431285788037049907215862454485371215516368991815141099364030034003 / 137478485256249150655986093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6626750085590235225461279205508923059254772346079109045224786361281334890059826641829005779318188365289570356929555375406587157988516937074173593384356480682363403331777398347551580744569353236305554326450556423694625189752275911188355454696092906909265997905795307998998517244948349835973922442604769930975404718751828004553247500581374535426914580689125436694813155000433964075254272962288937185931726311196007159831184487317219675926548930865812619 / 3617854875164451333052265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

def stage34 : State :=
  ⟨⟨⟨(896885394030409536020956235284007699023350928799565735005707196151106459280481467927174690312934613402624667489790735746204381853148948698497466003156606233897401802956639287092699800482513066030710209120994305319245052071170013701659871860711273044372414992276219329109875095398388438954563650245671737106274045132073870755420596227109493190984650237967124176103268494211426711801003376918517954458159503130778396037533894247783327465476635580507322684864539861743467734685863872896070239310634030460621 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (101315297418143212120707712599935365579898693071825301779161193775321061643185620236838576711838960700569911246691204880513031165901781853091804872097094100540398057879903212866566331265416625423374117598055168456283428614816834547663581581580595150962512382446735054108375745078455567012122329109424034745810787678365871904636503805143743430793404902835240500306487484166161969926432576683013110528946396273209619568858670619127016701383569804800617126847030093556613263442555159866058713057 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(8434726074246475211782543708471835994647677829860667851471585892039102843478962986868471127383897944285431320932383003466050002284309037916076728925444840122033404763301742209295926849268495427581810815115014614569152699345628853036317490142715216456698273008395408309688885992998176710664232317746862450807439835624601467301603019177649800467477352909096915697421974211758644823224051912394059219951891828285228036777562539858468095536277996142282790860700359526182367844132070421989911193039706417074571 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2216544437942040767734606614753383464374264031437249997258943525750669637158704299074515686785716606440231834838008208863597050995428492500169819353107595673912788538598034260005887732970848663549782641035607706163137388650824958400249866814450769286378097610106403949290265439910547244063222770450257674359153739568777851646268939409204363427501809471233534056724675971276157875558083855836585146766789240799580245284850075728737507011453004932032832272146807046086530635024201605197393 / 279673382433862966376953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(83342475189008744213192999616796211194911047217377627109905055316149823384286021461910242910869230279511102031721144178679023875523738570952323632541854048806123529873467339817810983923192996765544524897061828146112107026822839150771721760003531487810227886416854802701616247895985863127300256653634178961810750791438049839831452635417598861269774696417603242749878979408414833258764577087277040368323389169047227616989141353619947661265458013562196581965502452808493885985522303618673626281 / 2893065767176960241077148437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (92736790157484665974135940203981037028872180630178137693390940031270984439374982825598263845131756585380917810224195619380387852421378988242557849102610920097053844122293942545686741015590393582350154971934068189152329894598996947324018926629576071180902268442873688114306786972536493416678353766737465346932905422728605832537413587264488193564440878664725022802416561941532493379027254712902189757787375849425674739873299570299683435789212497050648919685220002279612101775941 / 5985653311400607395332031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-60296666687642378424576685559098478371429046475530484111881649967842926217580632343640614835537949476566893167738158484221723493539170277896498204748376592354705130319979318324303709859909004178028777520664028603464757119892911025560624803052190548621243238620074388574422562538131784392979086846540635869817196417013906640036893767240155655468413385929608462252371818035187483048244114136404949515660618115999161496048335641336283830635978797641008500940307701516773017725050487305738710967 / 8679197301530880723231445312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (799300162515634885861706013335282619925863836279762994395483037001247619441972398455093768267811130252308689933099139476471811923838145019646798749133940013130324674696348954155105268087612596372088074632424511723488541781038526135108668059582337993029873175391505694368241634687913205560813071871469820769344228145793226191340955744688045272309546062045136425081210887057132564554632403148914128075471069503920959469746559648475190389386227778291081997743608144498738311917797 / 173583946030617614464628906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(681580855252914064253202136960733581017886041260312642349609583958968683771666432549933223548166929831515782733518601240001120151988089548455204536407480264787040595185995105987824461215230188841303424561474074196485295393172565844571281487604747076060313652207100359437187330542424915198724987886968602954559032776622361835435403818003181487280351298682022066240985084986541789819088290228405862110821656149877878357961662962386230204992499606794535825523777419114635140376637577768003153273 / 11456540438020762554665507812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4593822418891027564593152444248360222312971502010823967661605039590805465722844284928847014834376152367765348572647107529645569935795052069845903989096087975524685455056310322302731833936248638932059322478694542861886223791190794838682001103399429214047706742977559479138694363381188598160887461180490883257024765671823111354724423162128600698053048245971314644111243950175272583678031613421733570468970870804424256064263554273252092656056360881284768625400863027637671427219 / 67530447615801724460156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(21454389845744800113794676320244505625501857949632776944473257884434297484507415369617084467215291064346849087826832568171209238133963788561468553093237510285672035478376370664618614586290234903471255515731709686508902655679517680523094995771968905333751839842346437498514913693730336031742988621208966306487784954726506662681804746262119011855114056316534319793319522600322351517824209238767521432352617615299419945218687400260515797612773303798671812643482337952632084902720058135486255137 / 818324317001483039618964843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (33018115955006300077484874839599920229766489500156176337465899672557566016812627235367182328327280874948585463638966353164116578096923157618891611229268923431672074026170375696263680335345795196628074262203610201440242650761065501949091218853101032897320405981042676055470429007691424833291784921547484631051607190116473355834827228912494190363483150830083645949852774837417377516388575561974144371501570105434429192642672367143487653407617589115716078125633554749224731645549 / 3068716188755561398571118164062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-6916451504209157712548580346644261133114362733220707189165980634691806589477215775454883380200240385780927096784306966899700031161381557450081106369259979683388591959505871200608298951060072045845424076115690729211030507203567537732136359368036021167682841652793201616257048320899584739850641040537874545482991000705194682800319770759309339684673878960458669409655738930174678318759268886858539942228602784966321776947073825493956512128941267500322902766406746855618063701156929030296421271 / 1636648634002966079237929687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-48221753290922695955007059886658608095482054729743559043125572749174961092036092417437119631362544743517914951096298304144207312605293683901783393762036277116284633725726838089783474780058084036021465750092205800521814527570650098549508734050300141487572808610624514162612647308940233652994935950598580680108944489886366459607320528480671914386654525297306609815403061280563340106781013088988626415032951843665367861617985624576118299418726073121541634396578471751028128153521 / 23703187113146405285514843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-10154334546626704023093795488324091759685997410957622338744761938847910760088183701917400752780128627907989101179361491776192285389915385136009671502154479576671262559176819075697690888983955694861030837686828868228638981560844174211075151497093398595666420976063205205468080047196300219828237615435845258245448705667757162867821907221404406238408148990466671090356429899937391265037829974255800563385729978636950558110763696863685996062938884697151602817645629253328428956865941677282651187 / 6873924262812457532799304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1369921231772804172375859364531446030185516679907542731294568726217246047083317486258281881159710717570224131162114387588730194307400599273745164541939841115290771401982235377071931628458779768805036514409865168926657916415647399959133124600532022379200809590427763399283114624833340401562614416862285218173293747933322937872776935003852602547329661087607574540416544852193048822568685234461196564415625634647931380833318965048473088625635266350663270745113531369525860815979 / 52876340483172750252302343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(538508166522008140771262441352618705143542664859429965163004535228678619801330142757354093162205920947993796182158113652828264790290755515028001034386184369198665166627227396338247533741659394309596941449838245139498592906752482412721099225133440326547961879683709522897280299087716642114562886596201254150148587089847534430268371550021973228410889549956840224031572730194600140415416158034331445787360419232596207758941929139119599694688951661141504335126143238466990760425702152958473076641 / 8592405328515571915999130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1601196303352035696772914842529947274318739057270708736403222039710493525426560612235926393581579593327259770497679690945248772515725928714160036207014736755014825902832450451746557213561367460257782575777218747538845971367878792258295725714841148009812939317500019206667212161560577849119045101692460506713342826337216732866662615063615034406410322756306575428881089347081670410168548847727354576485085626457845123114423321703891128492432462767517750048426942079709696228549 / 16172417332045119360058593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(557465871838175726648289916577618363510096468317856976579191225988329885431416585682567693298088660005127823878573159073046324955699739542599264411889062267236848763619912729542928069264078999637484177217359166237581496263041718202719153814268282426897924337604397305816898139746808977296877918690793484881715593940911213082634532563836828717576626158636677458563433858198110909039167218345814443426990857502212999960657432236358728374470526054372941685654658886550932684071178624318870335123 / 17184810657031143831998261718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3533519331062110799789510140601809563225271614480333095575974632139383995562893522549268745114128899569883616812871797217158084764826747585159146234577005528842633580635660915968545881961778181830577385508131177057340618909716154258623781771226093554065828636642829197773953747284706914241759664469279359585529087342901959464202277924632559810919215978200363079752691169300302039833587965499893921263732840473583782905495438308122176292571099321057569836040746208445544711 / 177761337460949938007812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4428432029551021828653153286151205817799948499344238348313206886959836340084165029789972743966026418646739101604129353538007044070290540406285759382154620944766518758298998913953622898363489711128093717248971565779122326231678295043049391961611379508893844878242600103432223188706601885509427996831636345486204549961321666869729682191875450593486462847876751928490495749740215832244516302742197723469142443863482732252280808372693305913480075540261761915410011125057546566799112605033637 / 1213873748465857443808593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1264443058382732637534813375233295776350940185997117882572932499137661089639597276761281083203145849511977001855793265862545732811212632353583463487276715930777113045467360321689197026750161913394529787059040448381745635285004435584637297405107964569347943847611288540540435966111597859059217111845299490790903525875604791863220427767858618283945660631541605422082362064068835523949353382893046440416701323680385816529414357472429995160114470408566347474686151177093857 / 3915262500916148217773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-170259381648203604213929215237313361203919823979936481101943613930977499228585408055138749937517232823862796279415710984775666740251955442773452844714283338577225723059632692406942785686964485430303464985392493041376441290740584747603100088661370918481235738038874111099810749707102433338793098341182912148990447508773683187184268978109103039586209503837045914473062309402288244728255050436431984213184376667729834967501241288727169733374457600078842137275072131080314779997720387898224059 / 173583946030617614464628906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (18828856634630816559318796782692028030409432779960628643966073947836845115411731221795602609128108035178330269360682013255831772188548287180720019139233542494193604244893974011202158450880308166000823789052807335806042884120836491194999728669668190025014519915786532684885393562844555188169762549002742626675353620026238774860569314966724628001178153138493943450767815136006327655133877029047069994114058586425177095652399304192722607585908066577486709971882205008869885381 / 30997133219753145440112304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(1329340899788737096866572014706401131327574282721164770979297837635259624509377469714053075934756387438067210455480781620475256343599964409462692326463232975920731921554546435117029030864752695979629501376402059214482744832655573759020494546866635933072145807833981232327178679325966372676667959270739783991913233007493838794948713681379677746088642319363382203281870134070952494952761789414797951815778717396747537473791444057690994936146481231387252053613457685678479887503428503 / 3525089365544850016820156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (88530098994254851085190592098928324546351355194035588880646678901599291493233441868281950962977651696032407337908586991702647077289162293874930670189505157434756479345640908443617701814610520388629566272822807845554761206998015833504101071414304807463928681622430230374538891828065283353423417516667996912888058367445142247159857442945328594149593863751044056475894002720496261309408106516722024527648288692538392128179864609424307354707116284675056484831795116203851945060167742799 / 687392426281245753279930468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1134391682727401628197237642984136424555023941010407185910723130851201167461417199495743332635306941631904489861868163550129009481127807048985112075734323067089665042787603262890724812709088544067681675096242108297780550560066348193209750223152417618700597642694706990809174506415101582084430470915124204132849675396812885754263471213660062288254569857164975587572395330234963597674754147200182321578477365199264346502088294593642638389553517930038484219880317825818746677390139479 / 62490220571022341207266406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6065164474800368461028935455569374901746793951668898637261417270640650461311235964384278887102288328501407724002773055016896948480399531178874161587687601805578226495782875269130684708049674625975807884210344038663961826580885496189838422281481841618544498445127028057601276225498670979142524719793376349095357836127845361360074229629022933699376782052175493943215570072556320628542798328290283165424149147724660812434858157484361676247884377478052186631149832517718673759743591 / 979191490429125004672265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

end Computed

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateComparisons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact rational comparisons for Lemma `free:profile-degree`.
The state is obtained by nine checked blocks of the K=34 recurrence. -/

namespace DefocusingNLS.ProfileCertificate
open RationalComplex

/-- All entrywise comparisons in `free:profile-enclosures`, before taking roots. -/
def CentralBounds (s : State) : Prop :=
  let m := s.value.b
  let u := quotient s.value.a m
  let x := quotient s.derivB.d m
  let y := quotient s.derivZ.d m
  81 < normSq m ∧ normSq m < 100 ∧
  2835/1000 < u.re ∧ u.re < 2837/1000 ∧
  1426/1000 < u.im ∧ u.im < 1428/1000 ∧
  normSq s.value.d < (1/1000000000000 : ℚ)^2 * normSq m ∧
  -811/10000 < x.re ∧ x.re < -810/10000 ∧
  1361/10000 < x.im ∧ x.im < 1363/10000 ∧
  -1/10000 < y.re ∧ y.re < 1/10000 ∧
  1237/10000 < y.im ∧ y.im < 1240/10000 ∧
  (∀ v ∈ [s.derivB.a, s.derivB.b, s.derivB.c, s.derivB.d,
          s.derivZ.a, s.derivZ.b, s.derivZ.c, s.derivZ.d], normSq v < 400*normSq m) ∧
  (∀ e ∈ [s.error.a, s.error.b, s.error.c, s.error.d],
    0 ≤ e ∧ e^2 < 50000^2*normSq m)

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileMatrixProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The rational profile product is the actual normalized backward matrix. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

noncomputable def complexMatrix (A : QMatrix) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix2.toMatrix A).map RationalComplex.toComplex

@[simp] theorem complexMatrix_one : complexMatrix Matrix2.one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMatrix, Matrix2.one, Matrix2.toMatrix]

@[simp] theorem complexMatrix_mul (A B : QMatrix) :
    complexMatrix (Matrix2.mul A B) = complexMatrix A * complexMatrix B := by
  simp only [complexMatrix, Matrix2.toMatrix_mul, Matrix.map_mul]

@[simp] theorem complexMatrix_scale (r : RationalComplex) (A : QMatrix) :
    complexMatrix (Matrix2.scale r A) = RationalComplex.toComplex r • complexMatrix A := by
  simp only [complexMatrix, Matrix2.toMatrix_scale]
  exact Matrix.map_smul' _ _ _ RationalComplex.toComplex.map_mul

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCentralEnclosures
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Modulus consequences of the exact central rational comparisons. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate
open RationalComplex

theorem norm_toComplex_lt_of_sq (z : RationalComplex) (c : ℚ) (hc : 0 ≤ c)
    (h : normSq z < c^2) : ‖toComplex z‖ < (c : ℝ) := by
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  rw [← normSq_toComplex z, Complex.normSq_eq_norm_sq] at hh
  push_cast at hh
  have hc' : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  nlinarith [norm_nonneg (toComplex z)]

theorem norm_toComplex_lt_mul (z w : RationalComplex) (c : ℚ) (hc : 0 ≤ c)
    (h : normSq z < c^2*normSq w) : ‖toComplex z‖ < (c : ℝ)*‖toComplex w‖ := by
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at hh
  rw [← normSq_toComplex z, ← normSq_toComplex w,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hh
  have hc' : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  have hn : 0 ≤ (c : ℝ)*‖toComplex w‖ := mul_nonneg hc' (norm_nonneg _)
  nlinarith [norm_nonneg (toComplex z)]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileMatrixMajorant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Entrywise majorants for the finite free-profile Taylor remainder. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

/-- Entrywise complex modulus bounds, retaining the two-term matrix product. -/
def Dominates (E : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ i j, ‖A i j‖ ≤ E i j

namespace Dominates

theorem nonneg {E : Matrix (Fin 2) (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : Dominates E A) (i j : Fin 2) : 0 ≤ E i j := (norm_nonneg _).trans (h i j)

theorem add {E F : Matrix (Fin 2) (Fin 2) ℝ} {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Dominates E A) (hB : Dominates F B) : Dominates (E+F) (A+B) := by
  intro i j
  exact (norm_add_le _ _).trans (add_le_add (hA i j) (hB i j))

theorem mul {E F : Matrix (Fin 2) (Fin 2) ℝ} {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Dominates E A) (hB : Dominates F B) : Dominates (E*F) (A*B) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add
    (mul_le_mul (hA i 0) (hB 0 j) (norm_nonneg _) (hA.nonneg i 0))
    (mul_le_mul (hA i 1) (hB 1 j) (norm_nonneg _) (hA.nonneg i 1))

theorem smul {E : Matrix (Fin 2) (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Dominates E A) (r : ℝ) : Dominates (|r| • E) (r • A) := by
  intro i j
  simp only [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hA i j) (abs_nonneg r)

theorem mono {E F : Matrix (Fin 2) (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Dominates E A) (hEF : ∀ i j, E i j ≤ F i j) : Dominates F A := by
  intro i j
  exact (hA i j).trans (hEF i j)

theorem smul_le {E : Matrix (Fin 2) (Fin 2) ℝ} {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : Dominates E A) (r δ : ℝ) (hr : |r| ≤ δ) : Dominates (δ • E) (r • A) := by
  apply (hA.smul r).mono
  intro i j
  exact mul_le_mul_of_nonneg_right hr (hA.nonneg i j)

end Dominates

noncomputable def rationalMatrix (E : RMatrix) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Matrix2.toMatrix E).map (Rat.castHom ℝ)

noncomputable def absoluteMatrix (A : QMatrix) : Matrix (Fin 2) (Fin 2) ℝ :=
  rationalMatrix (Matrix2.map RationalComplex.absOne A)

theorem absoluteMatrix_dominates (A : QMatrix) : Dominates (absoluteMatrix A) (complexMatrix A) := by
  intro i j
  fin_cases i <;> fin_cases j <;> exact RationalComplex.norm_toComplex_le_absOne _

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileTaylorStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The entrywise two-parameter Taylor step underlying the K=34 certificate. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

abbrev CMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def linearModel (U X Y : CMatrix) (b z : ℝ) : CMatrix := U+b • X+z • Y

theorem linearModel_step_identity (F G H U X Y A : CMatrix) (b z r : ℝ) :
    r • ((F+b • G+z • H)*A) -
        linearModel (r • (F*U)) (r • (G*U+F*X)) (r • (H*U+F*Y)) b z =
      r • ((F+(b • G+z • H))*(A-linearModel U X Y b z) +
        (b • G+z • H)*(b • X+z • Y)) := by
  simp only [linearModel, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul]
  module

/-- The real matrix E is exactly the manuscript's second-order majorant. -/
theorem taylor_step_dominates (F G H U X Y A : CMatrix)
    (Fbound Gbound Hbound Xbound Ybound E : RealMatrix)
    (b z δ r : ℝ) (hr : 0 ≤ r) (hb : |b| ≤ δ) (hz : |z| ≤ δ)
    (hF : Dominates Fbound F) (hG : Dominates Gbound G)
    (hH : Dominates Hbound H) (hX : Dominates Xbound X) (hY : Dominates Ybound Y)
    (hE : Dominates (δ^2 • E) (A-linearModel U X Y b z)) :
    Dominates
      (δ^2 • (r • ((Fbound+δ • (Gbound+Hbound))*E +
        (Gbound+Hbound)*(Xbound+Ybound))))
      (r • ((F+b • G+z • H)*A) -
        linearModel (r • (F*U)) (r • (G*U+F*X)) (r • (H*U+F*Y)) b z) := by
  rw [linearModel_step_identity]
  have hP : Dominates (δ • (Gbound+Hbound)) (b • G+z • H) := by
    simpa only [smul_add] using (hG.smul_le b δ hb).add (hH.smul_le z δ hz)
  have hV : Dominates (δ • (Xbound+Ybound)) (b • X+z • Y) := by
    simpa only [smul_add] using (hX.smul_le b δ hb).add (hY.smul_le z δ hz)
  have h := ((hF.add hP).mul hE).add (hP.mul hV)
  have hs := h.smul r
  rw [abs_of_nonneg hr] at hs
  convert! hs using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  ring

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileStateInterpretation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Interpretation of every field in the exact profile-certificate recurrence. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

@[simp] theorem complexMatrix_add (A B : QMatrix) :
    complexMatrix (Matrix2.add A B) = complexMatrix A+complexMatrix B := by
  ext i j
  simp only [complexMatrix, Matrix2.toMatrix_add, Matrix.map_apply, Matrix.add_apply, map_add]

@[simp] theorem rationalMatrix_add (E F : RMatrix) :
    rationalMatrix (Matrix2.add E F) = rationalMatrix E+rationalMatrix F := by
  ext i j
  simp only [rationalMatrix, Matrix2.toMatrix_add, Matrix.map_apply, Matrix.add_apply, map_add]

@[simp] theorem rationalMatrix_mul (E F : RMatrix) :
    rationalMatrix (Matrix2.mul E F) = rationalMatrix E*rationalMatrix F := by
  simp only [rationalMatrix, Matrix2.toMatrix_mul, Matrix.map_mul]

@[simp] theorem rationalMatrix_scale (r : ℚ) (E : RMatrix) :
    rationalMatrix (Matrix2.scale r E) = (r : ℝ) • rationalMatrix E := by
  simp only [rationalMatrix, Matrix2.toMatrix_scale]
  exact Matrix.map_smul' _ _ _ (Rat.castHom ℝ).map_mul

@[simp] theorem complexMatrix_scale_real (r : ℚ) (A : QMatrix) :
    complexMatrix (Matrix2.scale (⟨r,0⟩ : RationalComplex) A) = (r : ℝ) • complexMatrix A := by
  rw [complexMatrix_scale]
  have he : RationalComplex.toComplex (⟨r,0⟩ : RationalComplex) = ((r : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [RationalComplex.toComplex]
  rw [he]
  ext i j
  exact (Complex.real_smul).symm

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileLinearMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real-linear map certified at the free profile center. -/

namespace DefocusingNLS.ProfileCertificate

noncomputable def realLinearMap (x y : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight x + Complex.imCLM.smulRight y

@[simp] theorem realLinearMap_apply (x y z : ℂ) :
    realLinearMap x y z = (z.re : ℂ)*x+(z.im : ℂ)*y := by
  simp [realLinearMap, Complex.real_smul]

/-- The two strict rational Gram inequalities give the Euclidean lower bound. -/
theorem realLinearMap_minimum_stretch (x y : ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hx : c^2 < Complex.normSq x)
    (hgram : (Complex.normSq x-c^2)*(Complex.normSq y-c^2) >
      (x.re*y.re+x.im*y.im)^2) (z : ℂ) :
    c*‖z‖ ≤ ‖realLinearMap x y z‖ := by
  let A := Complex.normSq x-c^2
  let B := Complex.normSq y-c^2
  let C := x.re*y.re+x.im*y.im
  have hA : 0 < A := sub_pos.mpr hx
  have hD : 0 ≤ A*B-C^2 := le_of_lt (sub_pos.mpr hgram)
  have he : A*(Complex.normSq (realLinearMap x y z)-c^2*Complex.normSq z) =
      (A*z.re+C*z.im)^2+(A*B-C^2)*z.im^2 := by
    simp only [realLinearMap_apply, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, A, B, C]
    ring
  have hnon : 0 ≤ A*(Complex.normSq (realLinearMap x y z)-c^2*Complex.normSq z) := by
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hD (sq_nonneg _))
  have hq := nonneg_of_mul_nonneg_right hnon hA
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hq
  have hcz : 0 ≤ c*‖z‖ := mul_nonneg hc (norm_nonneg _)
  nlinarith [norm_nonneg (realLinearMap x y z)]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileNormalizedBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalized numerical bounds before division by the free-profile matching denominator. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate
open RationalComplex

theorem lt_norm_of_sq (v : RationalComplex) (c : ℚ) (hc : 0 ≤ c)
    (h : c^2 < normSq v) : (c : ℝ) < ‖toComplex v‖ := by
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  rw [← normSq_toComplex v, Complex.normSq_eq_norm_sq] at hh
  push_cast at hh
  have hc' : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  nlinarith [norm_nonneg (toComplex v)]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileDenominatorGap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The finite certificate gives a uniform nonzero first matching component. -/

namespace DefocusingNLS.ProfileCertificate

theorem gap_of_near (a b u s s₀ : ℂ) (χ ρ e U D : ℝ)
    (hρ : 0 ≤ ρ) (he : 0 ≤ e)
    (hb : ‖b-1‖ ≤ χ) (ha : ‖a-u‖ ≤ χ) (hu : ‖u‖ ≤ U)
    (hs : ‖s‖ ≤ ρ) (hs₀ : ‖s-s₀‖ ≤ e) (hD : D ≤ ‖1-s₀*u‖) :
    D-(χ+ρ*χ+e*U)-ρ*(U+χ) ≤ ‖b-s*a‖-‖s‖*‖a‖ := by
  have hn : ‖a‖ ≤ U+χ := by
    have ht : ‖a‖ ≤ ‖a-u‖+‖u‖ := by
      calc
        _ = ‖(a-u)+u‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have hid : 1-s₀*u = (b-s*a)-((b-1)-s*(a-u)-(s-s₀)*u) := by ring
  have hd : ‖1-s₀*u‖ ≤ ‖b-s*a‖+χ+ρ*χ+e*U := by
    rw [hid]
    calc
      _ ≤ ‖b-s*a‖+‖(b-1)-s*(a-u)-(s-s₀)*u‖ := norm_sub_le _ _
      _ ≤ ‖b-s*a‖+(‖b-1‖+‖s*(a-u)‖+‖(s-s₀)*u‖) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ _ := by
        rw [norm_mul, norm_mul]
        have h₁ := mul_le_mul hs ha (norm_nonneg _) hρ
        have h₂ := mul_le_mul hs₀ hu (norm_nonneg _) he
        linarith
  have hm : ‖s‖*‖a‖ ≤ ρ*(U+χ) :=
    mul_le_mul hs hn (norm_nonneg _) hρ
  linarith

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Denominator and quotient estimates used by the free profile certificate. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

/-- The tail disk turns a finite matrix gap into a lower bound for the
first component of the matched column. -/
theorem matched_denominator_lower (A : Matrix (Fin 2) (Fin 2) ℂ)
    (r s : ℂ) (ρ : ℝ) (hr : ‖r+s‖ ≤ ρ) :
    ‖A 0 1-s*A 0 0‖-ρ*‖A 0 0‖ ≤ ‖A 0 0*r+A 0 1‖ := by
  have he : A 0 1-s*A 0 0 =
      (A 0 0*r+A 0 1)-A 0 0*(r+s) := by ring
  have h := norm_sub_le (A 0 0*r+A 0 1) (A 0 0*(r+s))
  rw [← he, norm_mul] at h
  have hm := mul_le_mul_of_nonneg_left hr (norm_nonneg (A 0 0))
  nlinarith

/-- The only change from the zero-tail quotient is a determinant term. -/
theorem matched_quotient_identity (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ)
    (hb : A 0 1 ≠ 0) (hd : A 0 0*r+A 0 1 ≠ 0) :
    (A 1 0*r+A 1 1)/(A 0 0*r+A 0 1)-A 1 1/A 0 1 =
      -(r*A.det)/(A 0 1*(A 0 0*r+A 0 1)) := by
  rw [div_sub_div _ _ hd hb, mul_comm (A 0 0*r+A 0 1) (A 0 1)]
  congr 1
  rw [Matrix.det_fin_two]
  ring

/-- Quantitative version after lower bounds for both denominators are known. -/
theorem matched_quotient_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (r : ℂ)
    (B D : ℝ) (hB : 0 < B) (hD : 0 < D)
    (hb : B ≤ ‖A 0 1‖) (hd : D ≤ ‖A 0 0*r+A 0 1‖) :
    ‖(A 1 0*r+A 1 1)/(A 0 0*r+A 0 1)-A 1 1/A 0 1‖ ≤
      ‖r‖*‖A.det‖/(B*D) := by
  have hb0 : A 0 1 ≠ 0 := norm_pos_iff.mp (hB.trans_le hb)
  have hd0 : A 0 0*r+A 0 1 ≠ 0 := norm_pos_iff.mp (hD.trans_le hd)
  rw [matched_quotient_identity A r hb0 hd0, norm_div, norm_neg, norm_mul, norm_mul]
  exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_pos hB hD) (mul_le_mul hb hd (le_of_lt hD) (norm_nonneg _))

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileJetError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The zero-tail quotient has the certified linear approximation. -/

namespace DefocusingNLS.ProfileCertificate

theorem ratio_error (d b l : ℂ) (η χ S : ℝ)
    (hη : 0 ≤ η) (hχ : 0 ≤ χ) (hχ1 : χ < 1) (hS : 0 ≤ S)
    (hd : ‖d-l‖ ≤ η) (hb : ‖b-1‖ ≤ χ) (hl : ‖l‖ ≤ S) :
    ‖d/b-l‖ ≤ (η+S*χ)/(1-χ) := by
  have hnorm : 1-χ ≤ ‖b‖ := by
    have hn := norm_sub_norm_le (1 : ℂ) b
    rw [norm_one, norm_sub_rev] at hn
    linarith
  have hden : 0 < 1-χ := sub_pos.mpr hχ1
  have hb0 : b ≠ 0 := norm_pos_iff.mp (hden.trans_le hnorm)
  have he : d/b-l = (d-l+l*(1-b))/b := by field_simp [hb0] <;> ring
  rw [he, norm_div]
  have hnum : ‖d-l+l*(1-b)‖ ≤ η+S*χ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_sub_rev (1 : ℂ) b]
    exact add_le_add hd (mul_le_mul hl hb (norm_nonneg _) hS)
  exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) hden hnorm)

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRadialProfile
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual flat-core/free-exterior limiting profile and its matching derivative. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def freeProfileRadius (Z : ℝ) : ℝ := 2*Real.sqrt Z

theorem freeProfileRadius_sq {Z : ℝ} (hZ : 0 ≤ Z) :
    (freeProfileRadius Z)^2/4=Z := by
  dsimp [freeProfileRadius]
  nlinarith [Real.sq_sqrt hZ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeRadialEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free exterior profile satisfies the radial stationary equation. -/

namespace DefocusingNLS

noncomputable def freeRadialArgument (r : ℝ) : ℂ := -Complex.I*((r^2/4 : ℝ) : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_HorizontalContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the compactified finite recurrence -/

open Filter Topology

namespace DefocusingNLS

/-- Real spectral part, shift, coupling, and the two normalized initial coordinates. -/
abbrev HorizontalParameters := ℝ × ℝ × ℝ × ℂ × ℂ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_RectangleRoucheInput
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Rouché's theorem on the spectral counting rectangle

The rectangle specialization of Rouché's theorem is formulated as a proposition.
See L. V. Ahlfors, *Complex Analysis*, third edition, McGraw-Hill, 1979,
Chapter 4, §5.2, p. 153, Corollary following Theorem 18.
The zero count uses analytic vanishing orders, including multiplicity.
-/

open Set

namespace DefocusingNLS

def closedCountingRectangle (V : ℝ) : Set ℂ :=
  {z | -(1 / 32 : ℝ) ≤ z.re ∧ z.re ≤ 8 ∧ -V ≤ z.im ∧ z.im ≤ V}

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ContinuousYoung
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous-frequency Young estimate used by the homogeneous algebra

Only the nonnegative L¹–L² estimate needed for Fourier magnitudes is proved.
Weighted Cauchy–Schwarz gives the pointwise bound; the existing convolution
Fubini theorem integrates its majorant.
-/

open MeasureTheory
open scoped ENNReal Convolution

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- Weighted Cauchy–Schwarz without introducing a probability normalization. -/
theorem continuousWeightedCauchySchwarz (f g : E → ℝ)
    (hf : Integrable f) (hg : AEStronglyMeasurable g volume)
    (hfp : ∀ x, 0 ≤ f x) (hgp : ∀ x, 0 ≤ g x)
    (hfg : Integrable (fun x => f x * g x ^ 2)) :
    (∫ x, f x * g x) ^ 2 ≤ (∫ x, f x) * ∫ x, f x * g x ^ 2 := by
  let A : E → ℝ := fun x => Real.sqrt (f x)
  let B : E → ℝ := fun x => Real.sqrt (f x) * g x
  have hAm : AEStronglyMeasurable A volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hBm : AEStronglyMeasurable B volume := hAm.mul hg
  have hAs (x : E) : A x ^ 2 = f x := Real.sq_sqrt (hfp x)
  have hBs (x : E) : B x ^ 2 = f x * g x ^ 2 := by
    simp only [B, mul_pow, Real.sq_sqrt (hfp x)]
  have hA : MemLp A 2 volume := (memLp_two_iff_integrable_sq hAm).mpr (by
    simpa only [hAs] using hf)
  have hB : MemLp B 2 volume := (memLp_two_iff_integrable_sq hBm).mpr (by
    simpa only [hBs] using hfg)
  have hAB (x : E) : A x * B x = f x * g x := by
    change Real.sqrt (f x) * (Real.sqrt (f x) * g x) = _
    rw [← mul_assoc, Real.mul_self_sqrt (hfp x)]
  have hholder : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hholder
    (ae_of_all _ (fun x => Real.sqrt_nonneg (f x)))
    (ae_of_all _ (fun x => mul_nonneg (Real.sqrt_nonneg _) (hgp x)))
    (by simpa using hA) (by simpa using hB)
  change (∫ x, A x * B x) ≤ (∫ x, A x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
    (∫ x, B x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) at hh
  simp only [Real.rpow_two, hAB, hAs, hBs, ← Real.sqrt_eq_rpow] at hh
  have hleft : 0 ≤ ∫ x, f x * g x := integral_nonneg (fun x => mul_nonneg (hfp x) (hgp x))
  have h1 : 0 ≤ ∫ x, f x := integral_nonneg hfp
  have h2 : 0 ≤ ∫ x, f x * g x ^ 2 := integral_nonneg (fun x => mul_nonneg (hfp x) (sq_nonneg _))
  have hs := (sq_le_sq₀ hleft (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr hh
  simpa only [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2] using hs

noncomputable def positiveFrequencyConvolution (f g : E → ℝ) (ξ : E) : ℝ :=
  ∫ η, f η * g (ξ - η)

theorem positiveFrequencyConvolution_comm (f g : E → ℝ) (ξ : E) :
    positiveFrequencyConvolution f g ξ = positiveFrequencyConvolution g f ξ := by
  unfold positiveFrequencyConvolution
  rw [← integral_sub_left_eq_self (fun η => f η * g (ξ - η)) volume ξ]
  simp only [sub_sub_self, mul_comm]

/-- The exact L¹–L² Young bound, in its squared form. -/
theorem continuousYoung_nonnegative (f g : E → ℝ)
    (hf : Integrable f) (hg : Continuous g)
    (hfp : ∀ x, 0 ≤ f x) (hgp : ∀ x, 0 ≤ g x)
    (hg2 : Integrable (fun x => g x ^ 2))
    (K : ℝ) (_hK : 0 ≤ K) (hgb : ∀ x, g x ≤ K) :
    Integrable (fun ξ => positiveFrequencyConvolution f g ξ ^ 2) ∧
      (∫ ξ, positiveFrequencyConvolution f g ξ ^ 2) ≤
        (∫ ξ, f ξ) ^ 2 * ∫ ξ, g ξ ^ 2 := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hconv : Integrable (fun ξ => ∫ η, f η * g (ξ - η) ^ 2) := by
    exact hf.integrable_convolution L hg2
  have hmajor : Integrable (fun ξ => (∫ x, f x) * ∫ η, f η * g (ξ - η) ^ 2) :=
    hconv.const_mul _
  have hpoint (ξ : E) : positiveFrequencyConvolution f g ξ ^ 2 ≤
      (∫ x, f x) * ∫ η, f η * g (ξ - η) ^ 2 := by
    have hfg : Integrable (fun η => f η * g (ξ - η) ^ 2) := by
      apply (hf.mul_const (K ^ 2)).mono'
        (hf.aestronglyMeasurable.mul ((hg.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable)
      filter_upwards [] with η
      change ‖f η * g (ξ - η) ^ 2‖ ≤ f η * K ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfp η) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hgp _) (hgb _) 2) (hfp η)
    exact continuousWeightedCauchySchwarz f (fun η => g (ξ - η)) hf
      (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable hfp
      (fun η => hgp (ξ - η)) hfg
  have hmeas : AEStronglyMeasurable (positiveFrequencyConvolution f g) volume :=
    (hf.aestronglyMeasurable.convolution_integrand L hg.aestronglyMeasurable).integral_prod_right'
  have hint : Integrable (fun ξ => positiveFrequencyConvolution f g ξ ^ 2) := by
    apply hmajor.mono' (hmeas.pow 2)
    filter_upwards [] with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint ξ
  refine ⟨hint, (integral_mono hint hmajor hpoint).trans_eq ?_⟩
  rw [integral_const_mul]
  have he := integral_convolution L hf hg2
  change (∫ ξ, ∫ η, f η * g (ξ - η) ^ 2) = (∫ ξ, f ξ) * ∫ ξ, g ξ ^ 2 at he
  rw [he]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact whole-space free evolution in Fourier variables

The similarity factor and dilation are those of (lin:free-flow). The two
homogeneous energies are estimated separately before extending the action to Y.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFrequencyEnergy (r : ℝ) (f : E → ℂ) : ℝ :=
  ∫ ξ, ‖ξ‖ ^ (2 * r) * ‖f ξ‖ ^ 2

theorem frequency_density_dilation (r R : ℝ) (hR : 0 < R)
    (f : E → ℂ) (ξ : E) :
    ‖ξ‖ ^ (2 * r) * ‖f (R • ξ)‖ ^ 2 =
      R ^ (-(2 * r)) * (‖R • ξ‖ ^ (2 * r) * ‖f (R • ξ)‖ ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
    Real.mul_rpow hR.le (norm_nonneg ξ)]
  have hc : R ^ (-(2 * r)) * R ^ (2 * r) = 1 := by
    rw [← Real.rpow_add hR]
    simp
  calc
    _ = 1 * (‖ξ‖ ^ (2 * r) * ‖f (R • ξ)‖ ^ 2) := by ring
    _ = _ := by rw [← hc]; ring

theorem homogeneousFrequencyEnergy_dilation (r R : ℝ) (hR : 0 < R) (f : E → ℂ) :
    homogeneousFrequencyEnergy r (fun ξ => f (R • ξ)) =
      R ^ (-12 - 2 * r) * homogeneousFrequencyEnergy r f := by
  unfold homogeneousFrequencyEnergy
  simp_rw [frequency_density_dilation r R hR f]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg
    (volume : Measure E) (fun ξ => ‖ξ‖ ^ (2 * r) * ‖f ξ‖ ^ 2) R
    (hR := hR.le), finrank_euclideanSpace_fin]
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
  congr 1
  ring

noncomputable def homogeneousFreePhase (s : ℝ) (ξ : E) : ℂ :=
  Complex.exp ((-(Real.exp s - 1) * ‖ξ‖ ^ 2 : ℝ) * Complex.I)

@[simp] theorem homogeneousFreePhase_norm (s : ℝ) (ξ : E) :
    ‖homogeneousFreePhase s ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem homogeneousFreePhase_temperate (s : ℝ) :
    (homogeneousFreePhase s).HasTemperateGrowth := by
  have hpoly : (fun ξ : E => -(Real.exp s - 1) * ‖ξ‖ ^ 2).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul (Function.hasTemperateGrowth_norm_sq E)
  exact Function.HasTemperateGrowth.comp (g := fun t : ℝ => Complex.exp (t * Complex.I)) OAI.hasTemperateGrowth_exp_mul_I hpoly

noncomputable def homogeneousFreeAmplitude (a b s : ℝ) : ℂ :=
  Complex.exp ((((6 - a) * s : ℝ) : ℂ) + Complex.I * ((b * s : ℝ) : ℂ))

@[simp] theorem homogeneousFreeAmplitude_norm (a b s : ℝ) :
    ‖homogeneousFreeAmplitude a b s‖ = Real.exp ((6 - a) * s) := by
  simp [homogeneousFreeAmplitude, Complex.norm_exp]

/-- Fourier action of e^((-a+ib)s)[e^(i(1-e^-s)Δ)v](e^(-s/2)y). -/
noncomputable def homogeneousFreeFourier (a b s : ℝ) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  homogeneousFreeAmplitude a b s •
    (SchwartzMap.smulLeftCLM ℂ (homogeneousFreePhase s)).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        ((Units.mk0 (Real.exp (s / 2)) (Real.exp_ne_zero _)) •
          ContinuousLinearEquiv.refl ℝ E))

@[simp] theorem homogeneousFreeFourier_apply (a b s : ℝ) (ψ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousFreeFourier a b s ψ ξ =
      homogeneousFreeAmplitude a b s * homogeneousFreePhase s ξ *
        ψ (Real.exp (s / 2) • ξ) := by
  simp only [homogeneousFreeFourier, smul_apply,
    ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply
      (homogeneousFreePhase_temperate s), smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change homogeneousFreeAmplitude a b s *
    (homogeneousFreePhase s ξ * ψ (Real.exp (s / 2) • ξ)) = _
  ring

/-- Each homogeneous order has its exact similarity exponent. -/
theorem homogeneousFreeFourier_energy (a b s r : ℝ) (ψ : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy r (homogeneousFreeFourier a b s ψ) =
      Real.exp ((6 - 2 * a - r) * s) * homogeneousFrequencyEnergy r ψ := by
  have he : homogeneousFrequencyEnergy r (homogeneousFreeFourier a b s ψ) =
      Real.exp ((6 - a) * s) ^ (2 : ℕ) *
        homogeneousFrequencyEnergy r (fun ξ => ψ (Real.exp (s / 2) • ξ)) := by
    unfold homogeneousFrequencyEnergy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [homogeneousFreeFourier_apply, norm_mul, homogeneousFreeAmplitude_norm,
      homogeneousFreePhase_norm, mul_one, mul_pow]
    ring
  rw [he, homogeneousFrequencyEnergy_dilation r _ (Real.exp_pos _)]
  rw [← Real.exp_nat_mul, ← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded whole-space free operators on the exact completion

The Fourier-side Schwartz action extends through a dense map to Y. The bound
for nonnegative time is exactly exp(-a s/2).
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

noncomputable def homogeneousFreeBound (a k s : ℝ) : ℝ :=
  max (Real.exp (-a * s / 2)) (Real.exp ((6 - 2 * a - k) * s / 2))

theorem exp_half_sq (x : ℝ) : Real.exp (x / 2) ^ (2 : ℕ) = Real.exp x := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Group law for the exact whole-space free evolution -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem homogeneousFreeAmplitude_zero (a b : ℝ) :
    homogeneousFreeAmplitude a b 0 = 1 := by
  simp [homogeneousFreeAmplitude]

@[simp] theorem homogeneousFreePhase_zero (ξ : E) : homogeneousFreePhase 0 ξ = 1 := by
  simp [homogeneousFreePhase]

theorem homogeneousFreeAmplitude_add (a b s t : ℝ) :
    homogeneousFreeAmplitude a b (s + t) =
      homogeneousFreeAmplitude a b s * homogeneousFreeAmplitude a b t := by
  unfold homogeneousFreeAmplitude
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem homogeneousFreePhase_add (s t : ℝ) (ξ : E) :
    homogeneousFreePhase (s + t) ξ = homogeneousFreePhase s ξ *
      homogeneousFreePhase t (Real.exp (s / 2) • ξ) := by
  unfold homogeneousFreePhase
  rw [← Complex.exp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_pow, ← Real.exp_nat_mul]
  have he : (2 : ℝ) * (s / 2) = s := by ring
  simp only [Nat.cast_ofNat]
  rw [he, Real.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem homogeneousFreeFourier_zero (a b : ℝ) (ψ : 𝓢(E, ℂ)) :
    homogeneousFreeFourier a b 0 ψ = ψ := by
  ext ξ
  simp

theorem homogeneousFreeFourier_add (a b s t : ℝ) (ψ : 𝓢(E, ℂ)) :
    homogeneousFreeFourier a b (s + t) ψ =
      homogeneousFreeFourier a b s (homogeneousFreeFourier a b t ψ) := by
  ext ξ
  simp only [homogeneousFreeFourier_apply, homogeneousFreeAmplitude_add,
    homogeneousFreePhase_add]
  have he : Real.exp ((s + t) / 2) = Real.exp (t / 2) * Real.exp (s / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, mul_smul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The ordinary Schrödinger multiplier in the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ENNReal ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousSchrodingerPhase (t : ℝ) (ξ : E) : ℂ :=
  Complex.exp ((-t * ‖ξ‖ ^ 2 : ℝ) * Complex.I)

@[simp] theorem homogeneousSchrodingerPhase_norm (t : ℝ) (ξ : E) :
    ‖homogeneousSchrodingerPhase t ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem homogeneousSchrodingerPhase_continuous (t : ℝ) :
    Continuous (homogeneousSchrodingerPhase t) := by
  unfold homogeneousSchrodingerPhase
  fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact homogeneous weights for continuous Fourier convolution -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFourierMagnitude (s : ℝ) (ψ : 𝓢(E, ℂ)) (ξ : E) : ℝ :=
  ‖ξ‖ ^ s * ‖ψ ξ‖

theorem homogeneousFourierMagnitude_nonneg (s : ℝ) (ψ : 𝓢(E, ℂ)) (ξ : E) :
    0 ≤ homogeneousFourierMagnitude s ψ ξ :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)

theorem homogeneousFourierMagnitude_continuous (s : ℝ) (hs : 0 ≤ s) (ψ : 𝓢(E, ℂ)) :
    Continuous (homogeneousFourierMagnitude s ψ) :=
  (continuous_norm.rpow_const (fun _ => Or.inr hs)).mul ψ.continuous.norm

/-- A sum of frequencies costs only the fixed constant `2^s`. -/
theorem homogeneousFrequencyWeight_add_le (s : ℝ) (hs : 0 ≤ s) (ξ η : E) :
    ‖ξ + η‖ ^ s ≤ 2 ^ s * (‖ξ‖ ^ s + ‖η‖ ^ s) := by
  have hn : ‖ξ + η‖ ≤ 2 * max ‖ξ‖ ‖η‖ :=
    (norm_add_le _ _).trans (by linarith [le_max_left ‖ξ‖ ‖η‖, le_max_right ‖ξ‖ ‖η‖])
  calc
    _ ≤ (2 * max ‖ξ‖ ‖η‖) ^ s := Real.rpow_le_rpow (norm_nonneg _) hn hs
    _ = 2 ^ s * max (‖ξ‖ ^ s) (‖η‖ ^ s) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_max (norm_nonneg _) (norm_nonneg _) hs]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (max_le (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_left (by positivity))) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchwartzConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted continuous-frequency convolution on the Schwartz core of Y -/

open MeasureTheory
open scoped SchwartzMap Convolution

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousSchwartzConvolution (ψ φ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ψ φ

theorem positive_integrand_integrable (f g : E → ℝ)
    (hf : Integrable f) (hg : Continuous g) (hgp : ∀ ξ, 0 ≤ g ξ)
    (K : ℝ) (hK : ∀ ξ, g ξ ≤ K) (ξ : E) :
    Integrable (fun η => f η * g (ξ - η)) := by
  apply hf.mul_bdd (c := K) (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ae_of_all _ (fun η => by
    change ‖g (ξ - η)‖ ≤ K
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hgp _)] using hK (ξ - η))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation on the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousSchwartzConjugation : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) :=
  (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ))

@[simp] theorem homogeneousSchwartzConjugation_apply (ψ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousSchwartzConjugation ψ ξ = conj (ψ (-ξ)) := rfl

@[simp] theorem homogeneousSchwartzConjugation_involutive (ψ : 𝓢(E, ℂ)) :
    homogeneousSchwartzConjugation (homogeneousSchwartzConjugation ψ) = ψ := by
  apply SchwartzMap.ext
  intro ξ
  simp

theorem homogeneousSchwartzConjugation_energy (s : ℝ) (ψ : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy s (homogeneousSchwartzConjugation ψ) =
      homogeneousFrequencyEnergy s ψ := by
  unfold homogeneousFrequencyEnergy
  simp only [homogeneousSchwartzConjugation_apply, Complex.norm_conj]
  simpa only [norm_neg] using
    (integral_neg_eq_self (fun ξ : E => ‖ξ‖ ^ (2 * s) * ‖ψ ξ‖ ^ 2) volume)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInvariantSemigroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restriction to the finite-dimensional contour space

A projection commuting with the actual evolution has an invariant range.
Strong continuity therefore gives a matrix generator on that range.
-/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Explicit topological-ring structure for endomorphisms of the projection range. -/
instance projectionRangeEnd_isTopologicalRing (Q : E →L[ℂ] E) :
    IsTopologicalRing (Q.range →L[ℂ] Q.range) :=
  NonUnitalSeminormedRing.toIsTopologicalRing (α := Q.range →L[ℂ] Q.range)

theorem projection_range_invariant (S Q : E →L[ℂ] E)
    (h : Commute S Q) : ∀ x ∈ Q.range, S x ∈ Q.range := by
  rintro x ⟨y, rfl⟩
  refine ⟨S y, ?_⟩
  exact (congrArg (fun L : E →L[ℂ] E => L y) h.eq).symm

noncomputable def projectionSemigroupRestriction (S : ℝ≥0 → E →L[ℂ] E)
    (Q : E →L[ℂ] E) (hcomm : ∀ t, Commute (S t) Q) (t : ℝ≥0) :
    Q.range →L[ℂ] Q.range :=
  (S t).restrict (projection_range_invariant (S t) Q (hcomm t))

@[simp] theorem projectionSemigroupRestriction_apply
    (S : ℝ≥0 → E →L[ℂ] E) (Q : E →L[ℂ] E)
    (hcomm : ∀ t, Commute (S t) Q) (t : ℝ≥0) (x : Q.range) :
    (projectionSemigroupRestriction S Q hcomm t x : E) = S t x := rfl

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousContourGenerator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The generator on the actual contour complement

For the manuscript threshold -1/32, a contracting-plus-finite-rank step
produces a finite-dimensional generator whose eigenvalues are strictly to
the right of that line. The complementary evolution decays exponentially.
-/

open scoped NNReal

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The exact invariant projection, decaying kernel, and finite generator data. -/
def HasFiniteContourGenerator (S : ℝ≥0 → E →L[ℂ] E) : Prop :=
    ∃ Q : E →L[ℂ] E, IsIdempotentElem Q ∧
      FiniteDimensional ℂ (LinearMap.range Q.toLinearMap) ∧
      ∃ hcomm : ∀ s, Commute (S s) Q,
      (∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ s : ℝ≥0, ∀ u, Q u = 0 →
        ‖S s u‖ ≤ D * Real.exp (-δ * (s : ℝ)) * ‖u‖) ∧
      ∃ G : Q.range →L[ℂ] Q.range,
        (∀ s : ℝ≥0, projectionSemigroupRestriction S Q hcomm s =
          NormedSpace.exp ((s : ℝ) • G)) ∧
        ∀ lam : ℂ, ∀ u : Q.range, u ≠ 0 → G u = lam • u → -(1 / 32 : ℝ) < lam.re

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyComponents
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two exact homogeneous energy components

The low and high Sobolev energies are bounded real-linear observations of
the actual weighted Fourier Hilbert space. Their squared norms add to the
full Y norm, with the manuscript's Plancherel normalization.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousSobolevWeight (s : ℝ) (ξ : E) : ℝ :=
  ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * s)

noncomputable def homogeneousSobolevMeasure (s : ℝ) : Measure E :=
  volume.withDensity (fun ξ => ENNReal.ofReal (homogeneousSobolevWeight s ξ))

theorem homogeneousSobolevWeight_nonneg (s : ℝ) (ξ : E) :
    0 ≤ homogeneousSobolevWeight s ξ := by
  unfold homogeneousSobolevWeight
  positivity

theorem continuous_homogeneousSobolevWeight (s : ℝ) (hs : 0 ≤ s) :
    Continuous (homogeneousSobolevWeight s) := by
  exact continuous_const.mul (continuous_norm.rpow_const (fun _ => Or.inr (by positivity)))

theorem l2_norm_sq_integral (μ : Measure E) (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂μ := by
  have h := real_inner_self_eq_norm_sq f
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq] using h.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the exact whole-space free group -/

open Filter MeasureTheory Topology
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartz_polynomial_bound (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, (1 + ‖ξ‖) ^ N * ‖ψ ξ‖ ≤ C := by
  let C := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) ψ
  refine ⟨|C|, abs_nonneg C, fun ξ => ?_⟩
  have h : (1 + ‖ξ‖) ^ N * ‖ψ ξ‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
        (m := (N, 0)) le_rfl le_rfl ψ ξ)
  exact h.trans (le_abs_self C)

theorem schwartz_dilation_polynomial_bound (ψ : 𝓢(E, ℂ)) (N : ℕ)
    (C : ℝ) (hC : ∀ ξ, (1 + ‖ξ‖) ^ N * ‖ψ ξ‖ ≤ C)
    (R : ℝ) (hR : 1 / 2 ≤ R) (ξ : E) :
    (1 + ‖ξ‖) ^ N * ‖ψ (R • ξ)‖ ≤ 2 ^ N * C := by
  have hRp : 0 ≤ R := by linarith
  have hx : 1 + ‖ξ‖ ≤ 2 * (1 + ‖R • ξ‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hRp]
    nlinarith [norm_nonneg ξ]
  calc
    _ ≤ (2 * (1 + ‖R • ξ‖)) ^ N * ‖ψ (R • ξ)‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx N) (norm_nonneg _)
    _ = 2 ^ N * ((1 + ‖R • ξ‖) ^ N * ‖ψ (R • ξ)‖) := by rw [mul_pow]; ring
    _ ≤ 2 ^ N * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)

theorem free_difference_polynomial_bound (a b s : ℝ) (ψ : 𝓢(E, ℂ))
    (N : ℕ) (C : ℝ) (hC : ∀ ξ, (1 + ‖ξ‖) ^ N * ‖ψ ξ‖ ≤ C)
    (hamp : ‖homogeneousFreeAmplitude a b s‖ ≤ 2)
    (hR : 1 / 2 ≤ Real.exp (s / 2)) (ξ : E) :
    (1 + ‖ξ‖) ^ N * ‖homogeneousFreeFourier a b s ψ ξ - ψ ξ‖ ≤
      3 * 2 ^ N * C := by
  have hd := schwartz_dilation_polynomial_bound ψ N C hC _ hR ξ
  have hi := schwartz_dilation_polynomial_bound ψ N C hC 1 (by norm_num) ξ
  simp only [one_smul] at hi
  have hnorm : ‖homogeneousFreeFourier a b s ψ ξ‖ ≤
      2 * ‖ψ (Real.exp (s / 2) • ξ)‖ := by
    rw [homogeneousFreeFourier_apply, norm_mul, norm_mul, homogeneousFreePhase_norm, mul_one]
    exact mul_le_mul_of_nonneg_right hamp (norm_nonneg _)
  calc
    _ ≤ (1 + ‖ξ‖) ^ N *
        (‖homogeneousFreeFourier a b s ψ ξ‖ + ‖ψ ξ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ 2 * ((1 + ‖ξ‖) ^ N * ‖ψ (Real.exp (s / 2) • ξ)‖) +
        (1 + ‖ξ‖) ^ N * ‖ψ ξ‖ := by nlinarith [pow_nonneg (by positivity : 0 ≤ 1 + ‖ξ‖) N]
    _ ≤ 3 * 2 ^ N * C := by linarith

theorem polynomial_bound_square (N : ℕ) (D : ℝ) (_hD : 0 ≤ D)
    (ξ : E) (v : ℂ) (hv : (1 + ‖ξ‖) ^ N * ‖v‖ ≤ D) :
    ‖v‖ ^ 2 ≤ D ^ 2 * (1 + ‖ξ‖) ^ (-(N : ℝ)) := by
  let P := (1 + ‖ξ‖) ^ N
  have hP : 1 ≤ P := one_le_pow₀ (by
    change (1 : ℝ) ≤ 1 + ‖ξ‖
    exact le_add_of_nonneg_right (norm_nonneg ξ))
  have hPn : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hs : (P * ‖v‖) ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hPn.le (norm_nonneg _)) hv 2
  have hsmall : P * ‖v‖ ^ 2 ≤ D ^ 2 := by
    have hp : P ≤ P ^ 2 := by nlinarith
    have hv2 := sq_nonneg ‖v‖
    nlinarith
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact (le_mul_inv_iff₀ hPn).mpr (by simpa only [mul_comm] using hsmall)

theorem continuous_homogeneousFreeFourier_coordinate (a b : ℝ)
    (ψ : 𝓢(E, ℂ)) (ξ : E) :
    Continuous (fun s : ℝ => homogeneousFreeFourier a b s ψ ξ) := by
  simp only [homogeneousFreeFourier_apply]
  have hA : Continuous (homogeneousFreeAmplitude a b) := by
    unfold homogeneousFreeAmplitude
    fun_prop
  have hP : Continuous (fun s => homogeneousFreePhase s ξ) := by
    unfold homogeneousFreePhase
    fun_prop
  exact (hA.mul hP).mul (ψ.continuous.comp ((Real.continuous_exp.comp
    (continuous_id.div_const 2)).smul continuous_const))

theorem continuous_homogeneousFreeBound (a k : ℝ) : Continuous (homogeneousFreeBound a k) := by
  unfold homogeneousFreeBound
  fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeightedDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exponential time weights for whole-space inhomogeneous evolution -/

open Set MeasureTheory

namespace DefocusingNLS

theorem homogeneous_integral_exp_Icc (η t : ℝ) (hη : 0 < η) (ht : 0 ≤ t) :
    (∫ τ in Icc 0 t, Real.exp (η * τ)) = η⁻¹ * (Real.exp (η * t) - 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hη.ne', integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOrderedDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered Cartesian derivatives and the high homogeneous energy

The sum over all ordered k-tuples of Cartesian directions is exactly the
Fourier weight |ξ|^(2k). This supplies the high-energy interpretation needed
to apply one pointwise principal potential to each derivative component.
-/

open MeasureTheory LineDeriv
open scoped SchwartzMap FourierTransform LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousOrderedDerivative (N : ℕ) (j : Fin N → Fin 12)
    (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  ∂^{fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i)} f

theorem integrable_schwartz_norm_sq (f : 𝓢(E, ℂ)) :
    Integrable (fun x => ‖f x‖ ^ 2) :=
  (f.memLp 2).integrable_norm_pow (p := 2) (by norm_num)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical ordered derivatives on the faithful Y completion

Each ordered top derivative is a bounded map into physical L², with norm at
most one. On the dense Schwartz domain it is the usual Cartesian derivative.
-/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousOrderedDerivativeL2 (N : ℕ) (j : Fin N → Fin 12) :
    𝓢(E, ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap.comp
    (iteratedLineDerivOpCLM ℂ 𝓢(E, ℂ)
      (fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i))).toLinearMap

theorem homogeneousOrderedDerivativeL2_norm_sq (N : ℕ) (j : Fin N → Fin 12)
    (f : 𝓢(E, ℂ)) :
    ‖homogeneousOrderedDerivativeL2 N j f‖ ^ 2 =
      ∫ x : E, ‖homogeneousOrderedDerivative N j f x‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (homogeneousOrderedDerivativeL2 N j f)
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp (homogeneousOrderedDerivative N j f) 2 volume] with x hx
  change inner ℝ ((homogeneousOrderedDerivative N j f).toLp 2 volume x)
    ((homogeneousOrderedDerivative N j f).toLp 2 volume x) = _
  rw [hx, real_inner_self_eq_norm_sq]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact twelve-dimensional polar L² realization

The surface measure is the Haar-induced (unnormalized) sphere measure, and
its radial partner is r^11 dr.  This transfers the already constructed
physical derivatives, without making an additional regularity assumption.
-/

open MeasureTheory Set

namespace DefocusingNLS

abbrev PhysicalUnitSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 12)) 1
abbrev PhysicalPositiveRadius := Ioi (0 : ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTruncatedNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The bounded polynomial truncation used in the positive radial Dirichlet problem. -/

open Set
namespace DefocusingNLS

theorem unit_interval_power_difference (p : ℕ) (x y : ℝ)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ‖x^p-y^p‖ ≤ (p : ℝ)*‖x-y‖ := by
  have hm : max |x| |y| ≤ 1 := by
    rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
    exact max_le hx.2 hy.2
  have hp : max |x| |y|^(p-1) ≤ 1 :=
    pow_le_one₀ ((abs_nonneg x).trans (le_max_left _ _)) hm
  calc
    ‖x^p-y^p‖ ≤ |x-y| * (p : ℝ)*max |x| |y|^(p-1) := abs_pow_sub_pow_le x y p
    _ ≤ |x-y| * (p : ℝ)*1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (p : ℝ)*‖x-y‖ := by rw [Real.norm_eq_abs]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpliceDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Matching real derivatives across the two interfaces of a radial barrier. -/

open Set Filter Topology
namespace DefocusingNLS

noncomputable def radialSplice (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ c then f x else g x

theorem hasDerivAt_radialSplice_left (c x d : ℝ) (f g : ℝ → ℝ)
    (hx : x < c) (hf : HasDerivAt f d x) : HasDerivAt (radialSplice c f g) d x := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact ite_eq_left ht.le

theorem hasDerivAt_radialSplice_right (c x d : ℝ) (f g : ℝ → ℝ)
    (hx : c < x) (hg : HasDerivAt g d x) : HasDerivAt (radialSplice c f g) d x := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact ite_eq_right ht.not_ge

theorem hasDerivAt_radialSplice_at (c d : ℝ) (f g : ℝ → ℝ)
    (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) (hfg : f c=g c) :
    HasDerivAt (radialSplice c f g) d c := by
  have hl : HasDerivWithinAt (radialSplice c f g) d (Iic c) c := by
    apply hf.hasDerivWithinAt.congr
    · intro t ht
      exact ite_eq_left ht
    · exact ite_eq_left le_rfl
  have hr : HasDerivWithinAt (radialSplice c f g) d (Ici c) c := by
    apply hg.hasDerivWithinAt.congr
    · intro t ht
      change c ≤ t at ht
      rcases ht.eq_or_lt with he | he
      · subst t
        simpa only [radialSplice,ite_eq_left le_rfl] using hfg
      · exact ite_eq_right he.not_ge
    · simpa only [radialSplice,ite_eq_left le_rfl] using hfg
  have h := hl.union hr
  rw [Iic_union_Ici] at h
  exact h.hasDerivAt (by simp)

theorem hasDerivAt_radialSplice (c : ℝ) (f g df dg : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (hv : f c=g c) (hd : df c=dg c) (x : ℝ) :
    HasDerivAt (radialSplice c f g) (radialSplice c df dg x) x := by
  rcases lt_trichotomy x c with hx | hxc | hx
  · simpa only [radialSplice,ite_eq_left hx.le] using hasDerivAt_radialSplice_left c x (df x) f g hx (hf x)
  · subst x
    simp only [radialSplice,ite_eq_left le_rfl]
    exact hasDerivAt_radialSplice_at c (df c) f g (hf c) (hd.symm ▸ hg c) hv
  · simpa only [radialSplice,ite_eq_right hx.not_ge] using hasDerivAt_radialSplice_right c x (dg x) f g hx (hg x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPotentialDifference
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative dependence of the actual inner potential on its amplitude. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radial_unit_square_difference (x y D : ℝ) (hD : 0 ≤ D)
    (hx : x ∈ Icc (999/1000 : ℝ) 1) (hy : y ∈ Icc (999/1000 : ℝ) 1)
    (hxy : |x-y| ≤ D) : |x^2-y^2| ≤ 2*D := by
  have he : x^2-y^2=(x-y)*(x+y) := by ring
  rw [he,abs_mul,abs_of_nonneg (by linarith [hx.1,hy.1] : 0 ≤ x+y)]
  have h := mul_le_mul hxy (by linarith [hx.2,hy.2] : x+y ≤ 2)
    (by linarith [hx.1,hy.1] : 0 ≤ x+y) hD
  linarith

theorem radial_velocity_quotient_difference (c u v x y D : ℝ) (hD : 0 ≤ D)
    (hc : c ∈ Icc 0 6) (hv : v ∈ Icc 0 (1/12 : ℝ))
    (hx : x ∈ Icc (999/1000 : ℝ) 1) (hy : y ∈ Icc (999/1000 : ℝ) 1)
    (huv : |u-v| ≤ D/6) (hxy : |x^2-y^2| ≤ 2*D) :
    |c*u/x^2-c*v/y^2| ≤ 3*D := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hxs : (9/10 : ℝ) ≤ x^2 := by nlinarith [hx.1]
  have hys : (9/10 : ℝ) ≤ y^2 := by nlinarith [hy.1]
  have hys1 : y^2 ≤ 1 := by nlinarith [hy.1,hy.2]
  have hden : (2/3 : ℝ) ≤ x^2*y^2 := by
    have h := mul_le_mul hxs hys (by norm_num : (0 : ℝ) ≤ 9/10) (sq_nonneg x)
    nlinarith
  have h1 : |(u-v)*y^2| ≤ D/6 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
    have h := mul_le_mul huv hys1 (sq_nonneg y) (by positivity : 0 ≤ D/6)
    simpa only [mul_one] using h
  have h2 : |v*(y^2-x^2)| ≤ D/6 := by
    rw [abs_mul,abs_of_nonneg hv.1,abs_sub_comm]
    have h := mul_le_mul hv.2 hxy (abs_nonneg (x^2-y^2)) (by norm_num : (0 : ℝ) ≤ 1/12)
    linarith
  have hn : |c*((u-v)*y^2+v*(y^2-x^2))| ≤ 2*D := by
    rw [abs_mul,abs_of_nonneg hc.1]
    have hs := (abs_add_le ((u-v)*y^2) (v*(y^2-x^2))).trans (add_le_add h1 h2)
    have h := mul_le_mul hc.2 hs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
    linarith
  have he : c*u/x^2-c*v/y^2=
      c*((u-v)*y^2+v*(y^2-x^2))/(x^2*y^2) := by
    field_simp
    ring
  rw [he,abs_div,abs_of_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
  apply (div_le_iff₀ (by positivity : 0 < x^2*y^2)).2
  have h := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 3*D)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMinimumPrinciple
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The minimum principle on a twelve-dimensional radial ball. -/

open Set Filter Topology
namespace DefocusingNLS

theorem radial_local_min_second_nonneg (f : ℝ → ℝ) (x : ℝ)
    (hf : ContinuousAt f x) (hmin : IsLocalMin f x) :
    0 ≤ deriv (deriv f) x := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hmin,hmax] with y hy hy'
    exact le_antisymm hy' hy
  have hz := heq.deriv.deriv_eq
  have hc : deriv (fun _ : ℝ => f x) = fun _ => 0 := by
    funext y
    simp only [deriv_const]
  rw [hc,deriv_const] at hz
  linarith

theorem radial_minimum_principle_drift (R lo : ℝ) (hR : 0 < R)
    (B : ℝ → ℝ) (hB : ∀ r ∈ Ioo 0 R, 0 < B r) (A : ℝ → ℝ)
    (hA : Differentiable ℝ A) (hzero : deriv A 0=0) (hboundary : lo ≤ A R)
    (hLap : ∀ r ∈ Ioo 0 R, A r < lo →
      deriv (deriv A) r+B r*deriv A r ≤ 0) :
    ∀ r ∈ Icc 0 R, lo ≤ A r := by
  by_contra! hbad
  obtain ⟨r,hr,hrlo⟩ := hbad
  let ε := (lo-A r)/(2*(R+1))
  have hε : 0 < ε := by dsimp only [ε] <;> positivity
  have heq : ε*(2*(R+1))=lo-A r := by
    dsimp only [ε]
    field_simp [ne_of_gt (show 0 < R+1 by linarith)]
  let F : ℝ → ℝ := fun t => A t+ε*(R-t)
  have hF : Continuous F := hA.continuous.add (continuous_const.mul (continuous_const.sub continuous_id))
  have hFr : F r < lo := by
    dsimp only [F]
    nlinarith [mul_nonneg hε.le hr.1]
  have hd (t : ℝ) : HasDerivAt F (deriv A t-ε) t := by
    convert! (hA t).hasDerivAt.add (((hasDerivAt_id t).const_sub R).const_mul ε) using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hdd (t : ℝ) : deriv (deriv F) t=deriv (deriv A) t := by
    rw [show deriv F=fun s => deriv A s-ε from funext (fun s => (hd s).deriv)]
    exact deriv_sub_const ε
  obtain ⟨c,hc,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 hR.le) hF.continuousOn
  have hcm : F c < lo := (hmin hr).trans_lt hFr
  have hcR : c < R := by
    apply lt_of_le_of_ne hc.2
    intro he
    subst c
    simp only [F,sub_self,mul_zero,add_zero] at hcm
    exact hcm.not_ge hboundary
  have hc0 : 0 < c := by
    apply lt_of_le_of_ne hc.1
    intro he
    have hc_eq : c=0 := he.symm
    subst c
    have hdir : R-0 ∈ posTangentConeAt (Icc 0 R) 0 :=
      sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hR.le ▸ Subset.rfl)
    have hnonneg : 0 ≤ (deriv A 0-ε)*(R-0) := by
      simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,mul_comm]
        using! hmin.localize.hasFDerivWithinAt_nonneg (hd 0).hasDerivWithinAt hdir
    rw [hzero] at hnonneg
    nlinarith
  have hlocal : IsLocalMin F c := hmin.isLocalMin (Icc_mem_nhds hc0 hcR)
  have hz : deriv A c=ε := by
    have hz := hlocal.deriv_eq_zero
    rw [(hd c).deriv] at hz
    linarith
  have hAc : A c < lo := by
    have hp : 0 ≤ ε*(R-c) := mul_nonneg hε.le (sub_nonneg.2 hc.2)
    dsimp only [F] at hcm
    linarith
  have hineq := hLap c ⟨hc0,hcR⟩ hAc
  rw [hz] at hineq
  have hsecond := radial_local_min_second_nonneg F c hF.continuousAt hlocal
  rw [hdd] at hsecond
  have hp : 0 < B c*ε := mul_pos (hB c ⟨hc0,hcR⟩) hε
  linarith

theorem radial_minimum_principle (R lo : ℝ) (hR : 0 < R) (A : ℝ → ℝ)
    (hA : Differentiable ℝ A) (hzero : deriv A 0=0) (hboundary : lo ≤ A R)
    (hLap : ∀ r ∈ Ioo 0 R, A r < lo →
      deriv (deriv A) r+11/r*deriv A r ≤ 0) :
    ∀ r ∈ Icc 0 R, lo ≤ A r :=
  radial_minimum_principle_drift R lo hR (fun r => 11/r)
    (fun r hr => div_pos (by norm_num) hr.1) A hA hzero hboundary hLap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLinearComparison
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Comparison for the small-ball operator `-Δ-V+q`, using a positive Gaussian. -/

open Set
namespace DefocusingNLS

theorem radialGaussian_hasDerivAt (r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t^2/24))
      ((r/12)*Real.exp (r^2/24)) r := by
  convert! (((hasDerivAt_id r).pow 2).div_const 24).exp using 1
  all_goals try with_reducible_and_instances rfl
  simp only [Pi.pow_apply,id_eq]
  ring

theorem radialGaussian_product_deriv (u : ℝ → ℝ) (hu : Differentiable ℝ u) (r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t^2/24)*u t)
      (Real.exp (r^2/24)*(deriv u r+r/12*u r)) r := by
  convert! (radialGaussian_hasDerivAt r).mul (hu r).hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem radialGaussian_operator_identity (u : ℝ → ℝ) (hu : Differentiable ℝ u)
    (r : ℝ) (hr : r ≠ 0) (hdu : DifferentiableAt ℝ (deriv u) r) :
    let w := fun t : ℝ => Real.exp (t^2/24)*u t
    deriv (deriv w) r+(11/r-r/6)*deriv w r=
      Real.exp (r^2/24)*(deriv (deriv u) r+11/r*deriv u r+(1-r^2/144)*u r) := by
  let w := fun t : ℝ => Real.exp (t^2/24)*u t
  have hw : deriv w=fun t => Real.exp (t^2/24)*(deriv u t+t/12*u t) :=
    funext (fun t => (radialGaussian_product_deriv u hu t).deriv)
  have hD := hdu.hasDerivAt.add (((hasDerivAt_id r).div_const 12).mul (hu r).hasDerivAt)
  have hDD := ((radialGaussian_hasDerivAt r).mul hD).deriv
  change deriv (fun t => Real.exp (t^2/24)*(deriv u t+t/12*u t)) r=
    (r/12*Real.exp (r^2/24))*(deriv u r+r/12*u r)+
      Real.exp (r^2/24)*(deriv (deriv u) r+(1/12*u r+r/12*deriv u r)) at hDD
  change deriv (deriv w) r+(11/r-r/6)*deriv w r=_
  rw [hw,hDD]
  dsimp only
  field_simp [hr]
  ring

theorem radial_linear_comparison (R : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (u V q : ℝ → ℝ) (hu : Differentiable ℝ u)
    (hdu : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (hu0 : deriv u 0=0) (huR : 0 ≤ u R)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hOp : ∀ r ∈ Ioo 0 R,
      0 ≤ -deriv (deriv u) r-11/r*deriv u r+(q r-V r)*u r) :
    ∀ r ∈ Icc 0 R, 0 ≤ u r := by
  let w := fun t : ℝ => Real.exp (t^2/24)*u t
  have hw : Differentiable ℝ w := fun r => (radialGaussian_product_deriv u hu r).differentiableAt
  have hw0 : deriv w 0=0 := by
    rw [(radialGaussian_product_deriv u hu 0).deriv,hu0]
    norm_num
  have hwR : 0 ≤ w R := mul_nonneg (Real.exp_pos _).le huR
  have hB : ∀ r ∈ Ioo 0 R, 0 < 11/r-r/6 := by
    intro r hr
    have hrsq : r^2 ≤ 11 := ((sq_le_sq₀ hr.1.le hR.le).2 hr.2.le).trans hR2
    apply sub_pos.mpr
    apply (lt_div_iff₀ hr.1).2
    nlinarith
  have hLap : ∀ r ∈ Ioo 0 R, w r < 0 →
      deriv (deriv w) r+(11/r-r/6)*deriv w r ≤ 0 := by
    intro r hr hwr
    rw [radialGaussian_operator_identity u hu r hr.1.ne' (hdu r hr)]
    have hur : u r < 0 := by
      by_contra! hu0
      exact (not_lt_of_ge (mul_nonneg (Real.exp_pos _).le hu0)) hwr
    have hrsq : r^2 ≤ 11 := ((sq_le_sq₀ hr.1.le hR.le).2 hr.2.le).trans hR2
    have hc : 0 < q r-V r+1-r^2/144 := by linarith [hq r hr,hV r hr]
    have hn := mul_neg_of_pos_of_neg hc hur
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    linarith [hOp r hr]
  have hpos := radial_minimum_principle_drift R 0 hR (fun r => 11/r-r/6)
    hB w hw hw0 hwR hLap
  intro r hr
  exact nonneg_of_mul_nonneg_right (hpos r hr) (Real.exp_pos (r^2/24))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPowerSlope
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive polynomial divided difference in the scalar comparison equation. -/

open Finset
namespace DefocusingNLS

def radialPowerSlope (p : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ range p, x^i*y^(p-1-i)

theorem radialPowerSlope_identity (p : ℕ) (x y : ℝ) :
    radialPowerSlope p x y*(x-y)=x^p-y^p := geom_sum₂_mul x y p

theorem radialPowerSlope_nonneg (p : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ radialPowerSlope p x y := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

theorem radialPowerSlope_lower (p : ℕ) (b x y : ℝ)
    (hb : 0 ≤ b) (hx : b ≤ x) (hy : b ≤ y) :
    (p : ℝ)*b^(p-1) ≤ radialPowerSlope p x y := by
  have he : (p : ℝ)*b^(p-1)=∑ _i ∈ range p, b^(p-1) := by simp
  rw [he]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ p-1 := by have := mem_range.1 hi; omega
  calc
    b^(p-1)=b^i*b^(p-1-i) := by rw [← pow_add]; congr 1; omega
    _ ≤ x^i*y^(p-1-i) := mul_le_mul (pow_le_pow_left₀ hb hx _) (pow_le_pow_left₀ hb hy _)
      (pow_nonneg hb _) (pow_nonneg (hb.trans hx) _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarComparison
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Order and uniqueness for the nonlinear scalar inner problem. -/

open Set
namespace DefocusingNLS

theorem radial_scalar_sub_super_comparison (p : ℕ) (R : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (A B V : ℝ → ℝ) (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hDB : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv B) r)
    (hA0 : deriv A 0=0) (hB0 : deriv B 0=0) (hboundary : A R ≤ B R)
    (hAN : ∀ r ∈ Icc 0 R, 0 ≤ A r) (hBN : ∀ r ∈ Icc 0 R, 0 ≤ B r)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hAE : ∀ r ∈ Ioo 0 R, -deriv (deriv A) r-11/r*deriv A r+(A r)^p≤V r*A r)
    (hBE : ∀ r ∈ Ioo 0 R, -deriv (deriv B) r-11/r*deriv B r+(B r)^p≥V r*B r) :
    ∀ r ∈ Icc 0 R, A r ≤ B r := by
  let d := B-A
  let q := fun r => radialPowerSlope p (B r) (A r)
  have hd : Differentiable ℝ d := hB.sub hA
  have hd1 : deriv d=fun r => deriv B r-deriv A r := by
    funext r
    exact ((hB r).hasDerivAt.sub (hA r).hasDerivAt).deriv
  have hdd (r : ℝ) (hr : r ∈ Ioo 0 R) :
      deriv (deriv d) r=deriv (deriv B) r-deriv (deriv A) r := by
    rw [hd1]
    exact ((hDB r hr).hasDerivAt.sub (hDA r hr).hasDerivAt).deriv
  have hdreg : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv d) r := by
    intro r hr
    rw [hd1]
    exact (hDB r hr).sub (hDA r hr)
  have hd0 : deriv d 0=0 := by rw [hd1]; change deriv B 0-deriv A 0=0; rw [hB0,hA0,sub_self]
  have hdR : 0 ≤ d R := sub_nonneg.2 hboundary
  have hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r := by
    intro r hr
    exact radialPowerSlope_nonneg p _ _ (hBN r ⟨hr.1.le,hr.2.le⟩) (hAN r ⟨hr.1.le,hr.2.le⟩)
  have hOp : ∀ r ∈ Ioo 0 R,
      0 ≤ -deriv (deriv d) r-11/r*deriv d r+(q r-V r)*d r := by
    intro r hr
    rw [hdd r hr,hd1]
    change 0 ≤ -(deriv (deriv B) r-deriv (deriv A) r)-11/r*(deriv B r-deriv A r)+
      (q r-V r)*(B r-A r)
    have hpow := radialPowerSlope_identity p (B r) (A r)
    change q r*(B r-A r)=(B r)^p-(A r)^p at hpow
    nlinarith [hAE r hr,hBE r hr]
  have hpos := radial_linear_comparison R hR hR2 d V q hd hdreg hd0 hdR hV hq hOp
  intro r hr
  exact sub_nonneg.1 (hpos r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmoothRamp
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A twice differentiable replacement for the squared positive part in core/shell barriers. -/

namespace DefocusingNLS

noncomputable def radialRampInner (δ : ℝ) : ℝ → ℝ :=
  radialSplice δ (fun t => t^3/(3*δ)) (fun t => t^2-δ*t+δ^2/3)

noncomputable def radialRampInnerD (δ : ℝ) : ℝ → ℝ :=
  radialSplice δ (fun t => t^2/δ) (fun t => 2*t-δ)

noncomputable def radialRampInnerDD (δ : ℝ) : ℝ → ℝ :=
  radialSplice δ (fun t => 2*t/δ) (fun _ => 2)

noncomputable def radialSmoothRamp (δ : ℝ) : ℝ → ℝ :=
  radialSplice 0 (fun _ => 0) (radialRampInner δ)

noncomputable def radialSmoothRampD (δ : ℝ) : ℝ → ℝ :=
  radialSplice 0 (fun _ => 0) (radialRampInnerD δ)

noncomputable def radialSmoothRampDD (δ : ℝ) : ℝ → ℝ :=
  radialSplice 0 (fun _ => 0) (radialRampInnerDD δ)

theorem hasDerivAt_radialRampInner (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (radialRampInner δ) (radialRampInnerD δ x) x := by
  apply hasDerivAt_radialSplice
  · intro t
    convert! ((hasDerivAt_id t).pow 3).div_const (3*δ) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
    field_simp
  · intro t
    convert! (((hasDerivAt_id t).pow 2).sub ((hasDerivAt_id t).const_mul δ)).add_const (δ^2/3) using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  · field_simp
    ring
  · field_simp
    ring

theorem hasDerivAt_radialRampInnerD (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (radialRampInnerD δ) (radialRampInnerDD δ x) x := by
  apply hasDerivAt_radialSplice
  · intro t
    convert! ((hasDerivAt_id t).pow 2).div_const δ using 1
    all_goals try with_reducible_and_instances rfl
    norm_num
  · intro t
    convert! ((hasDerivAt_id t).const_mul 2).sub_const δ using 1
    all_goals try with_reducible_and_instances rfl
    simp only [mul_one]
  · field_simp
    ring
  · field_simp

theorem hasDerivAt_radialSmoothRamp (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (radialSmoothRamp δ) (radialSmoothRampD δ x) x := by
  apply hasDerivAt_radialSplice
  · intro t
    exact hasDerivAt_const t 0
  · exact hasDerivAt_radialRampInner δ hδ
  · simp only [radialRampInner,radialSplice,ite_eq_left hδ.le,zero_pow (by omega : (3 : ℕ) ≠ 0),
      zero_div]
  · simp only [radialRampInnerD,radialSplice,ite_eq_left hδ.le,zero_pow (by omega : (2 : ℕ) ≠ 0),
      zero_div]

theorem hasDerivAt_radialSmoothRampD (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (radialSmoothRampD δ) (radialSmoothRampDD δ x) x := by
  apply hasDerivAt_radialSplice
  · intro t
    exact hasDerivAt_const t 0
  · exact hasDerivAt_radialRampInnerD δ hδ
  · simp only [radialRampInnerD,radialSplice,ite_eq_left hδ.le,zero_pow (by omega : (2 : ℕ) ≠ 0),
      zero_div]
  · simp only [radialRampInnerDD,radialSplice,ite_eq_left hδ.le,mul_zero,zero_div]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmoothRampBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounds for the smoothed core/shell transition used in the inner fixed point. -/

namespace DefocusingNLS

theorem radialSmoothRamp_bounds (δ : ℝ) (hδ : 0 < δ) (x : ℝ) :
    0 ≤ radialSmoothRamp δ x ∧ radialSmoothRamp δ x ≤ (max x 0)^2 ∧
    0 ≤ radialSmoothRampD δ x ∧ radialSmoothRampD δ x ≤ 2*max x 0 ∧
    0 ≤ radialSmoothRampDD δ x ∧ radialSmoothRampDD δ x ≤ 2 := by
  by_cases hx : x ≤ 0
  · simp only [radialSmoothRamp,radialSmoothRampD,radialSmoothRampDD,radialSplice,
      ite_eq_left hx,max_eq_right hx]
    norm_num
  · have hx0 : 0 < x := lt_of_not_ge hx
    by_cases hxd : x ≤ δ
    · simp only [radialSmoothRamp,radialSmoothRampD,radialSmoothRampDD,
        radialRampInner,radialRampInnerD,radialRampInnerDD,radialSplice,
        ite_eq_right hx,ite_eq_left hxd,max_eq_left hx0.le]
      refine ⟨by positivity,?_,by positivity,?_,by positivity,?_⟩
      · apply (div_le_iff₀ (by positivity : 0 < 3*δ)).2
        nlinarith [mul_le_mul_of_nonneg_right hxd (sq_nonneg x)]
      · apply (div_le_iff₀ hδ).2
        nlinarith [mul_le_mul_of_nonneg_right hxd hx0.le]
      · apply (div_le_iff₀ hδ).2
        linarith
    · have hdx : δ < x := lt_of_not_ge hxd
      simp only [radialSmoothRamp,radialSmoothRampD,radialSmoothRampDD,
        radialRampInner,radialRampInnerD,radialRampInnerDD,radialSplice,
        ite_eq_right hx,ite_eq_right hxd,max_eq_left hx0.le]
      have hprod : δ^2 ≤ δ*x := by nlinarith [mul_le_mul_of_nonneg_left hdx.le hδ.le]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right hdx.le hx0.le,sq_nonneg δ]
      · refine ⟨?_,?_,?_,by norm_num,by norm_num⟩ <;> nlinarith

theorem monotone_radialSmoothRamp (δ : ℝ) (hδ : 0 < δ) :
    Monotone (radialSmoothRamp δ) := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (hasDerivAt_radialSmoothRamp δ hδ x).differentiableAt
  · intro x
    rw [(hasDerivAt_radialSmoothRamp δ hδ x).deriv]
    exact (radialSmoothRamp_bounds δ hδ x).2.2.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmoothBarrier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Explicit twice differentiable barriers for the scalar inner problem. -/

open Set
namespace DefocusingNLS

noncomputable def radialLowerBarrier (δ c m r : ℝ) : ℝ :=
  m-radialSmoothRamp δ (r-c)/50

noncomputable def radialInverseBarrier (δ c R a r : ℝ) : ℝ :=
  a+radialSmoothRamp δ (R-c)-radialSmoothRamp δ (r-c)

theorem hasDerivAt_radialRamp_shift (δ c r : ℝ) (hδ : 0 < δ) :
    HasDerivAt (fun t => radialSmoothRamp δ (t-c)) (radialSmoothRampD δ (r-c)) r := by
  convert! (hasDerivAt_radialSmoothRamp δ hδ (r-c)).comp r ((hasDerivAt_id r).sub_const c) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [mul_one]

theorem hasDerivAt_radialRampD_shift (δ c r : ℝ) (hδ : 0 < δ) :
    HasDerivAt (fun t => radialSmoothRampD δ (t-c)) (radialSmoothRampDD δ (r-c)) r := by
  convert! (hasDerivAt_radialSmoothRampD δ hδ (r-c)).comp r ((hasDerivAt_id r).sub_const c) using 1
  all_goals try with_reducible_and_instances rfl
  simp only [mul_one]

theorem hasDerivAt_radialLowerBarrier (δ c m r : ℝ) (hδ : 0 < δ) :
    HasDerivAt (radialLowerBarrier δ c m) (-radialSmoothRampD δ (r-c)/50) r := by
  convert! ((hasDerivAt_radialRamp_shift δ c r hδ).div_const 50).const_sub m using 1
  all_goals try with_reducible_and_instances rfl
  ring

theorem radialLowerBarrier_laplacian (δ c m r : ℝ) (hδ : 0 < δ) :
    -deriv (deriv (radialLowerBarrier δ c m)) r-11/r*deriv (radialLowerBarrier δ c m) r=
      (radialSmoothRampDD δ (r-c)+11/r*radialSmoothRampD δ (r-c))/50 := by
  have hd : deriv (radialLowerBarrier δ c m)=fun t => -radialSmoothRampD δ (t-c)/50 :=
    funext (fun t => (hasDerivAt_radialLowerBarrier δ c m t hδ).deriv)
  have hdd := ((hasDerivAt_radialRampD_shift δ c r hδ).neg.div_const 50).deriv
  change deriv (fun t => -radialSmoothRampD δ (t-c)/50) r= -radialSmoothRampDD δ (r-c)/50 at hdd
  rw [hd,hdd]
  dsimp only
  ring

theorem hasDerivAt_radialInverseBarrier (δ c R a r : ℝ) (hδ : 0 < δ) :
    HasDerivAt (radialInverseBarrier δ c R a) (-radialSmoothRampD δ (r-c)) r := by
  exact (hasDerivAt_radialRamp_shift δ c r hδ).const_sub _

theorem radialInverseBarrier_laplacian (δ c R a r : ℝ) (hδ : 0 < δ) :
    -deriv (deriv (radialInverseBarrier δ c R a)) r-11/r*deriv (radialInverseBarrier δ c R a) r=
      radialSmoothRampDD δ (r-c)+11/r*radialSmoothRampD δ (r-c) := by
  have hd : deriv (radialInverseBarrier δ c R a)=fun t => -radialSmoothRampD δ (t-c) :=
    funext (fun t => (hasDerivAt_radialInverseBarrier δ c R a t hδ).deriv)
  have hdd := (hasDerivAt_radialRampD_shift δ c r hδ).neg.deriv
  change deriv (fun t => -radialSmoothRampD δ (t-c)) r= -radialSmoothRampDD δ (r-c) at hdd
  rw [hd,hdd]
  dsimp only
  ring

theorem radialInverseBarrier_boundary (δ c R a : ℝ) : radialInverseBarrier δ c R a R=a := by
  unfold radialInverseBarrier
  ring

theorem radialInverseBarrier_bounds (δ c R a : ℝ) (hδ : 0 < δ) (hcR : c ≤ R)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    a ≤ radialInverseBarrier δ c R a r ∧
      radialInverseBarrier δ c R a r ≤ a+(R-c)^2 := by
  have hmono := monotone_radialSmoothRamp δ hδ (sub_le_sub_right hr.2 c)
  have hramp := radialSmoothRamp_bounds δ hδ (r-c)
  have hR := (radialSmoothRamp_bounds δ hδ (R-c)).2.1
  rw [max_eq_left (sub_nonneg.2 hcR)] at hR
  unfold radialInverseBarrier
  constructor <;> linarith [hramp.1]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmoothBarrierRegular
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regularity and exact flat/quadratic pieces of the radial barriers. -/

namespace DefocusingNLS

theorem radialSmoothRamp_flat (δ x : ℝ) (hx : x ≤ 0) :
    radialSmoothRamp δ x=0 ∧ radialSmoothRampD δ x=0 ∧ radialSmoothRampDD δ x=0 := by
  simp only [radialSmoothRamp,radialSmoothRampD,radialSmoothRampDD,radialSplice,ite_eq_left hx,and_self]

theorem radialSmoothRamp_quadratic (δ x : ℝ) (hδ : 0 < δ) (hx : δ < x) :
    radialSmoothRamp δ x=x^2-δ*x+δ^2/3 ∧
    radialSmoothRampD δ x=2*x-δ ∧ radialSmoothRampDD δ x=2 := by
  simp only [radialSmoothRamp,radialSmoothRampD,radialSmoothRampDD,
    radialRampInner,radialRampInnerD,radialRampInnerDD,radialSplice,
    ite_eq_right (not_le_of_gt (hδ.trans hx)),ite_eq_right (not_le_of_gt hx),and_self]

theorem differentiable_radialLowerBarrier (δ c m : ℝ) (hδ : 0 < δ) :
    Differentiable ℝ (radialLowerBarrier δ c m) :=
  fun r => (hasDerivAt_radialLowerBarrier δ c m r hδ).differentiableAt

theorem differentiable_deriv_radialLowerBarrier (δ c m : ℝ) (hδ : 0 < δ) :
    Differentiable ℝ (deriv (radialLowerBarrier δ c m)) := by
  have hd : deriv (radialLowerBarrier δ c m)=fun r => -radialSmoothRampD δ (r-c)/50 :=
    funext (fun r => (hasDerivAt_radialLowerBarrier δ c m r hδ).deriv)
  rw [hd]
  exact fun r => ((hasDerivAt_radialRampD_shift δ c r hδ).neg.div_const 50).differentiableAt

theorem differentiable_radialInverseBarrier (δ c R a : ℝ) (hδ : 0 < δ) :
    Differentiable ℝ (radialInverseBarrier δ c R a) :=
  fun r => (hasDerivAt_radialInverseBarrier δ c R a r hδ).differentiableAt

theorem differentiable_deriv_radialInverseBarrier (δ c R a : ℝ) (hδ : 0 < δ) :
    Differentiable ℝ (deriv (radialInverseBarrier δ c R a)) := by
  have hd : deriv (radialInverseBarrier δ c R a)=fun r => -radialSmoothRampD δ (r-c) :=
    funext (fun r => (hasDerivAt_radialInverseBarrier δ c R a r hδ).deriv)
  rw [hd]
  exact fun r => (hasDerivAt_radialRampD_shift δ c r hδ).neg.differentiableAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCoreBarrier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The source-width lower barrier forces a uniformly positive core pressure. -/

open Set
namespace DefocusingNLS

noncomputable def radialCoreBarrier (R m : ℝ) : ℝ → ℝ :=
  radialLowerBarrier (1/10000) (R-7/10000) m

theorem radialCoreBarrier_flat (R m r : ℝ) (hr : r ≤ R-7/10000) :
    radialCoreBarrier R m r=m := by
  have h := (radialSmoothRamp_flat (1/10000) (r-(R-7/10000)) (by linarith)).1
  simp only [radialCoreBarrier,radialLowerBarrier,h,zero_div,sub_zero]

theorem radialCoreBarrier_bounds (R m r : ℝ) (hm : (999/1000 : ℝ) ≤ m)
    (hr : r ∈ Icc 0 R) :
    (1/2 : ℝ) ≤ radialCoreBarrier R m r ∧ radialCoreBarrier R m r ≤ m := by
  have hf := radialSmoothRamp_bounds (1/10000) (by norm_num) (r-(R-7/10000))
  have hx : max (r-(R-7/10000)) 0 ≤ (7/10000 : ℝ) :=
    max_le (by linarith [hr.2]) (by norm_num)
  have hsq := pow_le_pow_left₀ (le_max_right (r-(R-7/10000)) 0) hx 2
  dsimp only [radialCoreBarrier,radialLowerBarrier]
  constructor <;> nlinarith [hf.1,hf.2.1]

theorem radialCoreBarrier_boundary (R m lo : ℝ) (hm : m ≤ 1)
    (hlo : 1-(1/10000 : ℝ)^2/5 ≤ lo) : radialCoreBarrier R m R ≤ lo := by
  have hf := (radialSmoothRamp_quadratic (1/10000) (R-(R-7/10000))
    (by norm_num) (by linarith)).1
  dsimp only [radialCoreBarrier,radialLowerBarrier]
  rw [hf]
  nlinarith

theorem radialCoreBarrier_origin (R m : ℝ) (hR : 1 ≤ R) :
    deriv (radialCoreBarrier R m) 0=0 := by
  rw [show radialCoreBarrier R m=radialLowerBarrier (1/10000) (R-7/10000) m from rfl,
    (hasDerivAt_radialLowerBarrier _ _ _ _ (by norm_num)).deriv]
  have hf := (radialSmoothRamp_flat (1/10000) (0-(R-7/10000)) (by linarith)).2.1
  rw [hf]
  norm_num

theorem radialCoreBarrier_laplacian_bound (R m r : ℝ) (hR : 1 ≤ R)
    (hr : r ∈ Ioo 0 R) :
    -deriv (deriv (radialCoreBarrier R m)) r-11/r*deriv (radialCoreBarrier R m) r ≤ (1/20 : ℝ) := by
  change -deriv (deriv (radialLowerBarrier (1/10000) (R-7/10000) m)) r-
    11/r*deriv (radialLowerBarrier (1/10000) (R-7/10000) m) r ≤ _
  rw [radialLowerBarrier_laplacian _ _ _ _ (by norm_num)]
  by_cases hc : r ≤ R-7/10000
  · have hf := radialSmoothRamp_flat (1/10000) (r-(R-7/10000)) (by linarith)
    rw [hf.2.1,hf.2.2]
    norm_num
  · have hx : 0 < r-(R-7/10000) := by linarith
    have hf := radialSmoothRamp_bounds (1/10000) (by norm_num) (r-(R-7/10000))
    have hD : radialSmoothRampD (1/10000) (r-(R-7/10000)) ≤ (14/10000 : ℝ) := by
      have hb := hf.2.2.2.1
      rw [max_eq_left hx.le] at hb
      linarith [hr.2]
    have hdiv : 11/r ≤ (12 : ℝ) := (div_le_iff₀ hr.1).2 (by linarith)
    have hprod := mul_le_mul hdiv hD hf.2.2.1 (by norm_num : (0 : ℝ) ≤ 12)
    nlinarith [hf.2.2.2.2.2]

theorem radialCoreBarrier_subsolution (p : ℕ) (hp : 2 ≤ p) (R m : ℝ)
    (hR : 1 ≤ R) (hm : (999/1000 : ℝ) ≤ m) (hmp : m^(p-1)=(1/5 : ℝ))
    (V : ℝ → ℝ) (hV : ∀ r ∈ Ioo 0 R, (3/10 : ℝ) ≤ V r) :
    ∀ r ∈ Ioo 0 R,
      -deriv (deriv (radialCoreBarrier R m)) r-11/r*deriv (radialCoreBarrier R m) r+
        (radialCoreBarrier R m r)^p ≤ V r*radialCoreBarrier R m r := by
  intro r hr
  have hB := radialCoreBarrier_bounds R m r hm ⟨hr.1.le,hr.2.le⟩
  have hnonneg : 0 ≤ radialCoreBarrier R m r := le_trans (by norm_num) hB.1
  have hpow := pow_le_pow_left₀ hnonneg hB.2 (p-1)
  rw [hmp] at hpow
  have he : (radialCoreBarrier R m r)^p=
      (radialCoreBarrier R m r)^(p-1)*radialCoreBarrier R m r := by
    rw [← pow_succ]
    congr 1
    omega
  have hpowp : (radialCoreBarrier R m r)^p ≤ radialCoreBarrier R m r/5 := by
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_right hpow hnonneg]
  have hVmul := mul_le_mul_of_nonneg_right (hV r hr) hnonneg
  linarith [radialCoreBarrier_laplacian_bound R m r hR hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarCore
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual scalar solution lies above the constant core of the smooth barrier. -/

open Set
namespace DefocusingNLS

theorem radial_scalar_core_lower (p : ℕ) (hp : 2 ≤ p) (R m lo : ℝ)
    (hR : 1 ≤ R) (hR2 : R^2 ≤ 11) (hm : (999/1000 : ℝ) ≤ m) (hm1 : m ≤ 1)
    (hmp : m^(p-1)=(1/5 : ℝ)) (hlo : 1-(1/10000 : ℝ)^2/5 ≤ lo)
    (A V : ℝ → ℝ) (hA : Differentiable ℝ A)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hA0 : deriv A 0=0) (hAR : A R=lo)
    (hAN : ∀ r ∈ Icc 0 R, 0 ≤ A r)
    (hV : ∀ r ∈ Ioo 0 R, V r ∈ Icc (3/10 : ℝ) (1/2))
    (hAE : ∀ r ∈ Ioo 0 R, -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r) :
    ∀ r ∈ Icc 0 R, r ≤ R-7/10000 → m ≤ A r := by
  have hB := radial_scalar_sub_super_comparison p R (by linarith) hR2
    (radialCoreBarrier R m) A V
    (differentiable_radialLowerBarrier _ _ _ (by norm_num)) hA
    (fun r _ => differentiable_deriv_radialLowerBarrier _ _ _ (by norm_num) r) hDA
    (radialCoreBarrier_origin R m hR) hA0
    (by rw [hAR]; exact radialCoreBarrier_boundary R m lo hm1 hlo)
    (fun r hr => le_trans (by norm_num) (radialCoreBarrier_bounds R m r hm hr).1)
    hAN (fun r hr => (hV r hr).2)
    (radialCoreBarrier_subsolution p hp R m hR hm hmp V (fun r hr => (hV r hr).1))
    (fun r hr => (hAE r hr).ge)
  intro r hr hc
  have hb := hB r hr
  rwa [radialCoreBarrier_flat R m r hc] at hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialLinearOperator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linearity and order comparison for the scalar radial operator. -/

open Set
namespace DefocusingNLS

noncomputable def radialLinearOperator (V q u : ℝ → ℝ) (r : ℝ) : ℝ :=
  -deriv (deriv u) r-11/r*deriv u r+(q r-V r)*u r

theorem radialLinearOperator_sub (V q u v : ℝ → ℝ)
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (r : ℝ)
    (hdu : DifferentiableAt ℝ (deriv u) r) (hdv : DifferentiableAt ℝ (deriv v) r) :
    radialLinearOperator V q (u-v) r=
      radialLinearOperator V q u r-radialLinearOperator V q v r := by
  have hd : deriv (u-v)=fun t => deriv u t-deriv v t := by
    funext t
    exact ((hu t).hasDerivAt.sub (hv t).hasDerivAt).deriv
  have hdd : deriv (deriv (u-v)) r=deriv (deriv u) r-deriv (deriv v) r := by
    rw [hd]
    exact (hdu.hasDerivAt.sub hdv.hasDerivAt).deriv
  unfold radialLinearOperator
  rw [hdd,hd]
  dsimp only [Pi.sub_apply]
  ring

theorem radialLinearOperator_const_mul (V q u : ℝ → ℝ) (c r : ℝ) :
    radialLinearOperator V q (fun t => c*u t) r=c*radialLinearOperator V q u r := by
  have hd : deriv (fun t => c*u t)=fun t => c*deriv u t := by
    funext t
    exact deriv_const_mul_field c
  unfold radialLinearOperator
  rw [hd,deriv_const_mul_field]
  dsimp only
  ring

theorem radialLinearOperator_compare (R : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (V q u v : ℝ → ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (hdu : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (hdv : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv v) r)
    (hu0 : deriv u 0=0) (hv0 : deriv v 0=0) (hb : u R ≤ v R)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hL : ∀ r ∈ Ioo 0 R, radialLinearOperator V q u r ≤ radialLinearOperator V q v r) :
    ∀ r ∈ Icc 0 R, u r ≤ v r := by
  have hd : deriv (v-u)=fun t => deriv v t-deriv u t := by
    funext t
    exact ((hv t).hasDerivAt.sub (hu t).hasDerivAt).deriv
  have hd2 : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv (v-u)) r := by
    intro r hr
    rw [hd]
    exact (hdv r hr).sub (hdu r hr)
  have hd0 : deriv (v-u) 0=0 := by
    rw [hd]
    change deriv v 0-deriv u 0=0
    rw [hu0,hv0,sub_self]
  have hOp : ∀ r ∈ Ioo 0 R, 0 ≤ radialLinearOperator V q (v-u) r := by
    intro r hr
    rw [radialLinearOperator_sub V q v u hv hu r (hdv r hr) (hdu r hr)]
    exact sub_nonneg.2 (hL r hr)
  have h := radial_linear_comparison R hR hR2 (v-u) V q (hv.sub hu) hd2 hd0
    (sub_nonneg.2 hb) hV hq hOp
  intro r hr
  exact sub_nonneg.1 (h r hr)

theorem radialLinearOperator_abs_bound (R M : ℝ) (hR : 0 < R) (hR2 : R^2 ≤ 11)
    (hM : 0 ≤ M) (V q u S : ℝ → ℝ) (hu : Differentiable ℝ u) (hS : Differentiable ℝ S)
    (hdu : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (hdS : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv S) r)
    (hu0 : deriv u 0=0) (hS0 : deriv S 0=0) (huR : u R=0) (hSR : 0 ≤ S R)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hLu : ∀ r ∈ Ioo 0 R, |radialLinearOperator V q u r| ≤ M)
    (hLS : ∀ r ∈ Ioo 0 R, 1 ≤ radialLinearOperator V q S r) :
    ∀ r ∈ Icc 0 R, |u r| ≤ M*S r := by
  have hMS : Differentiable ℝ (fun t => M*S t) := hS.const_mul M
  have hdMS : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv (fun t => M*S t)) r := by
    intro r hr
    have hd : deriv (fun t => M*S t)=fun t => M*deriv S t := by
      funext t
      exact deriv_const_mul_field M
    rw [hd]
    exact (hdS r hr).const_mul M
  have hMS0 : deriv (fun t => M*S t) 0=0 := by rw [deriv_const_mul_field,hS0,mul_zero]
  have hMSR : 0 ≤ M*S R := mul_nonneg hM hSR
  have hUp : ∀ r ∈ Icc 0 R, u r ≤ M*S r :=
    radialLinearOperator_compare R hR hR2 V q u (fun t => M*S t) hu hMS hdu hdMS hu0 hMS0
      (by rw [huR]; exact hMSR) hV hq (by
        intro r hr
        rw [radialLinearOperator_const_mul]
        exact (le_abs_self _).trans ((hLu r hr).trans (by nlinarith [hLS r hr])))
  have hNeg0 : deriv (fun t => -u t) 0=0 := by
    have h := deriv.neg (f := u) (x := (0 : ℝ))
    change deriv (fun t => -u t) 0= -deriv u 0 at h
    simpa only [hu0,neg_zero] using h
  have hdNeg : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv (fun t => -u t)) r := by
    intro r hr
    have hd : deriv (fun t => -u t)=fun t => -deriv u t := by ext t; exact deriv.neg
    rw [hd]
    exact (hdu r hr).neg
  have hDown : ∀ r ∈ Icc 0 R, -u r ≤ M*S r :=
    radialLinearOperator_compare R hR hR2 V q (fun t => -u t) (fun t => M*S t) hu.neg hMS
      hdNeg hdMS hNeg0 hMS0 (by rw [huR,neg_zero]; exact hMSR) hV hq (by
        intro r hr
        have he : radialLinearOperator V q (fun t => -u t) r= -radialLinearOperator V q u r := by
          simpa only [neg_one_mul] using radialLinearOperator_const_mul V q u (-1) r
        rw [he,radialLinearOperator_const_mul]
        exact (neg_le_abs _).trans ((hLu r hr).trans (by nlinarith [hLS r hr])))
  intro r hr
  exact abs_le.2 ⟨by linarith [hDown r hr],hUp r hr⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSmallInverse
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit small supersolution for the inner linearized scalar operator. -/

open Set
namespace DefocusingNLS

noncomputable def radialSmallInverseBarrier (p : ℕ) (R : ℝ) : ℝ → ℝ :=
  radialInverseBarrier (1/10000) (R-8/10000) R (10/(p : ℝ))

theorem radialSmallInverseBarrier_bounds (p : ℕ) (R r : ℝ) (hr : r ∈ Icc 0 R) :
    10/(p : ℝ) ≤ radialSmallInverseBarrier p R r ∧
      radialSmallInverseBarrier p R r ≤ 10/(p : ℝ)+(8/10000 : ℝ)^2 := by
  simpa only [radialSmallInverseBarrier,sub_sub_cancel] using
    radialInverseBarrier_bounds (1/10000) (R-8/10000) R (10/(p : ℝ))
      (by norm_num) (by linarith) r hr

theorem radialSmallInverseBarrier_origin (p : ℕ) (R : ℝ) (hR : 1 ≤ R) :
    deriv (radialSmallInverseBarrier p R) 0=0 := by
  rw [show radialSmallInverseBarrier p R=radialInverseBarrier (1/10000) (R-8/10000) R (10/(p : ℝ)) from rfl,
    (hasDerivAt_radialInverseBarrier _ _ _ _ _ (by norm_num)).deriv]
  have hf := (radialSmoothRamp_flat (1/10000) (0-(R-8/10000)) (by linarith)).2.1
  rw [hf,neg_zero]

theorem radialSmallInverseBarrier_supersolution (p : ℕ) (hp : 10 ≤ p)
    (R : ℝ) (V q : ℝ → ℝ)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hcore : ∀ r ∈ Ioo 0 R, r ≤ R-7/10000 → (p : ℝ)/5 ≤ q r) :
    ∀ r ∈ Ioo 0 R, 1 ≤ radialLinearOperator V q (radialSmallInverseBarrier p R) r := by
  intro r hr
  have hpR : (10 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hSb := radialSmallInverseBarrier_bounds p R r ⟨hr.1.le,hr.2.le⟩
  have ha : 0 ≤ 10/(p : ℝ) := by positivity
  have hS0 : 0 ≤ radialSmallInverseBarrier p R r := ha.trans hSb.1
  have hS2 : radialSmallInverseBarrier p R r ≤ 2 := by
    have hpa : 10/(p : ℝ) ≤ 1 := (div_le_one hp0).2 hpR
    linarith [hSb.2]
  have hVS : V r*radialSmallInverseBarrier p R r ≤ 1 := by
    have hv := mul_le_mul_of_nonneg_right (hV r hr) hS0
    linarith
  have hqS : 0 ≤ q r*radialSmallInverseBarrier p R r := mul_nonneg (hq r hr) hS0
  have hlap : -deriv (deriv (radialSmallInverseBarrier p R)) r-
      11/r*deriv (radialSmallInverseBarrier p R) r=
      radialSmoothRampDD (1/10000) (r-(R-8/10000))+
        11/r*radialSmoothRampD (1/10000) (r-(R-8/10000)) :=
    radialInverseBarrier_laplacian _ _ _ _ _ (by norm_num)
  have hf := radialSmoothRamp_bounds (1/10000) (by norm_num) (r-(R-8/10000))
  have hprod : 0 ≤ 11/r*radialSmoothRampD (1/10000) (r-(R-8/10000)) :=
    mul_nonneg (div_nonneg (by norm_num) hr.1.le) hf.2.2.1
  unfold radialLinearOperator
  rw [hlap]
  by_cases hc : r ≤ R-7/10000
  · have he : (p : ℝ)/5*(10/(p : ℝ))=2 := by field_simp <;> ring
    have hbulk := mul_le_mul (hcore r hr hc) hSb.1 ha (hq r hr)
    rw [he] at hbulk
    nlinarith [hf.2.2.2.2.1]
  · have hx : (1/10000 : ℝ) < r-(R-8/10000) := by linarith
    have hDD := (radialSmoothRamp_quadratic (1/10000) _ (by norm_num) hx).2.2
    rw [hDD]
    nlinarith

theorem radial_small_inverse_bound (p : ℕ) (hp : 10 ≤ p) (R M : ℝ)
    (hR : 1 ≤ R) (hR2 : R^2 ≤ 11) (hM : 0 ≤ M) (V q u : ℝ → ℝ)
    (hu : Differentiable ℝ u)
    (hdu : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv u) r)
    (hu0 : deriv u 0=0) (huR : u R=0)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hq : ∀ r ∈ Ioo 0 R, 0 ≤ q r)
    (hcore : ∀ r ∈ Ioo 0 R, r ≤ R-7/10000 → (p : ℝ)/5 ≤ q r)
    (hLu : ∀ r ∈ Ioo 0 R, |radialLinearOperator V q u r| ≤ M) :
    ∀ r ∈ Icc 0 R, |u r| ≤ M*(10/(p : ℝ)+(8/10000 : ℝ)^2) := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hb : 0 ≤ radialSmallInverseBarrier p R R := by
    change 0 ≤ radialInverseBarrier (1/10000) (R-8/10000) R (10/(p : ℝ)) R
    rw [radialInverseBarrier_boundary]
    positivity
  have h := radialLinearOperator_abs_bound R M (by linarith) hR2 hM V q u
    (radialSmallInverseBarrier p R) hu
    (differentiable_radialInverseBarrier _ _ _ _ (by norm_num)) hdu
    (fun r _ => differentiable_deriv_radialInverseBarrier _ _ _ _ (by norm_num) r)
    hu0 (radialSmallInverseBarrier_origin p R hR) huR hb hV hq hLu
    (radialSmallInverseBarrier_supersolution p hp R V q hV hq hcore)
  intro r hr
  exact (h r hr).trans (mul_le_mul_of_nonneg_left (radialSmallInverseBarrier_bounds p R r hr).2 hM)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarDifference
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The small inverse bounds the difference of two genuine scalar outputs. -/

open Set
namespace DefocusingNLS

theorem radial_scalar_difference_equation (p : ℕ) (V W A B : ℝ → ℝ)
    (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (r : ℝ)
    (hDA : DifferentiableAt ℝ (deriv A) r) (hDB : DifferentiableAt ℝ (deriv B) r)
    (hAE : -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r)
    (hBE : -deriv (deriv B) r-11/r*deriv B r+(B r)^p=W r*B r) :
    radialLinearOperator V (fun t => radialPowerSlope p (A t) (B t)) (A-B) r=
      (V r-W r)*B r := by
  rw [radialLinearOperator_sub V _ A B hA hB r hDA hDB]
  unfold radialLinearOperator
  have hp := radialPowerSlope_identity p (A r) (B r)
  nlinarith

theorem radial_scalar_difference_bound (p : ℕ) (hp : 10 ≤ p) (R m D : ℝ)
    (hR : 1 ≤ R) (hR2 : R^2 ≤ 11) (hD : 0 ≤ D)
    (hm : 0 ≤ m) (hmp : m^(p-1)=(1/5 : ℝ))
    (V W A B : ℝ → ℝ) (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hDA : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r)
    (hDB : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv B) r)
    (hA0 : deriv A 0=0) (hB0 : deriv B 0=0) (hAR : A R=B R)
    (hAN : ∀ r ∈ Icc 0 R, 0 ≤ A r) (hBN : ∀ r ∈ Icc 0 R, B r ∈ Icc 0 1)
    (hcoreA : ∀ r ∈ Icc 0 R, r ≤ R-7/10000 → m ≤ A r)
    (hcoreB : ∀ r ∈ Icc 0 R, r ≤ R-7/10000 → m ≤ B r)
    (hV : ∀ r ∈ Ioo 0 R, V r ≤ (1/2 : ℝ))
    (hVW : ∀ r ∈ Ioo 0 R, |V r-W r| ≤ D)
    (hAE : ∀ r ∈ Ioo 0 R, -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r)
    (hBE : ∀ r ∈ Ioo 0 R, -deriv (deriv B) r-11/r*deriv B r+(B r)^p=W r*B r) :
    ∀ r ∈ Icc 0 R, |A r-B r| ≤ D*(10/(p : ℝ)+(8/10000 : ℝ)^2) := by
  have hd : deriv (A-B)=fun r => deriv A r-deriv B r := by
    funext r
    exact ((hA r).hasDerivAt.sub (hB r).hasDerivAt).deriv
  have hDAB : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv (A-B)) r := by
    intro r hr
    rw [hd]
    exact (hDA r hr).sub (hDB r hr)
  have hd0 : deriv (A-B) 0=0 := by
    rw [hd]
    change deriv A 0-deriv B 0=0
    rw [hA0,hB0,sub_self]
  have hq : ∀ r ∈ Ioo 0 R, 0 ≤ radialPowerSlope p (A r) (B r) := by
    intro r hr
    exact radialPowerSlope_nonneg p _ _ (hAN r ⟨hr.1.le,hr.2.le⟩) (hBN r ⟨hr.1.le,hr.2.le⟩).1
  have hqc : ∀ r ∈ Ioo 0 R, r ≤ R-7/10000 → (p : ℝ)/5 ≤ radialPowerSlope p (A r) (B r) := by
    intro r hr hc
    have h := radialPowerSlope_lower p m (A r) (B r) hm
      (hcoreA r ⟨hr.1.le,hr.2.le⟩ hc) (hcoreB r ⟨hr.1.le,hr.2.le⟩ hc)
    simpa only [hmp,mul_one_div] using h
  apply radial_small_inverse_bound p hp R D hR hR2 hD V
    (fun r => radialPowerSlope p (A r) (B r)) (A-B) (hA.sub hB) hDAB hd0
    (by change A R-B R=0; exact sub_eq_zero.2 hAR) hV hq hqc
  intro r hr
  rw [radial_scalar_difference_equation p V W A B hA hB r (hDA r hr) (hDB r hr) (hAE r hr) (hBE r hr),abs_mul]
  have hb := hBN r ⟨hr.1.le,hr.2.le⟩
  rw [abs_of_nonneg hb.1]
  calc
    |V r-W r| *B r ≤ D*1 := mul_le_mul (hVW r hr) hb.2 hb.1 hD
    _ = D := mul_one _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerOutput
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Canonical scalar outputs and their contraction estimate for the actual inner potential. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radial_inner_contraction_constant (p : ℕ) (hp : 400 ≤ p) :
    10*(10/(p : ℝ)+(8/10000 : ℝ)^2) ≤ (1/2 : ℝ) := by
  have hpR : (400 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have h : 10/(p : ℝ) ≤ (1/40 : ℝ) := (div_le_iff₀ hp0).2 (by linarith)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical inner and outer boundary values and derivatives agree. -/

open Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialPhysicalExteriorSlope (ν : ℂ) (Z : ℝ → ℂ × ℂ) (r : ℝ) : ℂ :=
  Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)*(ν*(Z (Real.log r)).1+(Z (Real.log r)).2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalInjective
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Faithfulness of the physical homogeneous realization

The inverse Fourier realization is injective. The proof uses Fourier duality
against Schwartz tests and the fundamental lemma for locally integrable functions.
-/

open MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integral_fourier_mul_schwartz {f : E → ℂ}
    (hf : Integrable f) (g : 𝓢(E, ℂ)) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ ξ, f ξ * (𝓕 g) ξ := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hf g.integrable

theorem ae_eq_zero_of_fourier_zero {f : E → ℂ} (hf : Integrable f)
    (hF : ∀ ξ, 𝓕 f ξ = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hg hgc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hs : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let χ : 𝓢(E, ℂ) := hc.toSchwartzMap hs
  have h := integral_fourier_mul_schwartz hf (𝓕⁻ χ)
  simp only [hF, zero_mul, integral_zero, FourierTransform.fourier_fourierInv_eq] at h
  change (∫ ξ, (g ξ : ℂ) * f ξ) = 0
  calc
    _ = ∫ ξ, f ξ * χ ξ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      change (g ξ : ℂ) * f ξ = f ξ * (g ξ : ℂ)
      ring
    _ = 0 := h.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicEigenmode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The radial equation of an actual semigroup eigenvector -/

open Set
open scoped ContDiff Laplacian NNReal

namespace DefocusingNLS

def IsHarmonicRadialEigenpair (a b : ℝ) (m : ℕ) (Q : ℝ → ℂ)
    (eta lam : ℂ) (f g : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (lam * f r = Complex.I * (deriv (deriv f) r + ((11 / r : ℝ) : ℂ) * deriv f r -
      eta / (r ^ 2 : ℝ) * f r) - (r / 2 : ℝ) * deriv f r +
      (-(a : ℂ) + Complex.I * (b : ℂ)) * f r - Complex.I *
        ((((m + 1 : ℕ) : ℂ) * Q r ^ m * star (Q r) ^ m) * f r +
          ((m : ℂ) * Q r ^ (m + 1) * star (Q r) ^ (m - 1)) * g r)) ∧
    (lam * g r = -Complex.I * (deriv (deriv g) r + ((11 / r : ℝ) : ℂ) * deriv g r -
      eta / (r ^ 2 : ℝ) * g r) - (r / 2 : ℝ) * deriv g r +
      (-(a : ℂ) - Complex.I * (b : ℂ)) * g r + Complex.I *
        (star (((m + 1 : ℕ) : ℂ) * Q r ^ m * star (Q r) ^ m) * g r +
          star ((m : ℂ) * Q r ^ (m + 1) * star (Q r) ^ (m - 1)) * f r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLogJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Logarithmic bounds for the actual radial ODE coefficient recurrence

Differentiation in logarithmic radius preserves an exponential order. This
small calculus is used for the finite recurrence of high radial derivatives.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

structure HasLogJetBound (σ : ℝ) (f : ℝ → A) : Prop where
  smooth : ∃ L : ℝ, ContDiffOn ℝ ∞ f (Ioi L)
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
    ‖iteratedDeriv k f t‖ ≤ C * Real.exp (σ * t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianDirectionalCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant Cartesian derivatives commute with each other and the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cartesianDerivative (v : E) (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x v

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianTransportCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dilation transport and its exact commutator with the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cartesianTransport (f : E → ℂ) (x : E) : ℂ :=
  fderiv ℝ f x ((1/2 : ℝ) • x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialODEGrowthExpression
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete differential algebra for the exterior radial ODE

Every time derivative of the bounded exterior state is a finite expression
in its two components, their conjugates, and `exp(2t)`.  This syntax records
that elementary fact without expanding large higher derivatives.
-/

open Filter Set Topology

namespace DefocusingNLS

inductive RadialODEExpr where
  | constant : ℂ → RadialODEExpr
  | exponential : RadialODEExpr
  | position : RadialODEExpr
  | velocity : RadialODEExpr
  | add : RadialODEExpr → RadialODEExpr → RadialODEExpr
  | mul : RadialODEExpr → RadialODEExpr → RadialODEExpr
  | conjugate : RadialODEExpr → RadialODEExpr

namespace RadialODEExpr

noncomputable def eval (f g : ℝ → ℂ) (t : ℝ) : RadialODEExpr → ℂ
  | constant c => c
  | exponential => (Real.exp (2 * t) : ℂ)
  | position => f t
  | velocity => g t
  | add a b => eval f g t a + eval f g t b
  | mul a b => eval f g t a * eval f g t b
  | conjugate a => star (eval f g t a)

def pow (a : RadialODEExpr) : ℕ → RadialODEExpr
  | 0 => constant 1
  | n + 1 => mul (pow a n) a

theorem eval_pow (f g : ℝ → ℂ) (t : ℝ) (a : RadialODEExpr) (n : ℕ) :
    eval f g t (pow a n) = eval f g t a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow, eval, ih, pow_succ]

noncomputable def acceleration (ν : ℂ) (n : ℕ) : RadialODEExpr :=
  add (add (mul (constant (-(2 * ν + 10))) velocity)
      (mul (mul (constant (-Complex.I / 2)) exponential) velocity))
    (add (mul (constant (-(ν * (ν + 10)))) position)
      (mul (pow position (n + 1)) (pow (conjugate position) n)))

noncomputable def differentiate (ν : ℂ) (n : ℕ) : RadialODEExpr → RadialODEExpr
  | constant _ => constant 0
  | exponential => mul (constant 2) exponential
  | position => velocity
  | velocity => acceleration ν n
  | add a b => add (differentiate ν n a) (differentiate ν n b)
  | mul a b => add (mul (differentiate ν n a) b) (mul a (differentiate ν n b))
  | conjugate a => conjugate (differentiate ν n a)

theorem hasDerivAt_eval (ν : ℂ) (n : ℕ) (f g : ℝ → ℂ) (t : ℝ)
    (hf : HasDerivAt f (g t) t)
    (hg : HasDerivAt g (eval f g t (acceleration ν n)) t) (a : RadialODEExpr) :
    HasDerivAt (fun s => eval f g s a) (eval f g t (differentiate ν n a)) t := by
  induction a with
  | constant c => exact hasDerivAt_const t c
  | exponential =>
      convert (((hasDerivAt_id t).const_mul 2).exp).ofReal_comp using 1 <;>
        simp only [eval, differentiate, Complex.ofReal_mul, Complex.ofReal_ofNat, id_eq, mul_one]
      ring
  | position => exact hf
  | velocity => exact hg
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | conjugate a ha => exact ha.star

theorem iteratedDeriv_position (ν : ℂ) (n : ℕ) (f g : ℝ → ℂ) (L : ℝ)
    (hf : ∀ t, L < t → HasDerivAt f (g t) t)
    (hg : ∀ t, L < t → HasDerivAt g (eval f g t (acceleration ν n)) t)
    (k : ℕ) : ∀ t, L < t →
      iteratedDeriv k f t = eval f g t ((differentiate ν n)^[k] position) := by
  induction k with
  | zero =>
      intro t ht
      simp only [iteratedDeriv_zero, Function.iterate_zero, id_eq, eval]
  | succ k ih =>
      intro t ht
      have he : iteratedDeriv k f =ᶠ[𝓝 t]
          (fun s => eval f g s ((differentiate ν n)^[k] position)) := by
        filter_upwards [eventually_gt_nhds ht] with s hs
        exact ih s hs
      rw [iteratedDeriv_succ, he.deriv_eq]
      simpa only [Function.iterate_succ_apply'] using
        (hasDerivAt_eval ν n f g t (hf t ht) (hg t ht)
          ((differentiate ν n)^[k] position)).deriv

end RadialODEExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialODEGrowthBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coarse exponential bounds for every exterior ODE derivative

Constants depend on the derivative order and the actual solution.  They do
not involve a comparison or truncation polynomial.  This is the growth
input needed to recover differentiated asymptotics by interpolation.
-/

open Set Filter Topology

namespace DefocusingNLS

namespace RadialODEExpr

theorem eval_exponential_bound (a : RadialODEExpr) (f g : ℝ → ℂ) (M U : ℝ)
    (hM : 0 ≤ M) (hf : ∀ t, U ≤ t → ‖f t‖ ≤ M) (hg : ∀ t, U ≤ t → ‖g t‖ ≤ M) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ t, U ≤ t → 0 ≤ t →
      ‖eval f g t a‖ ≤ B * Real.exp (C * t) := by
  induction a with
  | constant c =>
      refine ⟨0, ‖c‖, le_rfl, norm_nonneg _, ?_⟩
      intro t ht ht0
      simp only [eval, zero_mul, Real.exp_zero, mul_one, le_refl]
  | exponential =>
      refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
      intro t ht ht0
      simp only [eval, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), one_mul, le_refl]
  | position =>
      refine ⟨0, M, le_rfl, hM, ?_⟩
      intro t ht ht0
      simpa only [eval, zero_mul, Real.exp_zero, mul_one] using hf t ht
  | velocity =>
      refine ⟨0, M, le_rfl, hM, ?_⟩
      intro t ht ht0
      simpa only [eval, zero_mul, Real.exp_zero, mul_one] using hg t ht
  | add a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba + Bb, add_nonneg hCa hCb, add_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      have hea : Real.exp (Ca * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have heb : Real.exp (Cb * t) ≤ Real.exp ((Ca + Cb) * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc
        ‖eval f g t (add a b)‖ ≤ ‖eval f g t a‖ + ‖eval f g t b‖ := norm_add_le _ _
        _ ≤ Ba * Real.exp (Ca * t) + Bb * Real.exp (Cb * t) :=
          add_le_add (hba t ht ht0) (hbb t ht ht0)
        _ ≤ Ba * Real.exp ((Ca + Cb) * t) + Bb * Real.exp ((Ca + Cb) * t) :=
          add_le_add (mul_le_mul_of_nonneg_left hea hBa) (mul_le_mul_of_nonneg_left heb hBb)
        _ = _ := by ring
  | mul a b ha hb =>
      obtain ⟨Ca, Ba, hCa, hBa, hba⟩ := ha
      obtain ⟨Cb, Bb, hCb, hBb, hbb⟩ := hb
      refine ⟨Ca + Cb, Ba * Bb, add_nonneg hCa hCb, mul_nonneg hBa hBb, ?_⟩
      intro t ht ht0
      calc
        ‖eval f g t (mul a b)‖ = ‖eval f g t a‖ * ‖eval f g t b‖ := norm_mul _ _
        _ ≤ (Ba * Real.exp (Ca * t)) * (Bb * Real.exp (Cb * t)) :=
          mul_le_mul (hba t ht ht0) (hbb t ht ht0) (norm_nonneg _)
            (mul_nonneg hBa (Real.exp_pos _).le)
        _ = (Ba * Bb) * (Real.exp (Ca * t) * Real.exp (Cb * t)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
  | conjugate a ha =>
      obtain ⟨C, B, hC, hB, hb⟩ := ha
      refine ⟨C, B, hC, hB, ?_⟩
      intro t ht ht0
      simpa only [eval, norm_star] using hb t ht ht0

end RadialODEExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The injective physical modulation frame of the actual matched profile -/

open scoped ContDiff ZeroAtInfty

namespace DefocusingNLS

open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

abbrev ProfileSymmetryParameters := ℝ × E × ℝ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The algebraic Laplacian on twelve-dimensional polynomials

The radius-multiplication identity is the algebraic ingredient for reducing
sphere polynomial moments to homogeneous harmonic moments.
-/

open MvPolynomial

namespace DefocusingNLS

abbrev PhysicalRealPolynomial := MvPolynomial (Fin 12) ℝ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularExistence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded weighted solution of the coupled circular differential equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularLeadingField (t : ℝ) (z : E₄) : E₄ :=
  ((0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*z.1.2),
   (0,Complex.I*(Real.exp (2*t)/2 : ℝ)*z.2.2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two normalized slow polynomial columns for the actual odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

noncomputable def spectralDiagonalPolynomial (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C ((m+1 : ℕ) : ℂ)*P^m*(Polynomial.mapRingHom (starRingEnd ℂ) P)^m

noncomputable def spectralCrossPolynomial (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  C (m : ℂ)*P^(m+1)*(Polynomial.mapRingHom (starRingEnd ℂ) P)^(m-1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact evaluation of the circular polynomial residual and odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

noncomputable def spectralDiagonalCoefficient (m : ℕ) (q : ℂ) : ℂ :=
  ((m+1 : ℕ) : ℂ)*q^m*(star q)^m

noncomputable def spectralCrossCoefficient (m : ℕ) (q : ℂ) : ℂ :=
  (m : ℂ)*q^(m+1)*(star q)^(m-1)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularField
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual bounded part of the rescaled two-channel spectral system. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularBoundedField (νp νm η : ℂ) (m : ℕ) (q : ℂ) (z : E₄) : E₄ :=
  ((z.1.2,-(2*νp+10)*z.1.2-(νp*(νp+10)-η)*z.1.1+
      spectralDiagonalCoefficient m q*z.1.1+spectralCrossCoefficient m q*z.2.1),
   (z.2.2,-(2*νm+10)*z.2.2-(νm*(νm+10)-η)*z.2.1+
      star (spectralDiagonalCoefficient m q)*z.2.1+star (spectralCrossCoefficient m q)*z.1.1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralGrowth
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coarse derivative growth for the coupled profile and spectral state

The six scalar coordinates form a polynomial differential system with the
single explicit coefficient `exp(2t)`. This records coarse derivative
growth, independent of the order of any comparison polynomial.
-/

open Set Filter Topology
open scoped ContDiff

namespace DefocusingNLS

inductive HomogeneousSpectralExpr where
  | constant : ℂ → HomogeneousSpectralExpr
  | exponential : HomogeneousSpectralExpr
  | coordinate : Fin 6 → HomogeneousSpectralExpr
  | add : HomogeneousSpectralExpr → HomogeneousSpectralExpr → HomogeneousSpectralExpr
  | mul : HomogeneousSpectralExpr → HomogeneousSpectralExpr → HomogeneousSpectralExpr
  | conjugate : HomogeneousSpectralExpr → HomogeneousSpectralExpr

namespace HomogeneousSpectralExpr

noncomputable def eval (F : ℝ → Fin 6 → ℂ) (t : ℝ) : HomogeneousSpectralExpr → ℂ
  | constant c => c
  | exponential => (Real.exp (2 * t) : ℂ)
  | coordinate i => F t i
  | add a b => eval F t a + eval F t b
  | mul a b => eval F t a * eval F t b
  | conjugate a => star (eval F t a)

def pow (a : HomogeneousSpectralExpr) : ℕ → HomogeneousSpectralExpr
  | 0 => constant 1
  | n + 1 => mul (pow a n) a

noncomputable def differentiate (D : Fin 6 → HomogeneousSpectralExpr) :
    HomogeneousSpectralExpr → HomogeneousSpectralExpr
  | constant _ => constant 0
  | exponential => mul (constant 2) exponential
  | coordinate i => D i
  | add a b => add (differentiate D a) (differentiate D b)
  | mul a b => add (mul (differentiate D a) b) (mul a (differentiate D b))
  | conjugate a => conjugate (differentiate D a)

end HomogeneousSpectralExpr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Isometric physical translations in the faithful homogeneous space

Fourier modulation preserves the exact Y norm. The physical realization
turns it into translation; consequently all point-evaluation functionals
have the same operator norm.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousTranslationPhase (y ξ : E) : ℂ :=
  Complex.exp ((inner ℝ ξ y : ℝ) * Complex.I)

@[simp] theorem homogeneousTranslationPhase_norm (y ξ : E) :
    ‖homogeneousTranslationPhase y ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem homogeneousTranslationPhase_continuous (y : E) :
    Continuous (homogeneousTranslationPhase y) := by
  unfold homogeneousTranslationPhase
  fun_prop

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialJordanChannels
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial source equation of an actual finite Jordan chain. -/

open Set
open scoped ContDiff Laplacian
namespace DefocusingNLS

def IsHarmonicRadialSourcePair (a b : ℝ) (m : ℕ) (Q : ℝ → ℂ) (eta lam : ℂ)
    (f g F G : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (lam*f r+F r=Complex.I*(deriv (deriv f) r+(11/r : ℝ)*deriv f r-
      eta/(r^2 : ℝ)*f r)-(r/2 : ℝ)*deriv f r+(-(a : ℂ)+Complex.I*(b : ℂ))*f r-
      Complex.I*((((m+1 : ℕ) : ℂ)*Q r^m*star (Q r)^m)*f r+
        ((m : ℂ)*Q r^(m+1)*star (Q r)^(m-1))*g r)) ∧
    (lam*g r+G r= -Complex.I*(deriv (deriv g) r+(11/r : ℝ)*deriv g r-
      eta/(r^2 : ℝ)*g r)-(r/2 : ℝ)*deriv g r+(-(a : ℂ)-Complex.I*(b : ℂ))*g r+
      Complex.I*(star (((m+1 : ℕ) : ℂ)*Q r^m*star (Q r)^m)*g r+
        star ((m : ℂ)*Q r^(m+1)*star (Q r)^(m-1))*f r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact classical radial data retained from a nonzero contour eigenvector. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

structure RadialSpectralMode (a b : ℝ) (m N : ℕ) (Q : ℝ → ℂ) (η lam : ℂ) where
  first : ℝ → ℂ
  second : ℝ → ℂ
  first_c2 : ContDiff ℝ 2 first
  second_c2 : ContDiff ℝ 2 second
  equation : IsHarmonicRadialEigenpair a b m Q η lam first second
  first_smooth : ContDiffOn ℝ ∞ first (Ioi 0)
  second_smooth : ContDiffOn ℝ ∞ second (Ioi 0)
  first_top : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N first r‖^2) (Ioi 0)
  second_top : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N second r‖^2) (Ioi 0)
  bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖(first r,second r)‖ ≤ M
  nonzero : ∃ r : ℝ, 0 < r ∧ (first r ≠ 0 ∨ second r ≠ 0)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoerciveInverse
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inverting the varying weighted coercive forms in the radial limit argument. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

noncomputable def spectralCoerciveInverse (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B) :
    StrongDual ℝ E →L[ℝ] E :=
  hB.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem spectralCoerciveInverse_equation (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (F : StrongDual ℝ E) (v : E) : B (spectralCoerciveInverse B hB F) v=F v := by
  have h := hB.continuousLinearEquivOfBilin_apply (spectralCoerciveInverse B hB F) v
  change inner ℝ (hB.continuousLinearEquivOfBilin
    (hB.continuousLinearEquivOfBilin.symm ((toDual ℝ E).symm F))) v=_ at h
  rw [ContinuousLinearEquiv.apply_symm_apply,toDual_symm_apply] at h
  exact h.symm

theorem spectralCoerciveInverse_unique (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (F : StrongDual ℝ E) (u : E) (hu : ∀ v, B u v=F v) :
    u=spectralCoerciveInverse B hB F := by
  apply hB.continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [hB.continuousLinearEquivOfBilin_apply,hB.continuousLinearEquivOfBilin_apply,
    spectralCoerciveInverse_equation,hu]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexLinear
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex linear inverse of a real coercive form compatible with multiplication by i. -/

namespace DefocusingNLS
theorem spectralCompatibleInner_I {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedSpace ℂ V] (u v : V) :
    inner ℝ (Complex.I • u) v = -inner ℝ u (Complex.I • v) := by
  have he : Complex.I • (u-Complex.I • v)=Complex.I • u+v := by
    simp [smul_sub,smul_smul]
  have hn : ‖Complex.I • u+v‖^2=‖u-Complex.I • v‖^2 := by
    rw [← he,norm_smul,Complex.norm_I,one_mul]
  have ha := norm_add_sq_real (Complex.I • u) v
  have hs := norm_sub_sq_real u (Complex.I • v)
  simp only [norm_smul,Complex.norm_I,one_mul] at ha hs
  linarith

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
noncomputable local instance instInnerProductSpaceReal_solutions : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

theorem spectralInner_I (u v : E) :
    inner ℝ (Complex.I • u) v = -inner ℝ u (Complex.I • v) := by
  change (inner ℂ (Complex.I • u) v).re = -(inner ℂ u (Complex.I • v)).re
  simp [inner_smul_left,inner_smul_right]

noncomputable def spectralComplexLinearOfI (T : E →L[ℝ] E)
    (hI : ∀ u, T (Complex.I • u)=Complex.I • T u) : E →L[ℂ] E where
  toFun := T
  map_add' := T.map_add
  map_smul' := by
    intro c u
    change T (c • u)=c • T u
    calc
      T (c • u)=T (c.re • u+c.im • (Complex.I • u)) := by
        congr 1
        conv_lhs => rw [← c.re_add_im]
        simp only [add_smul,mul_smul,Complex.coe_smul]
      _=c.re • T u+c.im • (Complex.I • T u) := by
        rw [map_add,T.map_smul,T.map_smul,hI]
      _=c • T u := by
        conv_rhs => rw [← c.re_add_im]
        simp only [add_smul,mul_smul,Complex.coe_smul]
  cont := T.continuous

variable [CompleteSpace E]

noncomputable def spectralHermitianInverse (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (hI : ∀ u v, B (Complex.I • u) v = -B u (Complex.I • v)) : E →L[ℂ] E :=
  let T := (spectralCoerciveInverse B hB).comp
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  spectralComplexLinearOfI T (by
    intro f
    apply Eq.symm
    apply spectralCoerciveInverse_unique B hB
    intro v
    rw [hI]
    have he := spectralCoerciveInverse_equation B hB
      (InnerProductSpace.toDual ℝ E f) (Complex.I • v)
    change B (T f) (Complex.I • v)=inner ℝ f (Complex.I • v) at he
    change -B (T f) (Complex.I • v)=inner ℝ (Complex.I • f) v
    rw [he,spectralInner_I])

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dimension-twelve radial volume on the fixed inner interval. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS

noncomputable def radialPressureMeasure (R : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 R)).withDensity (fun r : ℝ => ENNReal.ofReal ((max r 0)^11))

instance radialPressureMeasure_finite (R : ℝ) : IsFiniteMeasure (radialPressureMeasure R) := by
  have hc : Continuous (fun r : ℝ => (max r 0)^11) := by fun_prop
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (K := Icc 0 R) isCompact_Icc
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall (fun r => by positivity))).2 hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAngularMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular-gradient radial measure in dimension twelve. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralAngularMeasure (R : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 R)).withDensity (fun r : ℝ => ENNReal.ofReal ((max r 0)^9))

instance spectralAngularMeasure_finite (R : ℝ) : IsFiniteMeasure (spectralAngularMeasure R) := by
  have hc : Continuous (fun r : ℝ => (max r 0)^9) := by fun_prop
  have hi := hc.continuousOn.integrableOn_compact (μ := volume) (K := Icc 0 R) isCompact_Icc
  apply isFiniteMeasure_withDensity
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun r => by positivity))).2 hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialEnergySpace
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The completed radial H¹ energy space on the fixed twelve-dimensional ball.

The two ambient coordinates are the radial value and its weak derivative.
Taking the closure of smooth jets keeps their compatibility in the completion.
-/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable abbrev SpectralRadialL2 (R : ℝ) := Lp ℂ 2 (radialPressureMeasure R)

noncomputable abbrev SpectralRadialJetSpace (R : ℝ) :=
  WithLp 2 (SpectralRadialL2 R × SpectralRadialL2 R)

noncomputable def spectralRadialSmoothValue (R : ℝ) :
    𝓢(ℝ,ℂ) →L[ℂ] SpectralRadialL2 R :=
  (BoundedContinuousFunction.toLp 2 (radialPressureMeasure R) ℂ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)

noncomputable def spectralRadialSmoothJet (R : ℝ) :
    𝓢(ℝ,ℂ) →L[ℂ] SpectralRadialJetSpace R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).symm.toContinuousLinearMap.comp
      ((spectralRadialSmoothValue R).prod
        ((spectralRadialSmoothValue R).comp (SchwartzMap.derivCLM ℂ ℂ)))

noncomputable def spectralRadialEnergySubspace (R : ℝ) :
    Submodule ℂ (SpectralRadialJetSpace R) :=
  (LinearMap.range (spectralRadialSmoothJet R).toLinearMap).topologicalClosure

noncomputable abbrev SpectralRadialEnergy (R : ℝ) := spectralRadialEnergySubspace R

noncomputable def spectralRadialValue (R : ℝ) :
    SpectralRadialEnergy R →L[ℂ] SpectralRadialL2 R :=
  (WithLp.fstL 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).comp
    (spectralRadialEnergySubspace R).subtypeL

noncomputable def spectralRadialDerivative (R : ℝ) :
    SpectralRadialEnergy R →L[ℂ] SpectralRadialL2 R :=
  (WithLp.sndL 2 ℂ (SpectralRadialL2 R) (SpectralRadialL2 R)).comp
    (spectralRadialEnergySubspace R).subtypeL

theorem spectralRadialEnergy_norm_sq (R : ℝ) (u : SpectralRadialEnergy R) :
    ‖u‖^2=‖spectralRadialValue R u‖^2+‖spectralRadialDerivative R u‖^2 := by
  change ‖(u : SpectralRadialJetSpace R)‖^2=
    ‖(u : SpectralRadialJetSpace R).fst‖^2+‖(u : SpectralRadialJetSpace R).snd‖^2
  exact WithLp.prod_norm_sq_eq_of_L2 _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialTraceKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded dual kernels representing the outer radial trace from an annulus. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralTraceKernelValue (R : ℝ) (j : Fin 2) (r : ℝ) : ℂ :=
  (Icc (R/2) R).indicator (fun t : ℝ => ((t-R/2 : ℝ) : ℂ)^j.val/(t : ℂ)^11) r

theorem spectralTraceKernelValue_bound (R : ℝ) (hR : 0 < R) (j : Fin 2) (r : ℝ) :
    ‖spectralTraceKernelValue R j r‖ ≤ (1+R)/(R/2)^11 := by
  have ha : 0 < R/2 := by linarith
  have hM : 0 ≤ (1+R)/(R/2)^11 := div_nonneg (by linarith) (pow_nonneg ha.le _)
  by_cases hr : r ∈ Icc (R/2) R
  · have hr0 : 0 < r := ha.trans_le hr.1
    rw [spectralTraceKernelValue,indicator_of_mem hr,norm_div]
    simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    have hpow : (R/2)^11 ≤ r^11 := pow_le_pow_left₀ ha.le hr.1 _
    have hnum : ‖((r-R/2 : ℝ) : ℂ)^j.val‖ ≤ 1+R := by
      fin_cases j
      · simp only [pow_zero,norm_one]
        linarith
      · simp only [pow_one,Complex.norm_real,Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith [hr.1])]
        linarith [hr.2]
    have hn : |r-R/2|^j.val ≤ 1+R := by
      simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs] using hnum
    exact div_le_div₀ (by linarith) hn (pow_pos ha _) hpow
  · simpa only [spectralTraceKernelValue,indicator_of_notMem hr,norm_zero] using hM

theorem spectralTraceKernelValue_measurable (R : ℝ) (j : Fin 2) :
    Measurable (spectralTraceKernelValue R j) := by
  apply Measurable.indicator _ measurableSet_Icc
  fun_prop

noncomputable def spectralTraceKernel (R : ℝ) (hR : 0 < R) (j : Fin 2) : SpectralRadialL2 R :=
  (MemLp.of_bound (spectralTraceKernelValue_measurable R j).aestronglyMeasurable
    ((1+R)/(R/2)^11) (Filter.Eventually.of_forall (spectralTraceKernelValue_bound R hR j))).toLp
      (spectralTraceKernelValue R j)

noncomputable def spectralRadialTrace (R : ℝ) (hR : 0 < R) : SpectralRadialEnergy R →L[ℂ] ℂ :=
  ((2/R : ℝ) : ℂ) •
    ((innerSL ℂ (spectralTraceKernel R hR 0)).comp (spectralRadialValue R)+
     (innerSL ℂ (spectralTraceKernel R hR 1)).comp (spectralRadialDerivative R))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialCoreSpace
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic energy pair and its closed constrained core domain. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable abbrev SpectralRadialPairEnergy (R : ℝ) :=
  WithLp 2 (SpectralRadialEnergy R × SpectralRadialEnergy R)

noncomputable def spectralRadialFirstValue (R : ℝ) :
    SpectralRadialPairEnergy R →L[ℝ] SpectralRadialL2 R :=
  ((spectralRadialValue R).comp
    (WithLp.fstL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R))).restrictScalars ℝ

noncomputable def spectralRadialPairTrace (R : ℝ) (hR : 0 < R) :
    SpectralRadialPairEnergy R →L[ℂ] ℂ × ℂ :=
  ((spectralRadialTrace R hR).comp
    (WithLp.fstL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R))).prod
  ((spectralRadialTrace R hR).comp
    (WithLp.sndL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact volume-plus-boundary observation in a fixed spherical harmonic. -/

namespace DefocusingNLS

noncomputable abbrev SpectralRadialObservationSpace (R : ℝ) :=
  (SpectralRadialL2 R × SpectralRadialL2 R) × (ℂ × ℂ)

noncomputable def spectralRadialPairValue (R : ℝ) :
    SpectralRadialPairEnergy R →L[ℂ] SpectralRadialL2 R × SpectralRadialL2 R :=
  ((spectralRadialValue R).comp
    (WithLp.fstL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R))).prod
  ((spectralRadialValue R).comp
    (WithLp.sndL 2 ℂ (SpectralRadialEnergy R) (SpectralRadialEnergy R)))

noncomputable def spectralRadialObservation (R : ℝ) (hR : 0 < R) :
    SpectralRadialPairEnergy R →L[ℂ] SpectralRadialObservationSpace R :=
  (spectralRadialPairValue R).prod (spectralRadialPairTrace R hR)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed fixed-harmonic energy, including its exact angular-gradient contribution. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable abbrev SpectralAngularL2 (R : ℝ) := Lp ℂ 2 (spectralAngularMeasure R)

noncomputable def spectralSmoothAngularValue (R : ℝ) : 𝓢(ℝ,ℂ) →L[ℂ] SpectralAngularL2 R :=
  (BoundedContinuousFunction.toLp 2 (spectralAngularMeasure R) ℂ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ)

noncomputable abbrev SpectralHarmonicJet (R : ℝ) :=
  WithLp 2 (SpectralRadialJetSpace R × SpectralAngularL2 R)

noncomputable def spectralSmoothHarmonicJet (ell : ℕ) (R : ℝ) :
    𝓢(ℝ,ℂ) →L[ℂ] SpectralHarmonicJet R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)).symm.toContinuousLinearMap.comp
    ((spectralRadialSmoothJet R).prod
      (((Real.sqrt ((ell : ℝ)*(ell+10)) : ℝ) : ℂ) • spectralSmoothAngularValue R))

noncomputable def spectralHarmonicSubspace (ell : ℕ) (R : ℝ) : Submodule ℂ (SpectralHarmonicJet R) :=
  (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).topologicalClosure

noncomputable abbrev SpectralHarmonicEnergy (ell : ℕ) (R : ℝ) := spectralHarmonicSubspace ell R

instance spectralHarmonicEnergy_complete (ell : ℕ) (R : ℝ) :
    CompleteSpace (SpectralHarmonicEnergy ell R) :=
  Submodule.topologicalClosure.completeSpace _

theorem harmonicJet_radial_mem (ell : ℕ) (R : ℝ) (u : SpectralHarmonicEnergy ell R) :
    (u : SpectralHarmonicJet R).fst ∈ spectralRadialEnergySubspace R := by
  let P := WithLp.fstL 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)
  have h : LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap ≤
      (spectralRadialEnergySubspace R).comap P.toLinearMap := by
    rintro _ ⟨f,rfl⟩
    change spectralRadialSmoothJet R f ∈ spectralRadialEnergySubspace R
    exact (LinearMap.range (spectralRadialSmoothJet R).toLinearMap).le_topologicalClosure ⟨f,rfl⟩
  have hc : IsClosed (((spectralRadialEnergySubspace R).comap P.toLinearMap :
      Submodule ℂ (SpectralHarmonicJet R)) : Set (SpectralHarmonicJet R)) :=
    (LinearMap.range (spectralRadialSmoothJet R).toLinearMap).isClosed_topologicalClosure.preimage P.continuous
  exact (LinearMap.range (spectralSmoothHarmonicJet ell R).toLinearMap).topologicalClosure_minimal h hc u.property

noncomputable def spectralHarmonicRadialForget (ell : ℕ) (R : ℝ) :
    SpectralHarmonicEnergy ell R →L[ℂ] SpectralRadialEnergy R :=
  ((WithLp.fstL 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)).comp
    (spectralHarmonicSubspace ell R).subtypeL).codRestrict
      (spectralRadialEnergySubspace R) (harmonicJet_radial_mem ell R)

noncomputable def spectralHarmonicAngularValue (ell : ℕ) (R : ℝ) :
    SpectralHarmonicEnergy ell R →L[ℂ] SpectralAngularL2 R :=
  (WithLp.sndL 2 ℂ (SpectralRadialJetSpace R) (SpectralAngularL2 R)).comp
    (spectralHarmonicSubspace ell R).subtypeL

theorem spectralHarmonicEnergy_norm_sq (ell : ℕ) (R : ℝ) (u : SpectralHarmonicEnergy ell R) :
    ‖u‖^2=‖spectralHarmonicRadialForget ell R u‖^2+‖spectralHarmonicAngularValue ell R u‖^2 := by
  change ‖(u : SpectralHarmonicJet R)‖^2=
    ‖(u : SpectralHarmonicJet R).fst‖^2+‖(u : SpectralHarmonicJet R).snd‖^2
  exact WithLp.prod_norm_sq_eq_of_L2 _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic pair space, compact observation, and closed core constraint. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable abbrev SpectralHarmonicPair (ell : ℕ) (R : ℝ) :=
  WithLp 2 (SpectralHarmonicEnergy ell R × SpectralHarmonicEnergy ell R)

noncomputable instance spectralHarmonicPair_realInner (ell : ℕ) (R : ℝ) :
    InnerProductSpace ℝ (SpectralHarmonicPair ell R) := InnerProductSpace.complexToReal

noncomputable def spectralHarmonicPairForget (ell : ℕ) (R : ℝ) :
    SpectralHarmonicPair ell R →L[ℂ] SpectralRadialPairEnergy R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralRadialEnergy R)
    (SpectralRadialEnergy R)).symm.toContinuousLinearMap.comp
      (((spectralHarmonicRadialForget ell R).comp
        (WithLp.fstL 2 ℂ (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R))).prod
       ((spectralHarmonicRadialForget ell R).comp
        (WithLp.sndL 2 ℂ (SpectralHarmonicEnergy ell R) (SpectralHarmonicEnergy ell R))))

noncomputable def spectralHarmonicObservation (ell : ℕ) (R : ℝ) (hR : 0 < R) :
    SpectralHarmonicPair ell R →L[ℂ] SpectralRadialObservationSpace R :=
  (spectralRadialObservation R hR).comp (spectralHarmonicPairForget ell R)

noncomputable def spectralHarmonicFirstValue (ell : ℕ) (R : ℝ) :
    SpectralHarmonicPair ell R →L[ℝ] SpectralRadialL2 R :=
  (spectralRadialFirstValue R).comp ((spectralHarmonicPairForget ell R).restrictScalars ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2Multiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded real weights on the two radial L² measures used by the harmonic form. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralL2Multiplier_memLp (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (u : Lp ℂ 2 μ) :
    MemLp (fun r => q r • u r) 2 μ := by
  apply (Lp.memLp u).of_le_mul (hq.smul (Lp.aestronglyMeasurable u))
  filter_upwards [hb] with r hr
  change ‖q r • u r‖ ≤ M*‖u r‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

noncomputable def spectralL2Weight (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (spectralL2Multiplier_memLp μ q hq M hb u).toLp (fun r => q r • u r)

theorem spectralL2Weight_ae (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (u : Lp ℂ 2 μ) :
    spectralL2Weight μ q hq M hb u =ᵐ[μ] (fun r => q r • u r) := MemLp.coeFn_toLp _

theorem spectralL2Weight_norm (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) (u : Lp ℂ 2 μ) :
    ‖spectralL2Weight μ q hq M hb u‖ ≤ M*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [spectralL2Weight_ae μ q hq M hb u,hb] with r he hr
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)

noncomputable def spectralL2Multiplier (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  let A := spectralL2Weight μ q hq M hb
  let L : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ :=
    { toFun := A
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [spectralL2Weight_ae μ q hq M hb (u+v),
          spectralL2Weight_ae μ q hq M hb u,spectralL2Weight_ae μ q hq M hb v,
          Lp.coeFn_add u v,Lp.coeFn_add (A u) (A v)] with r hsum hu hv hin hout
        change A (u+v) r=(A u+A v : Lp ℂ 2 μ) r
        rw [hsum,hout,hin,Pi.add_apply,Pi.add_apply,hu,hv,smul_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [spectralL2Weight_ae μ q hq M hb (c • u),
          spectralL2Weight_ae μ q hq M hb u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c (A u)] with r hcu hu hin hout
        change A (c • u) r=(c • A u : Lp ℂ 2 μ) r
        rw [hcu,hout,hin,Pi.smul_apply,Pi.smul_apply,hu]
        exact smul_comm (q r) c (u r) }
  L.mkContinuous M (fun u => by
    change ‖spectralL2Weight μ q hq M hb u‖ ≤ M*‖u‖
    exact spectralL2Weight_norm μ q hq M hb u)

theorem spectralL2Multiplier_lower (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (c : ℝ) (hc : ∀ᵐ r ∂μ, c ≤ q r) (u : Lp ℂ 2 μ) :
    c*‖u‖^2 ≤ inner ℝ (spectralL2Multiplier μ q hq M hb u) u := by
  have he : 0 ≤ inner ℝ (spectralL2Multiplier μ q hq M hb u-c • u) u := by
    change 0 ≤ ∫ r, inner ℝ ((spectralL2Multiplier μ q hq M hb u-c • u : Lp ℂ 2 μ) r) (u r) ∂μ
    apply integral_nonneg_of_ae
    filter_upwards [spectralL2Weight_ae μ q hq M hb u,
      Lp.coeFn_sub (spectralL2Multiplier μ q hq M hb u) (c • u),Lp.coeFn_smul c u,hc]
      with r hqv hsub hsmul hlow
    change spectralL2Multiplier μ q hq M hb u r=q r • u r at hqv
    rw [hsub,Pi.sub_apply,hqv,hsmul,Pi.smul_apply,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    simp only [Pi.zero_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (sq_nonneg ‖u r‖)]
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicForm
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted base form, including the harmonic angular derivative. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

structure SpectralHarmonicWeight (R : ℝ) where
  density : ℝ → ℝ
  bound : ℝ
  radial_measurable : AEStronglyMeasurable density (radialPressureMeasure R)
  angular_measurable : AEStronglyMeasurable density (spectralAngularMeasure R)
  radial_bound : ∀ᵐ r ∂radialPressureMeasure R, ‖density r‖ ≤ bound
  angular_bound : ∀ᵐ r ∂spectralAngularMeasure R, ‖density r‖ ≤ bound

noncomputable def spectralHarmonicValue (ell : ℕ) (R : ℝ) :
    SpectralHarmonicEnergy ell R →L[ℝ] SpectralRadialL2 R :=
  ((spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)).restrictScalars ℝ

noncomputable def spectralHarmonicDerivative (ell : ℕ) (R : ℝ) :
    SpectralHarmonicEnergy ell R →L[ℝ] SpectralRadialL2 R :=
  ((spectralRadialDerivative R).comp (spectralHarmonicRadialForget ell R)).restrictScalars ℝ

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex linearity of bounded real multiplication, used to preserve the smooth-jet closure. -/

open MeasureTheory
namespace DefocusingNLS

noncomputable def spectralL2ComplexMultiplier (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let A := spectralL2Weight μ q hq M hb
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := A
      map_add' := by
        intro u v
        exact (spectralL2Multiplier μ q hq M hb).map_add u v
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [spectralL2Weight_ae μ q hq M hb (c • u),
          spectralL2Weight_ae μ q hq M hb u,Lp.coeFn_smul c u,Lp.coeFn_smul c (A u)]
          with r hcu hu hin hout
        change A (c • u) r=(c • A u : Lp ℂ 2 μ) r
        rw [hcu,hout,hin,Pi.smul_apply,Pi.smul_apply,hu]
        exact smul_comm (q r) c (u r) }
  L.mkContinuous M (fun u => spectralL2Weight_norm μ q hq M hb u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPhase
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoercivePenalty
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform inverse and pressure estimates with a varying coercive base form. -/

open InnerProductSpace
namespace DefocusingNLS

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def spectralCoercivePenaltyForm (B : E →L[ℝ] E →L[ℝ] ℝ)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (a : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  B+a⁻¹ • I.bilinearComp (P.comp V) V

theorem spectralCoercivePenaltyForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (a : ℝ) (u v : E) :
    spectralCoercivePenaltyForm B V P a u v=B u v+a⁻¹*inner ℝ (P (V u)) (V v) := rfl

theorem spectralCoercivePenaltyForm_lower (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ∀ x, 0 ≤ inner ℝ (P x) x)
    (a : ℝ) (ha : 0 < a) (u : E) :
    c*‖u‖^2 ≤ spectralCoercivePenaltyForm B V P a u u := by
  rw [spectralCoercivePenaltyForm_apply]
  exact (hB u).trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ha.le) (hP _)))

theorem spectralCoercivePenaltyForm_coercive (B : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ℝ) (hc : 0 < c) (hB : ∀ u, c*‖u‖^2 ≤ B u u)
    (V : E →L[ℝ] H) (P : H →L[ℝ] H) (hP : ∀ x, 0 ≤ inner ℝ (P x) x)
    (a : ℝ) (ha : 0 < a) : IsCoercive (spectralCoercivePenaltyForm B V P a) := by
  refine ⟨c,hc,fun u => ?_⟩
  simpa only [pow_two,mul_assoc] using spectralCoercivePenaltyForm_lower B c hB V P hP a ha u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPenalty
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pressure-penalized inverse for the weighted harmonic pair form. -/

open MeasureTheory InnerProductSpace
namespace DefocusingNLS

theorem weightedPressure_bound (R : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hp : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1) :
    ∀ᵐ r ∂radialPressureMeasure R, ‖w.density r*p r‖ ≤ w.bound := by
  filter_upwards [hp,w.radial_bound] with r hr hw
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hr).trans hw

noncomputable def spectralWeightedPressure (R : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1) :
    SpectralRadialL2 R →L[ℝ] SpectralRadialL2 R :=
  spectralL2Multiplier (radialPressureMeasure R) (fun r => w.density r*p r)
    (w.radial_measurable.mul hpm) w.bound (weightedPressure_bound R w p hpb)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPenaltyFamily
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficient hypotheses for the singular pressure limit. All fields concern
the scalar coefficients; the inverse and its convergence are conclusions. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

structure SpectralPenaltyFamily (R l : ℝ) where
  weight : ℕ → SpectralHarmonicWeight R
  limitWeight : SpectralHarmonicWeight R
  lower : ℝ
  lower_pos : 0 < lower
  radial_lower : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, lower ≤ (weight n).density r
  angular_lower : ∀ n, ∀ᵐ r ∂spectralAngularMeasure R, lower ≤ (weight n).density r
  limit_radial_lower : ∀ᵐ r ∂radialPressureMeasure R, lower ≤ limitWeight.density r
  limit_angular_lower : ∀ᵐ r ∂spectralAngularMeasure R, lower ≤ limitWeight.density r
  error : ℕ → ℝ
  error_nonneg : ∀ n, 0 ≤ error n
  error_zero : Tendsto error atTop (𝓝 0)
  radial_error : ∀ n, ∀ᵐ r ∂radialPressureMeasure R,
    ‖(weight n).density r-limitWeight.density r‖ ≤ error n
  angular_error : ∀ n, ∀ᵐ r ∂spectralAngularMeasure R,
    ‖(weight n).density r-limitWeight.density r‖ ≤ error n
  pressure : ℕ → ℝ → ℝ
  pressure_measurable : ∀ n, AEStronglyMeasurable (pressure n) (radialPressureMeasure R)
  pressure_bound : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, ‖pressure n r‖ ≤ 1
  pressure_nonneg : ∀ n, ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ pressure n r
  scale : ℕ → ℝ
  scale_pos : ∀ n, 0 < scale n
  scale_zero : Tendsto scale atTop (𝓝 0)
  corePressure : ℝ
  corePressure_pos : 0 < corePressure
  pressure_weak : ∀ f : ℝ → ℝ, Integrable f (radialPressureMeasure R) →
    Tendsto (fun n => ∫ r, pressure n r*f r ∂radialPressureMeasure R) atTop
      (𝓝 (∫ r, (Iic l).indicator (fun _ : ℝ => corePressure) r*f r ∂radialPressureMeasure R))
  pressure_away : ∀ d : ℝ, 0 < d → ∃ η : ℕ → ℝ, (∀ n, 0 ≤ η n) ∧
    Tendsto η atTop (𝓝 0) ∧ ∀ n, ∀ᵐ r ∂radialPressureMeasure R,
      l+d < r → ‖(scale n)⁻¹*((weight n).density r*pressure n r)‖ ≤ η n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual physical radial eigenmodes yield classical gauge eigenmodes in the energy space. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

def IsRadialLogGaugeEigenpair (m : ℕ) (Q : ℝ → ℂ) (η lam : ℂ) (f g : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (lam*f r=-(deriv (deriv g) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv g r-
      η/(r : ℂ)^2*g r)-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv f r) ∧
    (lam*g r=deriv (deriv f) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv f r-
      η/(r : ℂ)^2*f r-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv g r-
      2*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceGauge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An actual radial Jordan source pair passes to the matched-profile gauge. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

def IsRadialLogGaugeSourcePair (m : ℕ) (Q : ℝ → ℂ) (η lam : ℂ) (f g F G : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r →
    (lam*f r+F r=-(deriv (deriv g) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv g r-
      η/(r : ℂ)^2*g r)-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv f r) ∧
    (lam*g r+G r=deriv (deriv f) r+
      (11/(r : ℂ)+deriv Q r/Q r+star (deriv Q r)/star (Q r))*deriv f r-
      η/(r : ℂ)^2*f r-
      ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r)))*deriv g r-
      2*(m : ℂ)*((‖Q r‖^(2*m) : ℝ) : ℂ)*f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialOutgoingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Outgoing decay makes every spectral energy boundary trace vanish. -/

open Set Filter Asymptotics
namespace DefocusingNLS
open ProfileCertificate

/-- The first two outgoing symbol estimates needed when Re λ ≥ 4. -/
def HasRadialEnergyDecay (f : ℝ → ℝ) : Prop :=
  f =O[atTop] (fun r : ℝ => r^(-8 : ℝ)) ∧
    deriv f =O[atTop] (fun r : ℝ => r^(-9 : ℝ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform logarithmic symbols on escaping half-lines. Constants are shared
by the parameter sequence, while each fixed derivative order can discard a
finite initial segment. This is the quantifier order needed at the remote
endpoint. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS

structure HasUniformLogJetBound {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (L : ℕ → ℝ) (sigma : ℝ) (f : ℕ → ℝ → A) : Prop where
  smooth : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (Ioi (L n))
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ t ∈ Ioi (L n), ‖iteratedDeriv k (f n) t‖ ≤ C*Real.exp (sigma*t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymmetryGenerator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual linearized evolution splits into a decaying kernel and a diagonal symmetry generator. -/

open Filter Topology
open scoped NNReal
namespace DefocusingNLS
open ProfileCertificate

def HasSymmetryContourGenerator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : ℝ≥0 → E →L[ℂ] E) : Prop :=
    ∃ P : E →L[ℂ] E, IsIdempotentElem P ∧ FiniteDimensional ℂ P.range ∧
      ∃ hcomm : ∀ s, Commute (S s) P,
      (∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ s : ℝ≥0, ∀ u, P u=0 →
        ‖S s u‖ ≤ D * Real.exp (-δ*(s : ℝ)) * ‖u‖) ∧
      ∃ G : P.range →L[ℂ] P.range,
        (∀ s, projectionSemigroupRestriction S P hcomm s=NormedSpace.exp ((s : ℝ) • G)) ∧
        (∀ (lam : ℂ) (u : P.range), u ≠ 0 → G u=lam • u → lam=0 ∨ lam=1 ∨ lam=1/2) ∧
        (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam)=⊤

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteInvariantInverse
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An inverse preserves every finite-dimensional invariant subspace -/

namespace DefocusingNLS

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def HasContractingCoordinateInverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (π : H →L[ℝ] F) (S : H →L[ℝ] H) : Prop :=
  ∃ D R : π.range →L[ℝ] π.range,
    (∀ v, D (R v) = v) ∧ ‖R‖ ≤ 1 ∧
    (∀ u, π.rangeRestrict (S u) = D (π.rangeRestrict u))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryDecomposition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The three actual symmetry eigenvalues give a concrete decomposition. -/

namespace DefocusingNLS
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem symmetry_eigenspaces_sup_eq_top (G : Module.End ℂ V)
    (hspan : (⨆ lam : ℂ, G.eigenspace lam)=⊤)
    (hspec : ∀ (lam : ℂ) (w : V), w ≠ 0 → G w=lam • w → lam=0 ∨ lam=1 ∨ lam=1/2) :
    (G.eigenspace 0 ⊔ G.eigenspace 1) ⊔ G.eigenspace (1/2)=⊤ := by
  apply top_unique
  rw [← hspan]
  refine iSup_le fun lam x hx => ?_
  by_cases hz : x=0
  · subst x
    exact Submodule.zero_mem _
  rcases hspec lam x hz (Module.End.mem_eigenspace_iff.mp hx) with rfl | rfl | rfl
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right hx)
  · exact Submodule.mem_sup_right hx

theorem symmetry_eigenvector_decomposition (G : Module.End ℂ V)
    (hspan : (⨆ lam : ℂ, G.eigenspace lam)=⊤)
    (hspec : ∀ (lam : ℂ) (w : V), w ≠ 0 → G w=lam • w → lam=0 ∨ lam=1 ∨ lam=1/2)
    (x : V) : ∃ x₀ x₁ xh : V, x=x₀+x₁+xh ∧ G x₀=0 ∧ G x₁=x₁ ∧ G xh=(1/2 : ℂ) • xh := by
  have hx : x ∈ (G.eigenspace 0 ⊔ G.eigenspace 1) ⊔ G.eigenspace (1/2) := by
    rw [symmetry_eigenspaces_sup_eq_top G hspan hspec]
    trivial
  obtain ⟨y,hy,xh,hh,hxy⟩ := Submodule.mem_sup.mp hx
  obtain ⟨x₀,h0,x₁,h1,hyx⟩ := Submodule.mem_sup.mp hy
  refine ⟨x₀,x₁,xh,?_,?_,?_,Module.End.mem_eigenspace_iff.mp hh⟩
  · rw [← hxy,← hyx]
  · simpa only [zero_smul] using Module.End.mem_eigenspace_iff.mp h0
  · simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp h1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Product coordinates for the neutral, time, and translation eigenspaces. -/

namespace DefocusingNLS
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev SymmetryCoordinates (G : V →L[ℂ] V) :=
  Module.End.eigenspace G.toLinearMap 0 ×
    (Module.End.eigenspace G.toLinearMap 1 × Module.End.eigenspace G.toLinearMap (1/2))

def symmetryCoordinateSum (G : V →L[ℂ] V) : SymmetryCoordinates G →ₗ[ℂ] V where
  toFun u := u.1.val+u.2.1.val+u.2.2.val
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add]; abel
  map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_add,RingHom.id_apply]

theorem symmetry_eigenvectors_independent (G : V →L[ℂ] V) (x₀ x₁ xh : V)
    (h0 : G x₀=0) (h1 : G x₁=x₁) (hh : G xh=(1/2 : ℂ) • xh)
    (hsum : x₀+x₁+xh=0) : x₀=0 ∧ x₁=0 ∧ xh=0 := by
  have ha : x₁+(1/2 : ℂ) • xh=0 := by
    simpa only [map_add,h0,h1,hh,map_zero,zero_add] using congrArg G hsum
  have hb : x₁+(1/4 : ℂ) • xh=0 := by
    have he := congrArg G ha
    simpa only [map_add,map_smul,h1,hh,map_zero,smul_smul,
      show (1/2 : ℂ)*(1/2)=1/4 by norm_num] using he
  have hxh : xh=0 := by
    calc
      xh = (4 : ℂ) • ((x₁+(1/2 : ℂ) • xh)-(x₁+(1/4 : ℂ) • xh)) := by module
      _ = 0 := by rw [ha,hb,sub_self,smul_zero]
  have hx1 : x₁=0 := by simpa only [hxh,smul_zero,add_zero] using ha
  exact ⟨by simpa only [hx1,hxh,add_zero] using hsum,hx1,hxh⟩

theorem symmetryCoordinateSum_bijective (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam)=⊤)
    (hspec : ∀ (lam : ℂ) (w : V), w ≠ 0 → G w=lam • w → lam=0 ∨ lam=1 ∨ lam=1/2) :
    Function.Bijective (symmetryCoordinateSum G) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    obtain ⟨h0,h1,hh⟩ := symmetry_eigenvectors_independent G u.1 u.2.1 u.2.2
      (by simpa only [zero_smul,ContinuousLinearMap.coe_coe] using Module.End.mem_eigenspace_iff.mp u.1.property)
      (by simpa only [one_smul,ContinuousLinearMap.coe_coe] using Module.End.mem_eigenspace_iff.mp u.2.1.property)
      (Module.End.mem_eigenspace_iff.mp u.2.2.property) hu
    exact Prod.ext (Subtype.ext h0) (Prod.ext (Subtype.ext h1) (Subtype.ext hh))
  · intro x
    obtain ⟨x₀,x₁,xh,hx,h0,h1,hh⟩ := symmetry_eigenvector_decomposition G.toLinearMap hspan hspec x
    refine ⟨(⟨x₀,?_⟩,(⟨x₁,?_⟩,⟨xh,?_⟩)),hx.symm⟩
    · exact Module.End.mem_eigenspace_iff.mpr (by simpa only [zero_smul] using h0)
    · exact Module.End.mem_eigenspace_iff.mpr (by simpa only [one_smul] using h1)
    · exact Module.End.mem_eigenspace_iff.mpr hh

noncomputable def symmetryCoordinateEquiv [FiniteDimensional ℂ V] (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam)=⊤)
    (hspec : ∀ (lam : ℂ) (w : V), w ≠ 0 → G w=lam • w → lam=0 ∨ lam=1 ∨ lam=1/2) :
    SymmetryCoordinates G ≃L[ℂ] V :=
  (LinearEquiv.ofBijective (symmetryCoordinateSum G)
    (symmetryCoordinateSum_bijective G hspan hspec)).toContinuousLinearEquiv

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_DiagonalRealCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real coordinate images inside the diagonal symmetry coordinates -/

namespace DefocusingNLS

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

noncomputable def diagonalRealCoordinates (π : H →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) : H →L[ℝ] SymmetryCoordinates G :=
  ((symmetryCoordinateEquiv G hspan hspec).symm.toContinuousLinearMap.restrictScalars ℝ).comp π

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCoordinateFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical frame gives a continuous inverse on its coordinate image -/

namespace DefocusingNLS

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def HasPhysicalCoordinateFrame (c : H →L[ℝ] V)
    (F : ProfileSymmetryParameters →L[ℝ] H) : Prop :=
  ∃ B : ProfileSymmetryParameters ≃L[ℝ] c.range, ∀ p, (B p : V) = c (F p)

section ComplexCoordinates
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

def HasPhysicalDiagonalFrame (π : H →L[ℝ] W) (G : W →L[ℂ] W)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : W), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (F : ProfileSymmetryParameters →L[ℝ] H) : Prop :=
  HasPhysicalCoordinateFrame (diagonalRealCoordinates π G hspan hspec) F

end ComplexCoordinates

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reconstructing the actual endpoint recurrence from graph coordinates

The frame and coordinate maps are explicit operators.  Their identities
ensure the projected stable recurrence stays in the correct kernel and the
two graph recurrences combine into the original nonlinear endpoint step.
No spectral estimates are assumed by this algebraic supporting lemma.
-/

open Filter Topology
open scoped BoundedContinuousFunction

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableFrameProjection (ζ : F →L[ℝ] E) (π : E →L[ℝ] F) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ζ.comp π

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical initial data in the moving similarity coordinates -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def physicalStartingAmplitude (a : ℝ) (L : Radius) (θ : ℝ) : ℂ :=
  Complex.exp ((-θ : ℝ) * Complex.I) * (L.1 ^ (-2 * a) : ℝ)

@[simp] theorem physicalStartingAmplitude_norm (a : ℝ) (L : Radius) (θ : ℝ) :
    ‖physicalStartingAmplitude a L θ‖ = L.1 ^ (-2 * a) := by
  rw [physicalStartingAmplitude, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [L.2]) _)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphFrameBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded frame normalization for the concrete torus blocks

The stable estimate in the manuscript is only on the coordinate kernel.
Precomposing with the bounded stable projection gives the whole-space
block used by the sequence contraction.  Scaling the finite-dimensional
frame makes the mixed block small without changing that projection.
-/

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def stableProjectedBlock (ζ₀ ζ₁ : F →L[ℝ] E)
    (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E) : E →L[ℝ] E :=
  (stableFrameProjection ζ₁ π₁).comp (A.comp (stableFrameProjection ζ₀ π₀))

noncomputable def stableMixedBlock (ζ₀ ζ₁ : F →L[ℝ] E)
    (π₁ : E →L[ℝ] F) (A : E →L[ℝ] E) : F →L[ℝ] E :=
  (stableFrameProjection ζ₁ π₁).comp (A.comp ζ₀)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_SymmetryRangeGenerator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The diagonal generator data on a fixed contour range -/

open scoped NNReal

namespace DefocusingNLS

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

def HasSymmetryRangeGenerator (S : ℝ≥0 → V →L[ℂ] V) (P : V →L[ℂ] V)
    (hcomm : ∀ t, Commute (S t) P) : Prop :=
  ∃ G : P.range →L[ℂ] P.range,
    (∀ t, projectionSemigroupRestriction S P hcomm t = NormedSpace.exp ((t : ℝ) • G)) ∧
    (∀ (lam : ℂ) (u : P.range), u ≠ 0 → G u = lam • u → lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) ∧
    (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymbolProducts
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Product estimates for the two polynomial coefficients of the actual linearized potential. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

def HasCartesianSymbol (σ : ℝ) (f : E → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, 1 ≤ ‖x‖ →
    ‖iteratedFDeriv ℝ k f x‖ ≤ C*‖x‖^(σ-(k : ℝ))

end DefocusingNLS

end OAI
end


