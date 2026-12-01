-- Prove2me | Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
-- name    : OAIQ533NLSB001
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:31:40.484163+00:00
-- url     : https://prove2.me/theorems/2b112bea-bda4-55ca-ae12-7cd9c48471d9
-- title:
--   Definitions bundle OAIQ533NLSB001 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 937 declarations of OpenAI's Lean: 309 definitions, 8 inductive types or structures, 4 instances and 616 theorems. The definitions and types are `OAI.DefocusingNLS.ExteriorCertificate.exteriorForm`, `OAI.DefocusingNLS.ExteriorCertificate.firstLeading`, `OAI.DefocusingNLS.ExteriorCertificate.inputS`, `OAI.DefocusingNLS.ExteriorCertificate.inputT`, `OAI.DefocusingNLS.ExteriorCertificate.marginPolynomial`, `OAI.DefocusingNLS.HasAngularSpectralSystem`, `OAI.DefocusingNLS.HasCartesianSymbol`, `OAI.DefocusingNLS.HasContractingCoordinateInverse`, `OAI.DefocusingNLS.HasFiniteContourGenerator`, `OAI.DefocusingNLS.HasLogJetBound`, `OAI.DefocusingNLS.HasPhysicalCoordinateFrame`, `OAI.DefocusingNLS.HasPhysicalDiagonalFrame`, `OAI.DefocusingNLS.HasPositiveMatchedDeformation`, `OAI.DefocusingNLS.HasRadialEnergyDecay`, `OAI.DefocusingNLS.HasRadialExterior`, `OAI.DefocusingNLS.HasRadialJordanMode`, `OAI.DefocusingNLS.HasRadialOutgoingExpansion`, `OAI.DefocusingNLS.HasSymmetryContourGenerator`, `OAI.DefocusingNLS.HasSymmetryRangeGenerator`, `OAI.DefocusingNLS.HasUniformLogJetBound`, `OAI.DefocusingNLS.HomogeneousSpectralExpr`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.differentiate`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.eval`, `OAI.DefocusingNLS.HomogeneousSpectralExpr.pow`, `OAI.DefocusingNLS.HorizontalParameters`, `OAI.DefocusingNLS.IsHarmonicRadialEigenpair`, `OAI.DefocusingNLS.IsHarmonicRadialSourcePair`, `OAI.DefocusingNLS.IsRadialLogGaugeEigenpair`, `OAI.DefocusingNLS.IsRadialLogGaugeSourcePair`, `OAI.DefocusingNLS.PhysicalPositiveRadius`, `OAI.DefocusingNLS.PhysicalRealPolynomial`, `OAI.DefocusingNLS.PhysicalUnitSphere`, `OAI.DefocusingNLS.ProfileCertificate.CMatrix`, `OAI.DefocusingNLS.ProfileCertificate.CentralBounds`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage0`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage12`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage16`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage20`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage24`, `OAI.DefocusingNLS.ProfileCertificate.Computed.stage28` and 277 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_AnalyticMatchingColumn`, `DefocusingNLS_Certificates_ComplexPowerBound`, `DefocusingNLS_Certificates_ExteriorFormBounds`, `DefocusingNLS_Certificates_ExteriorFormDeterminant`, `DefocusingNLS_Certificates_ExteriorFormPolynomial`, `DefocusingNLS_Certificates_ExteriorForwardDeterminant`, `DefocusingNLS_Certificates_ExteriorHermitianDisk`, `DefocusingNLS_Certificates_ExteriorLeadingCoefficient`, `DefocusingNLS_Certificates_ExteriorPolynomial`, `DefocusingNLS_Certificates_ExteriorPolynomialDegree`, `DefocusingNLS_Certificates_ExteriorPolynomialInequalities`, `DefocusingNLS_Certificates_ExteriorPositiveEvaluation`, `DefocusingNLS_Certificates_ExteriorQuotientBounds`, `DefocusingNLS_Certificates_ExteriorSlowCone`, `DefocusingNLS_Certificates_ForwardConeTransport`, `DefocusingNLS_Certificates_ForwardHermitianForm`, `DefocusingNLS_Certificates_ForwardMatching`, `DefocusingNLS_Certificates_FreeMatching`, `DefocusingNLS_Certificates_HermitianBoundaryForm`, `DefocusingNLS_Certificates_HomotopyCone`, `DefocusingNLS_Certificates_HorizontalContinuity`, `DefocusingNLS_Certificates_LaguerreHilbert`, `DefocusingNLS_Certificates_LaguerreIntegral`, `DefocusingNLS_Certificates_LaguerreOrthogonality`, `DefocusingNLS_Certificates_LaguerrePolynomial`, `DefocusingNLS_Certificates_LaguerreProjection`, `DefocusingNLS_Certificates_MatchingBoundary`, `DefocusingNLS_Certificates_MatchingColumns`, `DefocusingNLS_Certificates_MatchingHomotopy`, `DefocusingNLS_Certificates_NormalizedMatchingColumns`, `DefocusingNLS_Certificates_NormalizedTailHolomorphy`, `DefocusingNLS_Certificates_PolynomialProjection`, `DefocusingNLS_Certificates_RationalComplexMatrix`, `DefocusingNLS_Certificates_RegularizedSlowSolution`, `DefocusingNLS_Certificates_SeparatorArithmetic`, `DefocusingNLS_Certificates_ShiftedSlowGrowth`, `DefocusingNLS_Certificates_ShiftedSlowSolution`, `DefocusingNLS_Certificates_TailCone`, `DefocusingNLS_Linear_ContinuousYoung`, `DefocusingNLS_Linear_HomogeneousAnnulusScaling`, `DefocusingNLS_Linear_HomogeneousConjugation`, `DefocusingNLS_Linear_HomogeneousContourGenerator`, `DefocusingNLS_Linear_HomogeneousConvolutionWeights`, `DefocusingNLS_Linear_HomogeneousDilation`, `DefocusingNLS_Linear_HomogeneousEnergyComponents`, `DefocusingNLS_Linear_HomogeneousFreeContinuity`, `DefocusingNLS_Linear_HomogeneousFreeFourier`, `DefocusingNLS_Linear_HomogeneousFreeGroup`, `DefocusingNLS_Linear_HomogeneousFreeOperator`, `DefocusingNLS_Linear_HomogeneousHarmonicEigenmode`, `DefocusingNLS_Linear_HomogeneousInvariantSemigroup`, `DefocusingNLS_Linear_HomogeneousLogJetBound`, `DefocusingNLS_Linear_HomogeneousOrderedDerivatives`, `DefocusingNLS_Linear_HomogeneousPhysicalDerivative`, `DefocusingNLS_Linear_HomogeneousPhysicalFrame`, `DefocusingNLS_Linear_HomogeneousPhysicalInjective`, `DefocusingNLS_Linear_HomogeneousPolarL2`, `DefocusingNLS_Linear_HomogeneousPolynomialLaplacian`, `DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier`, `DefocusingNLS_Linear_HomogeneousSchwartzConvolution`, `DefocusingNLS_Linear_HomogeneousSpectralGrowth`, `DefocusingNLS_Linear_HomogeneousSymmetryGenerator`, `DefocusingNLS_Linear_HomogeneousTranslation`, `DefocusingNLS_Linear_HomogeneousWeightedDuhamel`, `DefocusingNLS_Linear_HomogeneousYLocalization`, `DefocusingNLS_Linear_LocalizationFatou`, `DefocusingNLS_Linear_LocalizationFourierEnergy`, `DefocusingNLS_Linear_LocalizationWeightComparison`, `DefocusingNLS_Linear_SchwartzAnnulusSampling`, `DefocusingNLS_Linear_SchwartzCompactContinuity`, `DefocusingNLS_Linear_SchwartzPeriodization`, `DefocusingNLS_Linear_SchwartzSamplingJetBound`, `DefocusingNLS_Nonlinear_CutoffFamilyContinuity`, `DefocusingNLS_Nonlinear_CutoffFiniteJets`, `DefocusingNLS_Nonlinear_CutoffResidualCoefficients`, `DefocusingNLS_Nonlinear_CutoffResidualJets`, `DefocusingNLS_Nonlinear_CutoffResidualSampling`, `DefocusingNLS_Nonlinear_CutoffResidualScaling`, `DefocusingNLS_Nonlinear_DiagonalRealCoordinates`, `DefocusingNLS_Nonlinear_FiniteInvariantInverse`, `DefocusingNLS_Nonlinear_FiniteSymmetryCoordinates`, `DefocusingNLS_Nonlinear_FiniteSymmetryDecomposition`, `DefocusingNLS_Nonlinear_OddPowerNonlinearity`, `DefocusingNLS_Nonlinear_PhysicalCoordinateFrame`, `DefocusingNLS_Nonlinear_PhysicalStartingData`, `DefocusingNLS_Nonlinear_StableGraphFrameBounds`, `DefocusingNLS_Nonlinear_StableGraphReconstruction`, `DefocusingNLS_Nonlinear_SymmetryRangeGenerator`, `DefocusingNLS_Profile_CartesianDirectionalCalculus`, `DefocusingNLS_Profile_CartesianTransportCalculus`, `DefocusingNLS_Profile_NormalizedSlowCone`, `DefocusingNLS_Profile_NormalizedSlowDerivative`, `DefocusingNLS_Profile_NormalizedSlowTail`, `DefocusingNLS_Profile_ProfileCentralEnclosures`, `DefocusingNLS_Profile_ProfileCertificateComparisons`, `DefocusingNLS_Profile_ProfileCertificateRecipe`, `DefocusingNLS_Profile_ProfileCertificateValues`, `DefocusingNLS_Profile_ProfileDenominatorGap`, `DefocusingNLS_Profile_ProfileDeterminantBound`, `DefocusingNLS_Profile_ProfileEntryBounds`, `DefocusingNLS_Profile_ProfileExistence`, `DefocusingNLS_Profile_ProfileJetError`, `DefocusingNLS_Profile_ProfileLinearMap`, `DefocusingNLS_Profile_ProfileMatchingQuotient`, `DefocusingNLS_Profile_ProfileMatrixMajorant`, `DefocusingNLS_Profile_ProfileMatrixProduct`, `DefocusingNLS_Profile_ProfileNonvanishing`, `DefocusingNLS_Profile_ProfileNormalizedBounds`, `DefocusingNLS_Profile_ProfileProductMatching`, `DefocusingNLS_Profile_ProfileQuotientAlgebra`, `DefocusingNLS_Profile_ProfileQuotientContinuity`, `DefocusingNLS_Profile_ProfileStateInterpretation`, `DefocusingNLS_Profile_ProfileTailError`, `DefocusingNLS_Profile_ProfileTaylorBound`, `DefocusingNLS_Profile_ProfileTaylorStep`, `DefocusingNLS_Profile_ProfileZeroCriterion`, `DefocusingNLS_Profile_RadialAngularDensity`, `DefocusingNLS_Profile_RadialAngularScalar`, `DefocusingNLS_Profile_RadialAngularUpperExclusion`, `DefocusingNLS_Profile_RadialBoundaryGap`, `DefocusingNLS_Profile_RadialBoundaryGeometry`, `DefocusingNLS_Profile_RadialClampedPhase`, `DefocusingNLS_Profile_RadialCoreBarrier`, `DefocusingNLS_Profile_RadialDirichletEquation`, `DefocusingNLS_Profile_RadialDirichletKernel`, `DefocusingNLS_Profile_RadialDirichletLinearity`, `DefocusingNLS_Profile_RadialExteriorBoundedExpansion`, `DefocusingNLS_Profile_RadialExteriorCanonical`, `DefocusingNLS_Profile_RadialExteriorErrorField`, `DefocusingNLS_Profile_RadialExteriorExpansion`, `DefocusingNLS_Profile_RadialExteriorExpansionEquation`, `DefocusingNLS_Profile_RadialExteriorJetLimit`, `DefocusingNLS_Profile_RadialExteriorOutgoing`, `DefocusingNLS_Profile_RadialExteriorPolynomial`, `DefocusingNLS_Profile_RadialExteriorShootingData`, `DefocusingNLS_Profile_RadialExteriorShootingFamily`, `DefocusingNLS_Profile_RadialExteriorTailData`, `DefocusingNLS_Profile_RadialExteriorUniformTail`, `DefocusingNLS_Profile_RadialExteriorUnweight`, `DefocusingNLS_Profile_RadialFreeAnnulus`, `DefocusingNLS_Profile_RadialFreeComponents`, `DefocusingNLS_Profile_RadialFreeInitialExistence`, `DefocusingNLS_Profile_RadialFreeInitialField`, `DefocusingNLS_Profile_RadialFreePhysicalNormalization`, `DefocusingNLS_Profile_RadialFreeShootingData`, `DefocusingNLS_Profile_RadialFreeShortBounds`, `DefocusingNLS_Profile_RadialFreeSlowEquation`, `DefocusingNLS_Profile_RadialFreeTaylor`, `DefocusingNLS_Profile_RadialGreenEnergy`, `DefocusingNLS_Profile_RadialGreenOperator`, `DefocusingNLS_Profile_RadialInitialValueExistence`, `DefocusingNLS_Profile_RadialInitialValueMap`, `DefocusingNLS_Profile_RadialInnerCoreLimit`, `DefocusingNLS_Profile_RadialInnerFixedPoint`, `DefocusingNLS_Profile_RadialInnerMap`, `DefocusingNLS_Profile_RadialInnerOutput`, `DefocusingNLS_Profile_RadialInnerShootingData`, `DefocusingNLS_Profile_RadialInnerShootingFamily`, `DefocusingNLS_Profile_RadialJordanChannels`, `DefocusingNLS_Profile_RadialJordanMode`, `DefocusingNLS_Profile_RadialLinearComparison`, `DefocusingNLS_Profile_RadialLinearOperator`, `DefocusingNLS_Profile_RadialMassDerivative`, `DefocusingNLS_Profile_RadialMassDivergence`, `DefocusingNLS_Profile_RadialMatchedBoundary`, `DefocusingNLS_Profile_RadialMatchedGaugeEquation`, `DefocusingNLS_Profile_RadialMatchedSourceGauge`, `DefocusingNLS_Profile_RadialMinimumPrinciple`, `DefocusingNLS_Profile_RadialODEGrowthBound`, `DefocusingNLS_Profile_RadialODEGrowthExpression`, `DefocusingNLS_Profile_RadialOutgoingBoundary`, `DefocusingNLS_Profile_RadialPaperRadius`, `DefocusingNLS_Profile_RadialPhase`, `DefocusingNLS_Profile_RadialPolarDerivative`, `DefocusingNLS_Profile_RadialPotentialDifference`, `DefocusingNLS_Profile_RadialPowerSlope`, `DefocusingNLS_Profile_RadialPressureMeasure`, `DefocusingNLS_Profile_RadialProfileSplice`, `DefocusingNLS_Profile_RadialScalarComparison`, `DefocusingNLS_Profile_RadialScalarCore`, `DefocusingNLS_Profile_RadialScalarDifference`, `DefocusingNLS_Profile_RadialScalarDirichlet`, `DefocusingNLS_Profile_RadialScalarForms`, `DefocusingNLS_Profile_RadialScalarLargePower`, `DefocusingNLS_Profile_RadialScalarProfile`, `DefocusingNLS_Profile_RadialShootingBarrier`, `DefocusingNLS_Profile_RadialShootingContinuity`, `DefocusingNLS_Profile_RadialShootingEquation`, `DefocusingNLS_Profile_RadialShootingInnerEquation`, `DefocusingNLS_Profile_RadialSmallInverse`, `DefocusingNLS_Profile_RadialSmoothBarrier`, `DefocusingNLS_Profile_RadialSmoothBarrierRegular`, `DefocusingNLS_Profile_RadialSmoothRamp`, `DefocusingNLS_Profile_RadialSmoothRampBounds`, `DefocusingNLS_Profile_RadialSpectralCoercivity`, `DefocusingNLS_Profile_RadialSpectralMode`, `DefocusingNLS_Profile_RadialSpectralTesting`, `DefocusingNLS_Profile_RadialSpliceDerivative`, `DefocusingNLS_Profile_RadialSymbolProducts`, `DefocusingNLS_Profile_RadialTruncatedNonlinearity`, `DefocusingNLS_Profile_RadialUniformTailDeformation`, `DefocusingNLS_Profile_RadialVelocityBounds`, `DefocusingNLS_Profile_RadialVelocityEquation`, `DefocusingNLS_Profile_RadialVolterraCalculus`, `DefocusingNLS_Profile_RadialVolterraWeight`, `DefocusingNLS_Profile_RadianFourierContinuity`, `DefocusingNLS_Profile_RadianFourierLocalization`, `DefocusingNLS_Profile_SlowAdjacentParameter`, `DefocusingNLS_Profile_SlowAsymptoticBound`, `DefocusingNLS_Profile_SlowBoundaryEquation`, `DefocusingNLS_Profile_SlowEulerDerivative`, `DefocusingNLS_Profile_SlowEulerDifferentialEquation`, `DefocusingNLS_Profile_SlowEulerEquation`, `DefocusingNLS_Profile_SlowGrowth`, `DefocusingNLS_Profile_SlowHigherDerivatives`, `DefocusingNLS_Profile_SlowIntegralIdentification`, `DefocusingNLS_Profile_SlowJetUniqueness`, `DefocusingNLS_Profile_SlowKernelDerivative`, `DefocusingNLS_Profile_SlowKernelDomination`, `DefocusingNLS_Profile_SlowKernelEndpoint`, `DefocusingNLS_Profile_SlowKernelIntegrability`, `DefocusingNLS_Profile_SlowKummerEquation`, `DefocusingNLS_Profile_SlowLaguerreDecay`, `DefocusingNLS_Profile_SlowLaguerreRecurrence`, `DefocusingNLS_Profile_SlowLaguerreTail`, `DefocusingNLS_Profile_SlowLaplaceRepresentation`, `DefocusingNLS_Profile_SlowMatchingColumns`, `DefocusingNLS_Profile_SlowPositiveRay`, `DefocusingNLS_Profile_SlowRecurrenceBridge`, `DefocusingNLS_Profile_SlowShiftEquation`, `DefocusingNLS_Profile_SlowSlitDomination`, `DefocusingNLS_Profile_SlowSlitKernel`, `DefocusingNLS_Profile_SlowSpatialBoundary`, `DefocusingNLS_Profile_SlowSpatialDifferentiability`, `DefocusingNLS_Spectrum_SpectralAngularMeasure`, `DefocusingNLS_Spectrum_SpectralCircularExistence`, `DefocusingNLS_Spectrum_SpectralCircularField`, `DefocusingNLS_Spectrum_SpectralCoerciveInverse`, `DefocusingNLS_Spectrum_SpectralCoercivePenalty`, `DefocusingNLS_Spectrum_SpectralComplexLinear`, `DefocusingNLS_Spectrum_SpectralHarmonicEnergy`, `DefocusingNLS_Spectrum_SpectralHarmonicForm`, `DefocusingNLS_Spectrum_SpectralHarmonicObservation`, `DefocusingNLS_Spectrum_SpectralL2Multiplier`, `DefocusingNLS_Spectrum_SpectralPolynomialEquation`, `DefocusingNLS_Spectrum_SpectralPolynomialExpansion`, `DefocusingNLS_Spectrum_SpectralPolynomialJet`, `DefocusingNLS_Spectrum_SpectralPolynomialResidual`, `DefocusingNLS_Spectrum_SpectralRadialCoreSpace`, `DefocusingNLS_Spectrum_SpectralRadialEnergySpace`, `DefocusingNLS_Spectrum_SpectralRadialObservation`, `DefocusingNLS_Spectrum_SpectralRadialTraceKernel`, `DefocusingNLS_Spectrum_SpectralRemoteSymbol`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB004` and `OAIQ533NLSB005`; the statements `OAI_DefocusingNLS_spectralCaseI_comparisons` and `OAI.DefocusingNLS.spectralRemote_uniform_exponent`; the proofs of `OAI.DefocusingNLS.spectralRemote_uniform_exponent`, `OAI.DefocusingNLS.spectralTurning_boundary_systems`, `OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection` and `OAI.DefocusingNLS.spectralTurning_uniform_boundary_systems`.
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
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus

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

def centerB : ℤ := 33477607
def centerZ : ℤ := 270506819

end SeparatorArithmetic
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

theorem det_backwardMatrix (M s t : ℂ) : (backwardMatrix M s t).det = t * (t - M) := by
  simp [backwardMatrix, Matrix.det_fin_two]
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radian Fourier normalization for a localized Fourier polynomial

The torus characters in the manuscript are exp(i n·y/L), while Mathlib's
Fourier transform uses exp(-2π i y·ξ). We rescale the transform explicitly.
-/

open MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The localized physical Fourier polynomial, before zero extension is needed. -/
noncomputable def localizedFourierPolynomial (L : ℝ) (χ : 𝓢(E, ℂ))
    (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) (y : E) : ℂ :=
  χ (L⁻¹ • y) * ∑ n ∈ S, v n * Complex.exp ((⟪L⁻¹ • y, (n : E)⟫ : ℝ) * Complex.I)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeContinuity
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialAverage_nonneg (f : ℝ → ℝ) (t : ℝ)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f (t*s)) : 0 ≤ radialAverage f t := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s hs
  exact mul_nonneg (hf s hs) (pow_nonneg hs.1 _)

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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialAverage_scaling (f : ℝ → ℝ) (r : ℝ) :
    r^12*radialAverage f r = ∫ t in (0 : ℝ)..r, f t*t^11 := by
  have h := mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1)
    (f := fun t => f t*t^11) r
  simp only [zero_mul,one_mul] at h
  rw [← h]
  unfold radialAverage
  have he : (fun t : ℝ => f (t*r)*(t*r)^11) =
      fun t => r^11*(f (r*t)*t^11) := by
    funext t
    rw [mul_comm t r]
    ring
  rw [he,intervalIntegral.integral_const_mul]
  ring

theorem hasDerivAt_radialAverage (f : ℝ → ℝ) (hf : Continuous f) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (radialAverage f) (f r/r-12*radialAverage f r/r) r := by
  have hc : Continuous (fun t : ℝ => f t*t^11) := hf.mul (continuous_id.pow 11)
  have hi := (hc.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hp := (hasDerivAt_id r).pow 12
  have he : radialAverage f =ᶠ[𝓝 r]
      (fun t => (∫ s in (0 : ℝ)..t, f s*s^11)/t^12) := by
    filter_upwards [eventually_ne_nhds hr] with t ht
    exact (eq_div_iff (pow_ne_zero 12 ht)).2 (by
      simpa only [mul_comm] using radialAverage_scaling f t)
  convert! (hi.div hp (pow_ne_zero 12 hr)).congr_of_eventuallyEq he using 1
  all_goals try with_reducible_and_instances rfl
  rw [← radialAverage_scaling f r]
  simp only [Pi.pow_apply,id_eq]
  field_simp [hr]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDirichletLinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity and linearity of the radial Dirichlet inverse. -/

open MeasureTheory Set
namespace DefocusingNLS

theorem radialDirichletKernel_nonneg (R r : ℝ) (f : ℝ → ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hf : ∀ t ∈ Icc 0 R, 0 ≤ f t) :
    0 ≤ radialDirichletKernel R f r := by
  apply intervalIntegral.integral_nonneg hrR
  intro t ht
  have ht0 : 0 ≤ t := hr.trans ht.1
  apply mul_nonneg ht0 (radialAverage_nonneg f t ?_)
  intro s hs
  exact hf _ ⟨mul_nonneg ht0 hs.1,(mul_le_of_le_one_right ht0 hs.2).trans ht.2⟩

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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVolterraWeight
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInitialValueMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVolterraCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialVolterra_congr (f g : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hfg : EqOn f g (Icc 0 r)) : radialVolterra f r=radialVolterra g r := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr] at ht
  dsimp only
  rw [radialAverage_congr f g t ht.1 (fun s hs => hfg ⟨hs.1,hs.2.trans ht.2⟩)]

theorem radialVolterra_zero (f : ℝ → ℝ) : radialVolterra f 0=0 := by
  simp only [radialVolterra,intervalIntegral.integral_same]

theorem radialVolterra_radial_equation (f : ℝ → ℝ) (hf : Continuous f)
    (r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (radialVolterra f)) r+11/r*deriv (radialVolterra f) r=f r := by
  have he : deriv (radialVolterra f)=fun t => t*radialAverage f t := by
    funext t
    exact (hasDerivAt_radialVolterra f hf t).deriv
  have hd := ((hasDerivAt_id r).mul (hasDerivAt_radialAverage f hf r hr)).deriv
  change deriv (fun t : ℝ => t*radialAverage f t) r = _ at hd
  simp only [id_eq] at hd
  rw [he,hd]
  dsimp only
  field_simp [hr]
  ring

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

def radialAmplitudeClamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem radialAmplitudeClamp_mem (lo hi x : ℝ) (h : lo ≤ hi) :
    radialAmplitudeClamp lo hi x ∈ Icc lo hi :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem radialAmplitudeClamp_eq (lo hi x : ℝ) (hx : x ∈ Icc lo hi) :
    radialAmplitudeClamp lo hi x=x := by
  simp only [radialAmplitudeClamp,min_eq_right hx.2,max_eq_right hx.1]

theorem radialAmplitudeClamp_lipschitz (lo hi : ℝ) :
    LipschitzWith 1 (radialAmplitudeClamp lo hi) :=
  (LipschitzWith.id.const_min hi).const_max lo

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

noncomputable def radialTruncatedNonlinearity (p : ℕ) (lo hi : ℝ)
    (V : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (radialAmplitudeClamp lo hi x)^p-V r*radialAmplitudeClamp lo hi x

theorem continuous_radialTruncatedNonlinearity (p : ℕ) (lo hi : ℝ)
    (V : ℝ → ℝ) (hV : Continuous V) :
    Continuous (Function.uncurry (radialTruncatedNonlinearity p lo hi V)) := by
  unfold radialTruncatedNonlinearity radialAmplitudeClamp Function.uncurry
  fun_prop

theorem radialTruncatedNonlinearity_bound (p : ℕ) (lo hi C : ℝ)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ 1) (hC : 0 ≤ C)
    (V : ℝ → ℝ) (r : ℝ) (hV : ‖V r‖ ≤ C) (x : ℝ) :
    ‖radialTruncatedNonlinearity p lo hi V r x‖ ≤ 1+C := by
  have hx := radialAmplitudeClamp_mem lo hi x hlohi
  have hx0 := hlo.trans hx.1
  have hx1 := hx.2.trans hhi
  have hnorm : ‖radialAmplitudeClamp lo hi x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg hx0] using hx1
  calc
    ‖radialTruncatedNonlinearity p lo hi V r x‖ ≤
        ‖(radialAmplitudeClamp lo hi x)^p‖+‖V r*radialAmplitudeClamp lo hi x‖ :=
      norm_sub_le _ _
    _ ≤ 1+C := by
      rw [norm_pow,norm_mul]
      exact add_le_add (pow_le_one₀ (norm_nonneg _) hnorm)
        ((mul_le_mul hV hnorm (norm_nonneg _) hC).trans_eq (mul_one C))

theorem radialTruncatedNonlinearity_lipschitz (p : ℕ) (lo hi C : ℝ)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ 1) (hC : 0 ≤ C)
    (V : ℝ → ℝ) (r : ℝ) (hV : ‖V r‖ ≤ C) (x y : ℝ) :
    ‖radialTruncatedNonlinearity p lo hi V r x-
        radialTruncatedNonlinearity p lo hi V r y‖ ≤ ((p : ℝ)+C)*‖x-y‖ := by
  have hx := radialAmplitudeClamp_mem lo hi x hlohi
  have hy := radialAmplitudeClamp_mem lo hi y hlohi
  have hdiff : ‖radialAmplitudeClamp lo hi x-radialAmplitudeClamp lo hi y‖ ≤ ‖x-y‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using
      (radialAmplitudeClamp_lipschitz lo hi).dist_le_mul x y
  have hp := unit_interval_power_difference p _ _
    ⟨hlo.trans hx.1,hx.2.trans hhi⟩ ⟨hlo.trans hy.1,hy.2.trans hhi⟩
  unfold radialTruncatedNonlinearity
  rw [show (radialAmplitudeClamp lo hi x)^p-V r*radialAmplitudeClamp lo hi x-
      ((radialAmplitudeClamp lo hi y)^p-V r*radialAmplitudeClamp lo hi y)=
      ((radialAmplitudeClamp lo hi x)^p-(radialAmplitudeClamp lo hi y)^p)-
        V r*(radialAmplitudeClamp lo hi x-radialAmplitudeClamp lo hi y) by ring]
  calc
    _ ≤ ‖(radialAmplitudeClamp lo hi x)^p-(radialAmplitudeClamp lo hi y)^p‖+
        ‖V r*(radialAmplitudeClamp lo hi x-radialAmplitudeClamp lo hi y)‖ := norm_sub_le _ _
    _ ≤ (p : ℝ)*‖x-y‖+C*‖x-y‖ := by
      rw [norm_mul]
      exact add_le_add (hp.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _)))
        (mul_le_mul hV hdiff (norm_nonneg _) hC)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorErrorField
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialExteriorMatrixBound_pos (ν : ℂ) : 0 < radialExteriorMatrixBound ν := by
  unfold radialExteriorMatrixBound
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialPolynomialEuler_coeff (P : ℂ[X]) (k : ℕ) :
    (radialPolynomialEuler P).coeff k=(-2*(k : ℂ))*P.coeff k := by
  cases k with
  | zero => simp [radialPolynomialEuler]
  | succ k =>
    simp only [radialPolynomialEuler,coeff_C_mul,coeff_X_mul,coeff_derivative]
    push_cast
    ring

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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialExteriorExpansion_constant (ν : ℂ) (n : ℕ) (m : ℂ) (j : ℕ) :
    (radialExteriorExpansion ν n m j).coeff 0=m := by
  induction j with
  | zero => simp [radialExteriorExpansion]
  | succ j ih => simp [radialExteriorExpansion,ih]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorExpansionEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorBoundedExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded extensions of the finite exterior expansion and its normalized residual. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorPolynomialFunction_tendsto (P : ℂ[X]) :
    Tendsto (radialExteriorPolynomialFunction P) atTop (nhds (P.coeff 0)) := by
  have hx : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (nhds 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    simp [neg_mul]
  have hc : Continuous (fun x : ℝ => P.eval (x : ℂ)) := by fun_prop
  simpa only [radialExteriorPolynomialFunction,Function.comp_def,Complex.ofReal_zero,
    Polynomial.coeff_zero_eq_eval_zero] using! hc.continuousAt.tendsto.comp hx

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the nonlinear exterior error equation. -/

namespace DefocusingNLS

noncomputable def radialExteriorUnweight (κ : ℝ) (v : ℝ → ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  Real.exp (-κ*t) • v t

theorem radialExteriorUnweight_norm (κ t : ℝ) (v : ℝ → ℂ × ℂ) (C : ℝ)
    (hv : ‖v t‖ ≤ C) :
    ‖radialExteriorUnweight κ v t‖ ≤ Real.exp (-κ*t)*C := by
  simp only [radialExteriorUnweight,norm_smul,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left hv (Real.exp_nonneg _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorJetLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded polynomial residual data and decay after removing the exterior weight. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialExteriorUnweight_tendsto (κ : ℝ) (hκ : 0 < κ) (v : ℝ →ᵇ ℂ × ℂ) :
    Tendsto (radialExteriorUnweight κ v) atTop (nhds 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-κ*t)) atTop (nhds 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hκ) using 1
    all_goals try with_reducible_and_instances rfl
    funext t
    simp [neg_mul]
  have hb := he.mul_const ‖v‖
  simp only [zero_mul] at hb
  apply squeeze_zero_norm' _ hb
  exact Eventually.of_forall (fun t => radialExteriorUnweight_norm κ t v ‖v‖ (v.norm_coe_le_norm t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorUniformTail
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence provides a single tail on which cutoff removal is valid. -/

open Polynomial Set Filter
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialPolynomialJet_tendsto (P : ℂ[X]) :
    Tendsto (radialPolynomialJet P) atTop (nhds (P.coeff 0,0)) := by
  have h0 := radialExteriorPolynomialFunction_tendsto P
  have h1 : Tendsto (radialExteriorPolynomialFunction (radialPolynomialEuler P)) atTop (nhds 0) := by
    simpa only [radialPolynomialEuler_coeff,Nat.cast_zero,mul_zero,zero_mul] using
      radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler P)
  exact h0.prodMk_nhds h1

theorem radialExterior_corrected_jet_tendsto (κ : ℝ) (hκ : 0 < κ) (P : ℂ[X])
    (v : ℝ →ᵇ ℂ × ℂ) :
    Tendsto (fun t => radialPolynomialJet P t+radialExteriorUnweight κ v t) atTop
      (nhds (P.coeff 0,0)) := by
  simpa only [add_zero] using (radialPolynomialJet_tendsto P).add
    (radialExteriorUnweight_tendsto κ hκ v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem HasRadialOutgoingExpansion.tendsto {ν : ℂ} {n : ℕ} {m : ℂ} {Z : ℝ → ℂ × ℂ}
    (h : HasRadialOutgoingExpansion ν n m Z) : Tendsto Z atTop (nhds (m,0)) := by
  obtain ⟨j,v,T,hκ,heq⟩ := h
  have hκ0 : 0 < 2*(j : ℝ) := by
    have hL : 0 ≤ (2*(n : ℝ)+1)*‖m‖^(2*n) := by positivity
    linarith [radialExteriorMatrixBound_pos ν]
  have hl : Tendsto (fun t => radialPolynomialJet (radialExteriorExpansion ν n m j) t+
      radialExteriorUnweight (2*(j : ℝ)) v t) atTop (nhds (m,0)) := by
    simpa only [radialExteriorExpansion_constant] using
      radialExterior_corrected_jet_tendsto _ hκ0 (radialExteriorExpansion ν n m j) v
  apply hl.congr'
  filter_upwards [eventually_ge_atTop T] with t ht
  exact (heq t ht).symm

theorem HasRadialOutgoingExpansion.congr {ν : ℂ} {n : ℕ} {m : ℂ} {Z W : ℝ → ℂ × ℂ}
    (h : HasRadialOutgoingExpansion ν n m Z) (he : ∀ᶠ t in atTop, Z t=W t) :
    HasRadialOutgoingExpansion ν n m W := by
  obtain ⟨j,v,T,hκ,hZ⟩ := h
  obtain ⟨U,hU⟩ := eventually_atTop.mp he
  refine ⟨j,v,max T U,hκ,?_⟩
  intro t ht
  rw [← hU t ((le_max_right _ _).trans ht)]
  exact hZ t ((le_max_left _ _).trans ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorCanonical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_NormalizedSlowDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeSlowEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateRecipe
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

def centerB : ℚ := 33477606871236 / 100000000000000
def centerZ : ℚ := 270506819293654 / 100000000000000
def radius : ℚ := 1 / 100000000

def parameterB : QMatrix := ⟨⟨0,-1⟩,0,⟨0,-1⟩,⟨0,-1⟩⟩
def parameterZ : QMatrix := ⟨⟨0,-1⟩,⟨0,-1⟩,0,0⟩
def majorant : RMatrix :=
  Matrix2.add (Matrix2.map RationalComplex.absOne parameterB)
    (Matrix2.map RationalComplex.absOne parameterZ)

def factor (n : ℕ) : QMatrix :=
  ⟨⟨(n : ℚ)-5, -centerB-centerZ⟩, ⟨0,-centerZ⟩,
   ⟨(n : ℚ),-centerB⟩, ⟨(n : ℚ),-centerB⟩⟩

structure State where
  value : QMatrix
  derivB : QMatrix
  derivZ : QMatrix
  error : RMatrix
  deriving DecidableEq

def initial : State := ⟨Matrix2.one, Matrix2.zero, Matrix2.zero, Matrix2.zero⟩

/-- All four right-hand sides use the old state, as in the supplement. -/
def step (n : ℕ) (s : State) : State :=
  let inv : RationalComplex := ⟨((n : ℚ)+1)⁻¹,0⟩
  { value := Matrix2.scale inv (Matrix2.mul (factor n) s.value)
    derivB := Matrix2.scale inv (Matrix2.add (Matrix2.mul parameterB s.value)
      (Matrix2.mul (factor n) s.derivB))
    derivZ := Matrix2.scale inv (Matrix2.add (Matrix2.mul parameterZ s.value)
      (Matrix2.mul (factor n) s.derivZ))
    error := Matrix2.scale (((n : ℚ)+1)⁻¹)
      (Matrix2.add
        (Matrix2.mul (Matrix2.add (Matrix2.map RationalComplex.absOne (factor n))
          (Matrix2.scale radius majorant)) s.error)
        (Matrix2.mul majorant (Matrix2.add
          (Matrix2.map RationalComplex.absOne s.derivB)
          (Matrix2.map RationalComplex.absOne s.derivZ)))) }

/-- Descending multiplication of factors 33 through 0. -/
def result : State := (List.range 34).foldr step initial

def changeBound : ℚ := 40*radius + 50000*radius^2

def denominatorGap : ℚ :=
  234/100 - (318/100)*centerZ/5 -
    ((1+(centerZ+radius)/5)*changeBound+(318/100)*radius/5) -
    ((centerZ+radius)/5*changeBound+(318/100)*radius/5)

def jetError : ℚ :=
  (1/1000000000000+50000*radius^2+(283/1000)*radius*changeBound)/(1-changeBound)

def tailError : ℚ :=
  (2*(centerZ+radius)/5)*(62/10000000000000)/((6/10)*(1-changeBound))

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateValues
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem transition4 : step 30 (step 31 (step 32 (step 33 (stage0)))) = stage4 := by
  decide +kernel

def stage8 : State :=
  ⟨⟨⟨(-19183182109167059028153871103976209245897701785040553712618576418784797308325928042083077948467753760162710101687144321881 / 28596021300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-141140608647260434668577809928917967347467790238711645042885124510409542448039116086793243996380049420848177 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-9620061580367327930488936173686715316909442375047654763422119772296265869162013669787350610814879074691556598647166389331 / 28596021300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-140873859225544709302290692288343668102881174887352537030061446016972346884421942371003301769295043948409 / 706074600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(418850044548804336415501124027308674694714815693054471165460546299030547571422575934677275955850985498710639426952698099 / 185688450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-131840797987759622391185858488994612650044958022946337223469354097647618937820817272414238178072299258588833 / 35745026625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(21664448810679976317235747345658271275317334971748361583410119569400526671477740510748573739814168763525643313066813783 / 190640142000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-186858159417180029080806613432467772127667362295851754108798468357068156644272237368737707894205187182487123 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-31861017031315643610688542078351262352452847068283523663272448784322590378892381063491246229612851600042787 / 114384085200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (308687211900335695252224095930946457502135288790473195807037512143292837951422760916123303421 / 2287681704000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1139079464362801452147793966874326878209775181347632228922786108183898488179931942371003301769295043948409 / 19064014200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (536027232394205861173053572784865314417172308427882185387430261949500281713903321518406141 / 7060746000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-78125292492416664691454742549145214430038200112552382006044356569662090407366957656796203946227206454047819 / 81702918000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-242522208908998223527785759840708553996984886525228522536478656654757324350586343963965729641 / 326811672000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-38321590398979937665364971999108384253046283119452950578389941058841349673614349409265226418997081336352333 / 114384085200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-151556340006502770948494852907428553589977126746235624873104819928785580553172509178530696333 / 2287681704000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-161480006239858270570763608118163724754062259203493349408545349332400757135692914728757414692913675794637167 / 285960213000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1203516872447373928029126443531668828367614538053529065270769320857107131819264844410544312749 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-32444798450018820830905114775575655882605294126775857460865299931991137241842735462568816293473070105592061 / 142980106500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (233918706278213991533733776598711126334933656208122223292673520324153553585553447501729829 / 42364476000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-7408957354066064543488415886119370782607403824964421564519882519427157071575806093162724357811092921857409 / 8665461000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-6348322884931932448708662311208771853978691210283829769473667700270208945957007100132837290279 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-2733884644335666217055492173226883358273478927247102177609575146514747718891049306747106269021500790743401 / 6354671400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-2171121187196341565561547351917425734301659978697049784325342667324174679171488988081281224331 / 5719204260000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(566377511226608322590788655581111570939234590556101389296058267590569060364922035583195729779 / 1143840852000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62751803148721883837745463911114657466688108951100501583656818847142411930966332911603854607 / 317733570000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3665126292590030638454098321814836766532331612765827065586676277803626657385116117897938963729 / 3812802840000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (154605938264545326722169208504872674322375535688897628790295031710117514454139625726382938437 / 381280284000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition8 : step 26 (step 27 (step 28 (step 29 (stage4)))) = stage8 := by
  decide +kernel

def stage12 : State :=
  ⟨⟨⟨(-42484418223416255090294860159839434217681137411147716312471732235809512494183990402665627678913946927278841115836317485658922521472085323038060657729070753982479414746019975803198563 / 21375525921750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6966997465219026101914172225404643101494298088816653869307271511738149247743713279089664768368400551956928660781257094744236196245764784438273584421680313987872372141 / 160316444413125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-7075253213814904339133152906026649939148685813472099912875620199188920014208595210165079558882757728771582220780871264010984956495700688717486285388169235874300369414096547286479271 / 12825315553050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (677541494117065040402758303939425264248802606881536520035026646869145249128849950310550440261464894561861124564384505346259300116212482879382447464874124518738226423 / 2331875555100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-40848842254399201394886159914550133814115754309853422240584998770949126287241600031935816435609894674823676393529068836371157802722904422343935580187465751854179895292369067807833 / 14947920225000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-24143893048040500409616694051930849689933723983800037947917757598433170800231613395017235226191435115256354946113647309278166803852026314787794353323936135077563760491 / 4164063491250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4652591904293269723259190407655048462683336631215670981447554968182239763847309125684412167278066491631471595126946971242613569489333191821476289658231236707997108962162599589872697 / 2914844443875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-9027730972903265681630548049301994620757044022036650826206827204110763273671567943025452016110742521584584392675038413227087062029073159294801014487775616489493455653 / 7287111109687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-43731757336431408185744825002197502401620881745305894821601963537355667398314552098845004729256452267867284125500737971916641463234094121094789625125295316699612297901 / 427510518435000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (21556879454232536650722244932181267255211950724814519304035382660168802456633257254270626402167081451947867968733833598048081412617728322361904828617826781 / 25650631106100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(55398841126128541594939071126371123569210940742593729498994090440709799276998920476778483382793594974081836443891969113861764676146160767923206922113615369706120490653 / 641265777652500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6831862255240670062659496718458134309844747873686343796705698584083994387691752425998001243647460578448163509403958274222353957452587136782556105534397 / 28500701229000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-3467256881291405367491312508451969548979772785840223154388754864186296411604482984207319935738104124232400181702925224895033450969371801666381010010560069533580629476461 / 1282531555305000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3281579810811850298428779094995859688389116441335818247338379921864921872765614651559845114707396077730514244619936680794647722846013589480586972333114267 / 3664375872300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-771965697931090163972418670416464053721221830842597777095489225647108348138820522929497212687661414738387680672330858275801152502745661547130782719603116689511077875009 / 1282531555305000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (15854573535930956870659860391596157482350327154837544983877101194975703922044426615476320754061154777869393402172544080075700842859641142370335978856625019 / 25650631106100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-3249879480001982534452540793570599828198532088347963940624108756616652008428062949234249987841104542760667244189723946128997058814325200500063800559834050096404915173 / 2955141832500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (9211214684455638121411547624571102167298792399370900782032601416915478568406673864261854831836507500508269722069430808113728738822559603970963965825683 / 9327502220400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-12390161460726012745507222936898840098345282389106488797450066677185989635524621361553213158766242561320345380825553525603405606623971958060329675650744311474775848491 / 53438814804375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4516029613107629550359930073087442117657060966883449057382694308820249652616997969456959012809037285379870209450064186899714000009425611283567439268103 / 9327502220400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-73715092799361505290563519831538740436514800581821587699385042513583643489025775996400975207321538572508688718751960734399375973310210064744549328501066801393656467981 / 19432296292500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1362317944572998663384497311834564156280204427857950700694941930937397250243941615622238826514413492470930526144513718009277052913960587133091518549891 / 3587500854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4620902872114092473137672543285862579516353010541102921769866867946630527010585263250475932018729047583647919985500148930310001173437899532967318789706187878195488827 / 3429228757500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (14056998408111109022335559726602202298961626174761240800113555768752867165055600348366617696601523610041008537518196527214904665003389285047367765348573 / 46637511102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(515690778751742816774697244736674736127071069669067327621965312905780892043383361242957743183579824371754721175918761818537639212233825942912833821179693 / 213755259217500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12236893499581549749540093062357068182149223065373156438633936004771674651590697999757182163712976475989800594582169143642624484818362083651412742507897 / 13940560383750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (13546558837111894241263046248883614419817204444360313570499723978081330889118963015579157735739699383319303885063302655883464041354514078730211548654055589 / 2331875555100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (898215070246969769292802072238376068751588569140560658864015170398213972485310928084069535688021473730479052357926190283841680791533844261028108087434513 / 413719856550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition12 : step 22 (step 23 (step 24 (step 25 (stage8)))) = stage12 := by
  decide +kernel

def stage16 : State :=
  ⟨⟨⟨(-2707619760753738454307902183909268677156195658964499964710960735334808143359959856326587173753169270089487622007267941934579009261781892127920633774803571612382216891124950406155012786815395731168756218309912234150084297683369919796704348979 / 2010368212940587500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1040020918002184614014192814072990027710003086092421349284075397411041969596452943542388920039660777793041131705300389439223125241000199965518521904604528861750493271267562177518441221169193371843791839617903425370612746466456301 / 351814437264602812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(165801568608801284577758256068806210283168045235807469771315721118793243384878860459457994971415977856123913707946770788140221897689622986350580256946863936809257563243886212843515037619727733136001779742356188949082481939804627313352110333 / 4138993379583562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2085320544774925786622606194471052847078514233851275664386170854484842792730824414850335057177693424397781161468322343958190691656621533963522917723164921089416357866445658549699177393655215819848561689814373160505757330394399 / 2039503984142625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-5379570885566818917498352445778788943919163797509479920681273321568691847094278560399292033787222061626216773106741759813546156146409835404392286804245874902631955892189999287549738746085157038558664082096838218691266325275819378174787588151 / 558435614705718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-8072387735802273469179792924466376054077677536324568976838834758889519153505196545146569673305272862498070506370761949098881058998846757523037565961347467096887032785615533656361038018749586874846345305851135865823657659746893 / 19545246514700156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-984464652511578340957437775249117925618109792946661470728851829644424138009373065108385409592436628264081079709406417254757326990908516023360415662211317068278428049712466374314138222240153360721953073843097052773042184908558716450563828737 / 355368118449093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1250530996393692989968027919055355105616079287223796187221176026630293134887785431017191647581065054889101536531148663796462564257645198591347944137132759879403661247449800388330843137447815855126892722878366300035833695718261 / 1002320334087187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(265627265201626917920765880734316261663795466852007827558191914731399074388067134459802226708459278173900498083617492713748559872738961936326072510911361043187236281533536782154039115524929129410964025621654003544641869692334297 / 156361972117601250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (108885705064951501930333955616649199373978108097789681033743550802721026396525480960601498018181133090565671519216792606115485107031980459422478699728006327278145143511901833628723514380327552029062180248549921117 / 98754929758485000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(357294473756576956593056303531900999273169179426038025663661526281183597025750138124291949271087448129685742401414547082414099671456399623117675890360852214907835303119267881016960805631656819511697428269313248895132806548079 / 579118415250375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3968840893684899367218595569441309660510055651639586124461051659165732790829196842958770481352880336534803302457629492477167715296987043128484183070910511090777079639497877084932203922136421727088240377480710571 / 61185119524278750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-490084360120248810464344772410312791418262061632202168734457198694947086850565224364379193877656088496070134124406390402819193057120779430480183379404363991751736062837079092623203283568844369274351682713507924849242310028248559 / 469085916352803750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4933176489328475289493597644381727946300279422642456437958903240327713703654526089790013575654007650849225871413655910148019021398880551419994613075560107470713278984323116089434720247933359152639618002253787898247 / 804147285176235000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(114154324414697151884190946167172449088472269868531499890237132654265956838154820502666220399406217239681324545540134349535591074553537297448753992474740697567939963593397016183031984241668461401848239985779262440943443902739529 / 201036821294058750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2052452000525635597418401262290246618923530889495891132764626031329052217012268885429551277412136590317520973738324676332768881613767453421305167555110813074056779714348574052648660948239537772218087465435278797039 / 1125806199246729000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(733915627174850832515290104963903546304589125892782306822084673294059795157154331747589681803195318045240853431151670849250745407436707427739837675815568390391637368623441685609234683515281384228214083113590564338512474286565749 / 703628874529205625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1496005112810105512283356304032613101219439792495790606853157888517859755542570609901748137980537433785644654432478492659236260612543683899553572331242450557689328413614057327032430005391060487509571420173104119 / 465593961640500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(272626141085609069441063559227066726967387726484788497653028397301774677077899436373921214798237071496280288988165378841637768958284724126986206252170813958167484813472647213417260425718308363374982473272519233089261205551836377 / 351814437264602812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (632965700892176319101315366287332060341404061799065255958966627551701924532538537360902586112029208236973046188340146336173846537309619263809996424568770510332873786617653816138241999503580679176381157180190847 / 715615433032500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4704394415982362091023585528140628884733900885659502255762279790286752394767094712620727373486322348129539447737265536776306187063459561114935621568398464557382913218748359362689064563909888407610186184421882058102040925900013 / 919776306574125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (421316563904520898581084499847608766711035784168587436581419455603598094387632057244041251527445637974459405365566518954365465117185593867671934864831249611004077396267783609155571788656353972496233922010745026413 / 62544788847040500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-12604418761955453392422966683492617183103796806830461669800369612567138609640301810065031693679037446583894881156404569656132347426273086454838935380099125473947690026080502995635941565664257651932831965143286707555776373713489 / 15636197211760125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (295480970636049706736504545410113261173345774051233396336694343563580118782171117808213681484550946525161183586077729808059022821358086263700881169847753852402661493165217456481227911960075881810032178475400940559 / 104241314745067500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(1575895865659289765883939253258524114307628688832425409914465656903982218503851203940436711695496169864077543957743297389068578361379091358336941480098358706040227753630187364934869174048781218676745127614211957761 / 161753764259587500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (786645301185692209022066502308792271167588035798591414166564577817085151812594840592010817579735760208810191178193366095088118345694979084918317879652626623529564733494984555676180514797663524815838404472202736481 / 226977056299743750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (17763730459860019262276333196128080492374185779647234328156536705061972482076521420919793252874203348499986211185990718265279315079554541789750786838832607189390841542334656343840287088109518346391358828279098038457 / 721670640542775000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (850014007685852101222383936413398641255998673717517290310667288889343307722267735198696213469911262310981686638760909220826991758320878736139931892419325465294591414442610162921661307091131445298543642135066767527 / 95731819663837500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition16 : step 18 (step 19 (step 20 (step 21 (stage12)))) = stage16 := by
  decide +kernel

def stage20 : State :=
  ⟨⟨⟨(11625499508978271248454596670654453965246218257327216870039766074595324490988155967706733062952244765179081350397773512957356840843926328200084115290426737729741221357345762460684170994338542926656633003941618103108483769193061233630946847002255224162920600578720175022943509196685551377776783558134789 / 2936051394626412562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (71137893277403653417982000452002671321298979103667519167984993494817159346108496165680210039661037873688008369162027758380906732195802356106469199178656683791183505025304756497205632141454174690237787932115556249673119277779989289243094099441978410056488540269650111204620902195988327201 / 20185353338056586367187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2742212839913491781654551508430538869047484056804833207917426949272562100345652614789024514863470878967567848022194643465421319346081432797440801611375471785333943226922876006361331941535237070513568953788123670879957880474168877995966571949185609465364510260920034965679669009100312952071478301528911 / 1699819228467923062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (947096949575511770984994608641664203238293519305243585184874491120113440503028533599759006411158383462189389330665898973927877267812141592627186004902016329758560380157543007638297160604988692455078166103278710817893437306267400324921990347344953617492255481398411723236339828582169107 / 2197045261285070625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-88139582872010484288638376643847983990800026533676528873503466235129994345807172445627561057732879011192806425050018832888025442501417494383958546876518042311610768341354042393814905814710719152734733067626013914212800274879020846757187396342707714094354318494945124816555665112786552070790681205329497 / 16148282670445269093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2108157469428115911470131799345015721213764594127680227498798369051596812072373878687411440490615153988639713064055609067664344579660317046295815868442892543702372667502769098637527950815629543905120182327843006357978400083058521754770621556161703860934004310204888449063253518160782447819 / 161482826704452690937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(336521298660008682244874845395195795596756810151088145136153053684848028246580662888786558680109380983517725677190915522670730515532736250811289001679089950240921904489984180126022838031871513798645118333422700402282693797282539084202478041787697798833549743273929411510862166354503968872884380347779 / 1076552178029684606250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (359005610079406549477499676705997838723118168883868351647614420636072221382298927940388602908146954296629451431009494868261773903002688625847416409801136326933219963656854632220797069937425023035904170801198275556614341337387355875604975687082179073959388967045892028860910408662648987521 / 80741413352226345468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(771379792617987248501056432110630465922294887029269412519641446526775376654877735195973706317172206411420551904916358811527892986540251077650982852140448312973615795854248354763353412095877875640120556797549219047373408382758906685918396643334852229541845492262754546317989174993460127683 / 215310435605936921250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-37944157389127075420542983877954197118863228394577474340270043291117355267272788913676599029952398193590990688999221333405401491243756254199223212312390763039971054698800269564324299904251463951881843149167103528007967061417491673483260318123053803334300391992656191609265931 / 12918626136356215275000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(26625178198778386270032120433410142819312104471974658497661709407443789349554889468770890356355606323535645118059491258751573415988500627634243517602431526425843337605754642509366281091655339871853537084873660079100124969066249924983569429573370788206118891031398411723236339828582169107 / 46137950486986483125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-201366700606776836162810669373490559652264267910200646852037757708277561632111097453154050606523427145212835464049595293817697503757760835008734433892351196018714811642980739241308119771318844712280924303539894200673953091108338866172586644344606100460839757880407772940823 / 153793168289954943750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(308959485130570336282155761281466235079749153886188926087491781947448282755849289046008307122689707116213551203022406367671255733652101877130430084655187053082974273689713466391353783097463760712647921077407803031391244158062387031854685823609744444107318794002142486411527049520345275813 / 28083969861643946250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (666246305790961266003340313517652212470873384763262118712824831433728881948145619616961418277543361490844325074458103917873819934072051209204996263322049607572628067738642286463339385415325963608516063714102486271826055316373956265702087039885776461946990318380862087873809 / 103349009090849722200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2540699682288037883383820770486018315306222364190939877816912526648568552700704660868373194415161623923248978027156592828145912881423485324407394492080423363526595911633310229895395542877258449873454313929983417845582683657171343503860119653333620821899473858268685874828658767380230015551 / 645931306817810763750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (280955802822715894540187681418926329731675314967094142288568204620541518316792448539338463139078911776145103402303925387790108669122875486145063804176895035466640706800199310669493671664280405256614845424112161729225562062427841005961069453254193818124202894802375061024601 / 1174420557850565025000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(102157420214497203427209735647481359759931659433093843056095462406084432934354713492154294238686542272663694839096597199947864052050478346044302907922669295131611020905943938348974358012766458174362017643141222284071085914156656748663128298748951307883616285011386313330642278955960018769 / 14041984930821973125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-221073131608605657604035877485299020021539744506128921805802544467924816651858631911089974106251346814059449564093864861744467090207794190541826130846145832834569338730053128997135802441991748361410195647913027770232911720031335114072581069866187632232442603840351611426153 / 922759009739729662500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(12832401997028899871784559261619821555832690069874568699339128241673372269344174395230819285480842647656234407415782562138449278926613621103867026941019066225614064136547468083857049163674298450124664973081416901774409835281009759452719464607673334673113449058075525610953493066976465459 / 5767243810873310390625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-331450261342439692781386201586667371808737027102993939675625974069956879601267957406882643441283970819847520758717230360596051311170823869214475322119178364697740301999231439779384758063423491192856489592585859316181247316038920732164192266948424633175013705175895249288783 / 307586336579909887500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(312627941165736201402115483450050665384066537541631793260040058310820357047152666377654351566250741195662612142521490442129914846314198111374306180576416527773342875271393672616768539325632385668659435043132250919820205147314806001744704958268726869026736441818977492295300177948102603683 / 35885072600989486875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62082145476651974429126945258902538817024405834504342381956280370816940817739752802875899246336292385627044042042760431311473554220591237414575054802003125657608105703287984173292448173896864846381106633354932100387974132417086099745376716555142528480270277572035502727169 / 4252345667003362500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(166951004377909504714544092498282176448451981866404532222521047316147137622826374291443286918682051912526349805396564921567734635551245857004895644110105311027675443519017142643999826286310661738737734615930031652294166724869080624396531294436560234815741318632739530265708533804044262887 / 35885072600989486875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (287461490229771178155971124694012527343829254703678790293869459856209410074599793804872452956244904697352454652777137179164760026111737075830135351338166714719316907630437006238220045338352980277495021804868744058822991541750918245121194995157232343205702401792883716915943 / 83887182703611787500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(239714755608071352485759976940805846623513802257221579566646898574118813731971144979326153460248916227942519705186769256945536282067215086377239298084371673281910768099987898450021062997536482270610609366344938295409957571425679177458713939928266241008507788969515285514578143 / 6459313068178107637500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (41962757033530163451228245166131687635033011514081880626697593962398330019820009229714566579467184050796615040813363955735273304189603803654253124022200478711472179858663505362487554920899299665838197519884839467626188308139667180392124684628630534044158482920744884825392491 / 3229656534089053818750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1188215970751998323933417973015504442375057626238968322654400697265012337693057019382962401749504566245105794883339677119532529027301372491534028912546806337542127975676745480916676403409548403644971213341816957161921221077485899938559542482098800719091662606960292721156227641 / 12918626136356215275000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (13085323214808388771534763344753364933332929613382372121932531508005536388998153442232207660702039179344874896476271443330122015149173682070460145764568048650902929937895534191027047555726363834365153301635514004565344265481008100971834367626062014874298086269763352764559439 / 403707066761131727343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition20 : step 14 (step 15 (step 16 (step 17 (stage16)))) = stage20 := by
  decide +kernel

def stage24 : State :=
  ⟨⟨⟨(60596564469092365838713598561676392431237500414448617039923760013765016227498053675448415018082585790696747279303309650410124626429826638418530493538329969827161099202044529261903625554724556915364708042606486550273561528019300579168753831223279757432434584910889899917689836387412776606908620819227375011858731988709528803891408749067703646274463711746667437 / 10040019225537710784375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-991228806043853635415591452100814529015263517030413197257075045042517552442086627211851820757912211741493551620332283012097621088684822151263348212354375005360369919910372905999801783591677989885521246202998967316032633282737540900712784344527871968161325963449898969611003751415467677330775050408592925483859802058253587645383940278962159304539 / 169556968039675325484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(844358357658461427316343370873873666900819605178994249818791041804197970192350197650145514783314929346341098855075970517064737721460283793328346827467586022844982747075839773159835116610967884743775243770758439195317702866560388357196448424618392224074131981332244641084272767023155118904976100939758382084066713021046146732847581350125038853387075315215468233 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-375277670277158209929986004872177828297962040739863826366477441155652856633260442797088203109941408664819235617278238426486370082688858648469574705663485435527671285586637407011508784120027150296340273391961636475891171915048347110554119245147320882066611057343270693023211025089237869803958918598561021945671507020590668365241452580855001764567 / 150134033620269792843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2690035221902950000334882509955044438984458164368257746761470217033458156751063655659549638430080455296094310451689473085390972651306206452111147663479598708969251638858016086519185949018253823817226664674949392445314489924020799967450025675539178443046164934990784351214342751081264055683724005242447635680813249919412942753028748330297326437099109405448567737 / 161644309531157143628437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (15552837360420356152950348710931284139886990634976393660980047100089557052141826106733265051065628145867324568922392769295442178267581721272304373507119236137344475748440863465429049199085308270128254882467583381404333130454622341866264382957697480208214156985022982184507144220306103148062669856764483691608585289761984524823504219531989912187799 / 1515415401854598221516601562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(79560972901191582473129826116312520223631361162251296145717201853595086256411582963245691135829077080330157383359973081088357175656170998491991651913710342480285900867995044050179712108819369732463460213483422543191551732428026252386892324801449441371740229744419021658133449626718901740632825737385137397453450821012364491353887732069721034448210150260863719 / 12966121085386936654687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12889437664653081629065103398155278856634353982235536140738465277773358128888411911374433733729065047868777035854970344005247851952916428055748687217071950832352290084142449535980472157556238094901079133612087490329627825238675788779146760540094653172031208097071032070588540658253097919213383900199223988520031638076075675668520210537604375861353 / 24246646429673571544265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-185888515016560817127469898210317262693957343787198335254816083721062015735746564938892359293746103044855877534908493614799133193106998775716710534707914120727993487413399267555590962917548006527613355730699090609005295183383090750776805753216857774001479988709676500539308397177773021846660443522488851082335651004291393168372206240040774287356677 / 32328861906231428725687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1491351650638882131875763304829895818538752501637402994186844178457640412669399687051288959483549192815992028855024152082096850260972050203954993764089509680030442408090085107738956935011961751877027044315559454249946885117202496478599621552232454397359926935744507939521954819825930329616301413680897783162573184828692791774243779069 / 176339246761262338503750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-44914040536755352124091130315798455814884416039107800437435679656559820974771040356708671719953726905170858276613155939058821962931421850590208908255237103164122709392294448297547195656631733911140571736919567561873785621725012495299920285610491363736007168792104320840270385655256152991513048799377297246140682580001830454069701564624845009999213 / 16164430953115714362843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-7854693222250611836996402635961400034101910709977281317358303277006355168199770009912756998055113865460437526513738748617934818473884663266847102775133291204972702877560855337579885503385005609799179702604178645301150119467799261324801831262872492286818427316155563331484124877592306270500415728340725674639756149965759819045287201 / 5104557143089172956687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(1526857154888135054452154041860016798814601884068634518127854350962854405670906772592364184889874274543616215017764344447365089086080158083139725607073646221125739783149811873169577874602800779970368814049082257917275964478019658925330739993132997532956517832517499179188157965141047576567283428916678501078061361832295077265934758520673954401955443 / 96986585718694286177062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-36370655699116408353417642279963190967932517400040731127000731171906521086108629406090404484867280916513111909621316275845300782509832192236907086741593408229541636221921995653756964442964160697958748991731409319427808957529035579027282884921113703127274435768684276966045564742981071293140651676335340253879753026673060457163043768123 / 1939731714373885723541250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(12947620004353554125588573699442338637819365962480208607603750042926525725713799287309447417582226005202532850043316377222253339974185487227823497470017750911836533634345371752558841825301347849721905110399984894787110573311360948781701121875278354489144003902755544942431048928177210757165883933268998700543104811279769478407814666740519015225019 / 7460506593745714321312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-14366948511634963916000946141553687834508395059520494789916591172449511048607980163482612727057135687687505829804225760170263390535269560407013540719946924233128168629838557111006336970269290758086938990189674802292442429468733685442562712466299694181011658871393760637243367413420410608924671731026371129132358888162677297040546991121 / 1939731714373885723541250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(17944793658077500365646338680622193409309938548271420472524204719970710934171299784383500949953386851243714217884792210683684186417038445601366436333316670615079868572489789100824689753877346425138954620912570008337357871266681931481837951113826217606498144613966857215072698437484745656240983971603877078167853675896621940204534950137907884971353 / 48493292859347143088531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-119299435665523265678689073601500599850279941662707411901458439146866604613616764519959849466141394606331024277884785698222189194026680532432602306054268993191079282820058774323098772155241710842252963144737080113717556129131808534226373002121327575705680437452027337703998545129470789008405503664037383865474416132211063902766237933 / 8015420307330106295625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-403477807340607849667796126584491397845479310162741770808982109849528893195826887975973378774224914337769685963029624926277071323163199772922268847430220243745209609974568232035430284932592872666929387064308381126853317287656592716301952225684049224680315370074980786827532756396838990165912110240238798895766785526550373729372959597173561710701 / 207236294270714286703125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-233438673959252076541824502918049552658201186604026300863929467221860007198586357324149681836196571771332596925776567315226201330726631910755244198840513883441615743814473110215226765586290800664162447705568668601419784085938644606596907591602928361660392620460169014729320525705529006656027315299968401295783197185269668109673994471 / 51045571430891729566875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(42545498780128768270542214338146859684645317369835181180452708847263672827207056329279222802340929825547918138265723914658807813237151093427967303343114796286066248926596630211387579011905193080927888697265585461576586456638179657895069850110134301328579606879136477964783681120703123883326744232226460204339006045099472699879100397866681388003663 / 1469493723010519487531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1541444975981854572038972858470828659083255210352936379473037695734295785311710989553110241891253955061005157564474746350880236693311714791716276412364265452967030326632654910674212280845417007386912118386380079877458235044972805070403070843767479598406639622952593408276789122813750097391124767259698818520300142709820082647912770761 / 138552265312420408824375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(4631460832524913728100156064026157871336243712262015651594561821280437653106709581787291050859894596738652553814232328950418808433077521540415055265256553393879664215116688527360522495525586646285564215449452850159154520916953713245093663316574128382019113634696078814650189792793486207556676453028777473549126164414283044063348149297097679549031 / 629783024147365494656250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-7073671517187919695204167289254636103223028761037021207429378464584140807227433122730659318134039137550147764533769025483729670847678165630250786938554285185708627105010314848915832168830912009394982568404159498626558214288437421812111340599533862308630987278568829773499802409264858031348764799284283983829243931376678157021341984099 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(139408285570234215414216136638255274456625235788770519180850633932830098133488835211880083315062929374701789769308370594598454365799435357891039990005993435693457292678301455310753664184206629242887863980129479424371776821196090624033125786752733958562448497448859653257335476604686488517417625049774783958583194373091788978376611183513 / 969865857186942861770625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (16056120952351056845887742521347457932255524022941219613223038229402976093436612410969011398334432046678289458174324819538276800194307449229669719159564542694177723654634435554261998634609839468200946908911889970326265469035492165334432057948595507014072323274619917385275794304364640229304708181890869770099215049103043239127014192261 / 323288619062314287256875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (212844812574669033787546260012970354585585964006260886991283003206521670427525069691425123393894368238817385930109204457462168899694877657461991481493419956800226811470350764180023482877840050917893751876166442930094377474664160556921772459047404685062164045798664462255759766861324552002327271887959192800612107272662926261914617078739 / 646577238124628574513750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (479329493887530717140121989367771455556246502796804196329669365372585772887207357170850575754160615955075581967424353022579576498351688197434108697066986876556615417273916231177783609640013369767360122551989089557896559126905158580210321977263291445950011023972326502489172608934595858495941385067536396538126468225336947422579852079 / 4198553494315769964375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition24 : step 10 (step 11 (step 12 (step 13 (stage20)))) = stage24 := by
  decide +kernel

def stage28 : State :=
  ⟨⟨⟨(-325713703920998326864834323330094020094919109573420556972747141938398342877145147050756324189151162201490138101587348892884850991571778308310034808663058472145336496765712871202404796546442089554405367654626708135866962409523076740860894262936543721422534717880315986111680619160144180679395828445260129334716578285815526698989724311908901032068500048679752759567877269876745075190728410473379482624706613291799863881237 / 30550774501388700145774687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-58029580904963293398121412772543961947242382706580668012142571255521758027908694490298216404999298922639657751030155725051472152708004918406370405743605061868806061765940522702712222578548491282835982702627306804244495970093110820248754108798382214241800509023729086521862847316161437903344855339102681269066063219656453982677752998860024321805845409125791406541769938369953596615631618256578051682343399 / 10910990893353107194919531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-81900332722590568240999049578649722085881621100126598502982778127698620344538024666038766982146865894017252332546757016935462193774161218968035532401393603848310101181193284943343721344122574536237482370579730575204997051621578963491812832345871648958786711058629757808827589407334068322872422635255640692084690884448900265742729060824469357623835818340238759683438586954346279279431444462765706436818805563797495857957 / 21821981786706214389839062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (55679988616838696201928447901719140065805927183442848839111432255694717838787307807415667160988587795037481414032896689200262248452415997686410250796127251769712794718089384727907418324247799877047072304692437694159570794927603619864096455510645586140268200523806480563629270567744097153250041271460232973761094212928651594316378284406292139827471907283340180179284895972312673991466894026114968398073 / 4278819958177689096046875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(77276812905087640472627683300203329083795916625314703319555499077513481279292043721876258350901455799041396294817322389351725377326213148193638001407699733411693813609652056151059225153459527237042438023380503782296038640979396080305462639803495171460824758088906984317406004118472689178983455881576347484631283901807330162372592020359637139714581871469049321307217281383220532319705316302288181033220909319270167997 / 9301782517777584991406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-257852955784167397526168967736437050061666538651103802930335210666914859738687505118155378608938268630808715684276290664238098701238224655868378747797412512179417312054655125664074186990294178813873720521308005941748397155560904295255035096378807347248631795776860848676775597536099110695334331539072772659537592951120874188647239981271881916003862071494257344111068055497594210328825723281805442385602501 / 12123323214836785772132812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-17155430734902670796369302143091607430554747811516207867575667304806024953630193350343092731005160997303614261258577870027377684462076513493090342763478915880260033209782395720819060092543473407480409751181065277967004729375464070724232812600793345642584883075195891593122370366918877405795840652958303911502250868929836042957633415518819300892517126148760919824870988582932103394872272266290411344300237918736141400081 / 25458978751157250121478906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-1162757727932989472840588024734085970184588722477270998466925252445866178008921409398934547022904071453455147749153530589804534319276138050282410077805174486702279720729011273275494850269392337765061585691756332195749340872064711678621926176304389441491956793703082449827091143498406911031604226666173940059079254919353517725650026555177000161618970925531392599242079226475184769021892329717599948607249 / 162365935912992666591064453125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-3617366852787727375028991047862636457264981118294742750230272171678068273666787055351824354838897965346304976902523127788305552853007218292194113893798713968621323545803593145124644937450247043800430049717088860324515987527396634363267019210256878911648567465198039741971257889892610793662213437039505545425360545909842329822300970067808552271809301862005434154894501131291343515927975593116239489349235093 / 277734313648988183143406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1010719151975918812013083579555830261819639171905050746592398173488392017278407047160046916512728896814405175321952513505792926881846989561741784101535153115378237785383787363833041856620577032573053771448841688006130439130567507344215854597102437922065808069575336556063160971183877561188705450583970761689642887356876981309327987305828134661795528735365954872052179239829790387093126968087309 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1990272665748926740141048348499297535884643836345414636884289697462532138051470112012325946007900686060079690251590322258820235320367155201415759920900598574764065367946427474799426603651786663987580792489113512125799044681977364998790407037867076591067636693651965518958636397679204768298885914837940345601045684224601743348491019562152439412528038335291160322967592739971390992853325869356095490173467 / 1526012712357077929359375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (5783855347757241569358974476461595524452300692459101348504383065053551767758098453407058592919755678179941012036759900282868888393325817724376146748578822459636247265500795466278149997133463406303169333339111234617043683526677085087673049724799080763080009990516106728408757849211814930808199202624930673425251423756940625734711166036291005727134095003574345343972207859807545699850076114349 / 898552191217314710169843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-575307674530760051427714822041805190580562025724384703933788339513918172312955828211652910445641523060675233886161439017988022449324965815061482037849247509947983361531912903011262201438894141652946179267892110001363013416325827584000229398079774236235790916526678180619573185910247126098550277757817542121993681775107956919635030938030796354229863872215177999264671690356656049784223311380678506518493937 / 16164430953115714362843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-8055129134926526134072347874262395540601801434577838111346580271053052893666278681523162944369478784440726475846182589548054574696281474120434079115753240543159926073826299428665854705142890733907358403014732936457682105558705528329239838387448110316560037065030645738497244081954658470227752963243395766909631309408465624172119385517834945877089693752587944038659863160636513422606825786947 / 379512726725325467649375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-39406665240273618007256601995962495348674653523363382276807498251577601855547343845545772302788134227602909022202513307389631237916512936070354399248720535065506199156446845051413183206486020685868428742747762251672229260069667941229357558341251762509289748799345558197158725946994407887726627263925005961389047514152436807251268830072337568002670520630351143388352177460352499507515373133827731211514305089 / 3055077450138870014577468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-55499482779281339519858168215158787356380403558995210407470728288803644941636023064427466036909885827223504672693367416441617590689063039038563581036505364853668394703032205018681670455550364860818299681268996993114740408060335785935756471001703471080731112483502176879885408205498802919633312979390727442588393924795163802137423289016143115543088332460772630088362431324315868746757932571477 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(-807478219918440272415497357089038096043055966178156729928776408960803979151311195940426025783979954814599863183290937113199767864933457003272927037399599358716608502489370303485463993311719093940452350223522276104356530453495064576076538831835380017867761039585576272791538065321326309277528962317890512067776868199268107306469767647597869133808831047437756845575548984121045014257275190689933020994066021 / 31174259695294591985484375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (62199835754599123176027783471108598536537523332422311484878577687218418842474995517958433030290282839295660731028898265620316241496159242263525870109424113265155865570568872264578930059870105215129561986737862971971659273833709433361058476807344403052336581354299561750136130946705435851502851925206942806765381094998836455697435275683103010554679446711011386866771931620345020198729281233 / 6960759740576144940937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-70864117725960624492609837410557082802076781881735122899087097349165237243778952355243103847831457458762997164118092938143129999707400316648844140873255128543675791974266351993466068477512102570230549660221279194373728548550292994705473634021023352950238918374076930105184840882642990079681617443750822492682929444213639075837578484542303033609750435440932611803990723298813641004401154138786255315438681 / 10910990893353107194919531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (535990257175093354013081158246428639067747380757291046816812809005825016303312340850011810181790805050631725901641823588741612269660642130626068844700087506264886137669702323394567851422320875915333099993146974793018767751732897501298618726210807936144239889552671020898329798321070608887091649949184277581095709929821830914312996254709766086552333670920102726401351503085673460345959677981 / 85576399163553781920937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-600014318450607179724481670603519689074893141855289248304039172512060303543456188426442010245228851595791172029653259549517770097045022627644255695692862235953313676927958314634842409688471529106639299294314512402806105041814768721213078845018574105794917916943570995847948493692825134225521594489094100828382231615576412983677217669194798199297112116008835612043411852509918485190062527507235088570274787 / 24246646429673571544265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-59038319406650851812363222730544976089178620592785343509488800226173555956054399211003594991317859414343107282335691730815081060201935370234342779712255185436496068359186745990884183752203372695759854350101078505061014110410112628191380214900787348527176976141496146922350797522719060844814890107540289309398608180582876647950698257021845334398176875547089642008145635387608213782866904769097 / 1454798785780414292655937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-134528914103281175835105424783628697959296705546433475443217503260859406272144574427166342745387976123658622335459779105240352420671950840808363637394034292380020098347028827388449495208715610888828040955283828843274407091203269185883196026315957607075369528919738032119555150535676782018244917144582302206313938888665179443434524142200430634099899958175317809127400705129709722129185869145419335269032787 / 10391419898431530661828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-12803809987373438741372588490861576229877081871825366636757018065244985900333535133128006481561788968974153442924031871728333898620388736061870256725536636997934456818075487184381438959368355192833741552304732693566934738149837471381276785491426750216968972644758764140638765045406241596903586928033468952290440551060283361238764831551251701967022722386252206276474350428553516950905543436973 / 1454798785780414292655937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(146152986997116658687332040023142049681922907804163457525886308340150623441732993936827027249888637314369266041974446979559050102445499858858417544929948949276137139811599621707852160498647823219643743459371165387309349326124651108460428415971277053024606302437050385247205324937686527777159629418481088660784002646175736145329821195269143508970100495811896798137185996416371557967842205682559 / 244406196011109601166197500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (81536781133720523142749763854610196703895685669515781974352127922532402720856781199987543433300974030211345651691351954506321774665996417895929359539182254369827611528528078296330344128023018425155910396004551245439068970183124771920308416510541261807307710683448740130283110718483061746408068065641030662930346370073862667905064538030943619487345262628675210200864288527829516310255597065827 / 396763305212840261633437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (71427957226354754151094399948100303688513837336295083030047296678146658803810706861719073285702243243702679913838621446255925180590103468826351023487233638146586690732962964926835968132990918636812228057591280710906826844258031241746989796957383847771421500584646268576410630566989275635093473493518140462405551511297586345176342602240983580149781567094430860631139576490411946867389005660378679 / 61101549002777400291549375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1227408979536104882473074424383708580642752437652842628395776056266355996098434773976940191841896766867195807839806766831226337772529227029857845184639648492463702255346697750525202760470505514903629987682332634883169835622948824952862906812448378334839215842540213131874869929009564612683343906873443175088349016493583191900372549315899971747523679440999236420503390712250309102694699652818883 / 3055077450138870014577468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition28 : step 6 (step 7 (step 8 (step 9 (stage24)))) = stage28 := by
  decide +kernel

def stage32 : State :=
  ⟨⟨⟨(2823973687931382034756608865595296660285455993506001431313643076830386549436307373147077932241987058568843046676156803228073437564551604231572374655836002893643383871716266878518389441977105686151693802311215795388712307086298941208738499587196953595815035196055498840797879960291431649494394102555835732284447443733697569248441368487472627780978416623486921239511215526323947512581473663972226384724128076543411356684716845131992515525426269181991569164384988675247118144996039 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6006648643474982113792876576379650873819873974116029029591053920777106110299286033574569431970264015652955353994762091993107707697125219287053935905572698572699691106468583182925313716103223444954437481169121511811075978027079328640350844602483942778475474235546179052290723183265907827850412581982119338196866555786623336651450726832534069429278707370907345538969125000817841945850049855945909974451729598306331688248869193848521578447450194815429125471696593801 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(964750179890541759030493167979133850405272129352374242105544447087662450539911851110749185745366941670833597132546788117376894875684882587792348716230643321677172410519758388281326574645878631811831193797630408402966201026026582431798818524888116317629190163242793733764424711832815739664787953122813566205952915287480649735651088201923718945934491352680091673658044654020831018916892215490143488220651433104115512291646739328498520691835969269150516464520315413692441806804749 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-535168290420482493887744123645939850154075083377018670425188729979940867017923314859439226977709624387140587832768468375409304039656619199030076971604409207147889077977425981040494281113612873372380939305819893248743128677417757416112990203729551199388646771131186924833445230093152728658553819127106203373091893285018399407398189454059779700203619590019310654439994736183273369720182629747450923068910968978235533299216038491355961680244110846597953052871771 / 2975724789096301962250781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-1733624921126474291335061560630703028240711415643924251321554620858488237624721472476162970776700786824427986368717682403681562471730463229997088628243133736268387092730724506606338681892951048662369979822579791901940899691394647496862541305947473080118669326554185878117892632273389210885278854045750835365962808415481955266316694530982777103425341966502956804429633618545079963245693378679027941168445090620186091234358881696909623272007468054829887994654844291868125913827017 / 171848106570311438319982617187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6484821672917416202556972104224139212043775425047547067361672053378426668915739763303728349633963955609730458456535413170872260097784476684106386119684436765875263322341036018423781855353968410467855340009378470071757379630863003602884251046125843572216857708519044814251814145747503032710815967662630005172371168452687491012084723141208318166595164794443859679675502128696679077864801747339528053794176868051517956312562244184304281068831579819606032014670173957 / 859240532851557191599913085937500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-2253248191218757010025345855283606547702449350356075020814889694460986706276390850893468564427072732313417549280410732781114364024889472809529684831974980093502050828783117350465344471116272313827715314730729655814510569846242462015480700052314003798149731528125716968105915978759823116244441670655756436473484583618445810188488349015173993263504133099784796982268599041245767951173019418896547697626181279859157629701211230848693923354642283763091934444945654586834532080773 / 1272948937557862506073945312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6104291952068128077697633064889846982392871587340489107003511564081256676184419086745790677363652283137391675495437870887990478752676290289872344184323487609808055805888821169055214374996315019228082819338747045609186043895740343584496008408003989344924699796114855046330789185550963305461703280202852547581731080121637871918620046877277719637928531739992789137280554846005254828524464660807591538242662033875609575272592507264163166732273703533579630800964383399 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(1541444951448626700688759126405495204258530848345692258880830100367651443939232992321552329664745600416419181015876335004111128109669901383596789046631174313453407517399989148715970330526177836391267666331351363428346869630412891310291745417782412289293331427190913358923693558401765656092532870379140772769767237033730709835540001451693723163247126503434567443740114501352583126249535322406655768169866394431939159552885944742338974771698729559465345697266853523 / 75537629261675357503289062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-39435331010748088252000306459827207859790705113948108586195968282314432191013792581796671695438727965600527082844781148670471653262464198581774208542688391705798318392565922721863880294561212276932609597433450766954126883252356525593544980842971029776800407775539045311194244765643463008401671503673942071618276769480781492866653221322954971572077709526881974221157464572137952246753289384899506215751075997898809562951525677145959877613876467850613 / 1833046470083322008746481250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(9227951616457703729534554712357446505797511097146768753090273072273902597149791918741121603020559355714223873399111352041279779642742980198364775655157930243668928723096612462733866848511228909359275433436099200272187985618469237369758709435806840965215826020729405471051693606656823285280152798178033458731439686436294158909494461732851877478119350127907335697267486862656778727180424423660566543532158840670570032805504723682097169700621203464811957614928873633 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-10426253245147680685744824148153429659604988224935590417040149975002714097393633230375451272775020348821254994820325616031648724417470721842480786456330040428564774384610798885478243140601357031806697262535234766616836611088337021012804208824932411067201064129104132087442798246132676706089005797002922342459109661012658601324822006662905803697847727895945590276889775751635184222494342664183299839503342786943138400577835842574780435193706487147 / 1172024597239975708917187500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(39323957035610599397773012739090478336832679698236304758760059068103705704889302256454383680441967179502849069863278296117109609501900375522831868510236983799076428242254091402312031049274969674699455523944800014071094677282035972496521232315108593040910747665956536886560966071828926806132366137441208127560014067012480218427391338334041682728156636061933124180096083633775306693314585686212673484552993863040671668835708971563373223032704168203297064027442060177 / 2291308087604152510933101562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (12760600988035387763517003329418273809681935983863745250029257989382741190416263963912769607147553611126812258663928882563203043454735660718803066871549728209688242828872955398964601406700610965168457245861387095512752685162675184731811520437506527835649959555368770901168936444043962837227529005818808049257270574836362186781868360772040381478530213512686019182721829254132527889614062851174126080061583920604605750863520730313949436936499273938177 / 339453050015430001619718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(69442534617893871177074349245662043338158892321625510716310633420615105467455552565475061278683138263860006216606245552672187217062254382813904969391102842517353100567886700947934582637080233881147502601235017825096847564910902845159600452198811202771971263267140314573634682180523787457597889538632165591891300367837109579555231993762903619376574739444127912182190722955537200678433682556695125467417051774817915576721909435580627467823341982981722543221425923327 / 6873924262812457532799304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (74247005815039750404747611557516047356365463908705670450216360336023223797054119582838748452204118399849624846991762504104586342652121064713157351258200205633558110496260104485024190182202970323240213365050091700139374960379863712324357103958500228401644353823998220073972673940213148273081938159815165495888302815372626673903402411897828575368426816441004807648973736156863835648799193208038159183178469514660936923393031704329679355837568997398921 / 9165232350416610043732406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(8658514376287947790768824241560079383717251625102708241869313351850534362627540837192289402280491157808402715312993070510042703329392837907891543113777051458975829133521033811077691768747713414989258839335840582087184512417568051465868633726369354441093264723819190870134297853964567107289461326633647742156335495481301955630996652267432370174061252758293034283487359770325414399479444607177052364093274811483609799316210935926503541656197656693664492057582042071 / 312451102855111706036332031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-37944003376165151250819386589514717774719008490880366598408202738024711955357282243245278454686080055257351726922570262609909111712087524090620415331034385279118433281536105753180576789795692654545838440276033684497630134050918419347990423988423999468180717671085997075177912995657167338778682846363954586654761922268881930847070995985077774942293907924596238578651550010230826866461655688550466492930996787122733034936362534206803862129839371144503 / 2988662722961938057738828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(2182155791592987956077523056874453548799123933107635327416794941748769153666448870841080397412328255620430719197707308246958957894220639721346258664907004372613007999035389052990159758460170800197728439516709250819588103856296180209168215535758884080683274944668534045939350912325340921065171144869326590374370114730742774096628105854866741065975758194166785967691418852125615358205769598938136690733047725662539341785070843191196097631161074901295634093057451777 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-11576457887116152386111195559398297778888561813680058788217112857329591010156799643722807077037318860573132359772062637887377327184126068671868019289943135498623315985524549844216075606059840464442335049886117883597662330101702533308645720109590671723413773496612539089878875137400820703637952476818548057164367202114766403685556471662533712936029277511466231914694409683998526238807551982642828991696931311429138546773968362032337469635716592524157 / 1527538725069435007288734375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(80044323995664964692829090102203964482824094260692491057672090965607616535076903729814909491838325742915151365560687426560063637701603283360626606485965193239400847891757974560759216436864359692762975177280271152535044598941897884656731980547947323771158603635486364530933403646005062697332222952660987902140344635348386505951775940694900705702224183827306149048295930487886930953430236331105675738113627308809266213506438054003525792371959539983290452421422379 / 49811045382698967628980468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (359865973376742990504848723951216680066421497090965271746224718720497619461750722340352787399411577233932610866942247049819280162875703083883408171256313982827071194954992294954446526504352901210390856378296268573294691106251204843897925686983716317346221265986201814050300490597886369317616760325436021824020554587910285300027666839145669350384935112256244519300723452896261788127832561132639658330550801687258594364439682999443280121404625613569827 / 9819891804017796475427578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(6294292011709550026104353928419917243186571305689744205860111880493215722861778505567106249861851488046581076797384624637856532036679850416343745123917085390139288739988101793265579972728016645980673298627467375173306310785123939584014083951439126701657697874291716230469373445802682854202931907308491003413452621872133825237589679141575825847681273314465884191939866248965566944805973616788895498356214506505141226396223073666336822177187824872451023900942648337 / 1145654043802076255466550781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (726469405725153552430648641082166058162450561340119597074608347612469742766008032330570648786881719664174990413199723439427933419147094495345855156881949485442677659581918656231514720212401170599962665210621703006048091105437527406789575006961183631414208249015060485475018032829270574548780204907334252628369119462717455006210023196270977202961777234445790895585732780411101483794855409358809264516864706295515906617674212073812940531714287627993489 / 68739242628124575327993046875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(35118225826605488628245564873459279091731637717828587881823096696533135046188914553088190250560823949714891414725566672410841797620940377755680252557757315561655918183660165676574036920451340239729826656477767847500013323949662578635699010603987232861319642833654729097344020179875031402672178857959549811188662122246650887713654415136624441491311759514959746739901879128299657206991712325572162177133677479012563298724042765974687736698277689608713611 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3332528443534707659991577275158647570837384151112216294563124258625829219533076137467284152863170499145769239723258450219995555271439924705200000352652915427989089499484296939646370248018838047221337164343439370993530713815052786161396173568819334409934427827213516263958523172905637369110176450889685635864614419410305905419477429868629372493193761067184869272937629359351484841851953686327555646212194293132858905710342087991220876518521219985823859 / 954711703168396879555458984375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (737574444377057111331064175618365402934403003560612451562248163318815659277150972105528625805467504402041514531822794807644907176094845786931147559222477040103996976503365312802425196232287560386104685292433901496910809224967016582820117990229722955462053596882708930944533478524352392243348551021481510592197944516689731424322157892434002226308472966434671686639175625640015090227847379431285788037049907215862454485371215516368991815141099364030034003 / 137478485256249150655986093750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6626750085590235225461279205508923059254772346079109045224786361281334890059826641829005779318188365289570356929555375406587157988516937074173593384356480682363403331777398347551580744569353236305554326450556423694625189752275911188355454696092906909265997905795307998998517244948349835973922442604769930975404718751828004553247500581374535426914580689125436694813155000433964075254272962288937185931726311196007159831184487317219675926548930865812619 / 3617854875164451333052265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition32 : step 2 (step 3 (step 4 (step 5 (stage28)))) = stage32 := by
  decide +kernel

def stage34 : State :=
  ⟨⟨⟨(896885394030409536020956235284007699023350928799565735005707196151106459280481467927174690312934613402624667489790735746204381853148948698497466003156606233897401802956639287092699800482513066030710209120994305319245052071170013701659871860711273044372414992276219329109875095398388438954563650245671737106274045132073870755420596227109493190984650237967124176103268494211426711801003376918517954458159503130778396037533894247783327465476635580507322684864539861743467734685863872896070239310634030460621 / 343696213140622876639965234375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (101315297418143212120707712599935365579898693071825301779161193775321061643185620236838576711838960700569911246691204880513031165901781853091804872097094100540398057879903212866566331265416625423374117598055168456283428614816834547663581581580595150962512382446735054108375745078455567012122329109424034745810787678365871904636503805143743430793404902835240500306487484166161969926432576683013110528946396273209619568858670619127016701383569804800617126847030093556613263442555159866058713057 / 3436962131406228766399652343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(8434726074246475211782543708471835994647677829860667851471585892039102843478962986868471127383897944285431320932383003466050002284309037916076728925444840122033404763301742209295926849268495427581810815115014614569152699345628853036317490142715216456698273008395408309688885992998176710664232317746862450807439835624601467301603019177649800467477352909096915697421974211758644823224051912394059219951891828285228036777562539858468095536277996142282790860700359526182367844132070421989911193039706417074571 / 1718481065703114383199826171875000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (2216544437942040767734606614753383464374264031437249997258943525750669637158704299074515686785716606440231834838008208863597050995428492500169819353107595673912788538598034260005887732970848663549782641035607706163137388650824958400249866814450769286378097610106403949290265439910547244063222770450257674359153739568777851646268939409204363427501809471233534056724675971276157875558083855836585146766789240799580245284850075728737507011453004932032832272146807046086530635024201605197393 / 279673382433862966376953125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(83342475189008744213192999616796211194911047217377627109905055316149823384286021461910242910869230279511102031721144178679023875523738570952323632541854048806123529873467339817810983923192996765544524897061828146112107026822839150771721760003531487810227886416854802701616247895985863127300256653634178961810750791438049839831452635417598861269774696417603242749878979408414833258764577087277040368323389169047227616989141353619947661265458013562196581965502452808493885985522303618673626281 / 2893065767176960241077148437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (92736790157484665974135940203981037028872180630178137693390940031270984439374982825598263845131756585380917810224195619380387852421378988242557849102610920097053844122293942545686741015590393582350154971934068189152329894598996947324018926629576071180902268442873688114306786972536493416678353766737465346932905422728605832537413587264488193564440878664725022802416561941532493379027254712902189757787375849425674739873299570299683435789212497050648919685220002279612101775941 / 5985653311400607395332031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-60296666687642378424576685559098478371429046475530484111881649967842926217580632343640614835537949476566893167738158484221723493539170277896498204748376592354705130319979318324303709859909004178028777520664028603464757119892911025560624803052190548621243238620074388574422562538131784392979086846540635869817196417013906640036893767240155655468413385929608462252371818035187483048244114136404949515660618115999161496048335641336283830635978797641008500940307701516773017725050487305738710967 / 8679197301530880723231445312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (799300162515634885861706013335282619925863836279762994395483037001247619441972398455093768267811130252308689933099139476471811923838145019646798749133940013130324674696348954155105268087612596372088074632424511723488541781038526135108668059582337993029873175391505694368241634687913205560813071871469820769344228145793226191340955744688045272309546062045136425081210887057132564554632403148914128075471069503920959469746559648475190389386227778291081997743608144498738311917797 / 173583946030617614464628906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(681580855252914064253202136960733581017886041260312642349609583958968683771666432549933223548166929831515782733518601240001120151988089548455204536407480264787040595185995105987824461215230188841303424561474074196485295393172565844571281487604747076060313652207100359437187330542424915198724987886968602954559032776622361835435403818003181487280351298682022066240985084986541789819088290228405862110821656149877878357961662962386230204992499606794535825523777419114635140376637577768003153273 / 11456540438020762554665507812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (4593822418891027564593152444248360222312971502010823967661605039590805465722844284928847014834376152367765348572647107529645569935795052069845903989096087975524685455056310322302731833936248638932059322478694542861886223791190794838682001103399429214047706742977559479138694363381188598160887461180490883257024765671823111354724423162128600698053048245971314644111243950175272583678031613421733570468970870804424256064263554273252092656056360881284768625400863027637671427219 / 67530447615801724460156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(21454389845744800113794676320244505625501857949632776944473257884434297484507415369617084467215291064346849087826832568171209238133963788561468553093237510285672035478376370664618614586290234903471255515731709686508902655679517680523094995771968905333751839842346437498514913693730336031742988621208966306487784954726506662681804746262119011855114056316534319793319522600322351517824209238767521432352617615299419945218687400260515797612773303798671812643482337952632084902720058135486255137 / 818324317001483039618964843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (33018115955006300077484874839599920229766489500156176337465899672557566016812627235367182328327280874948585463638966353164116578096923157618891611229268923431672074026170375696263680335345795196628074262203610201440242650761065501949091218853101032897320405981042676055470429007691424833291784921547484631051607190116473355834827228912494190363483150830083645949852774837417377516388575561974144371501570105434429192642672367143487653407617589115716078125633554749224731645549 / 3068716188755561398571118164062500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-6916451504209157712548580346644261133114362733220707189165980634691806589477215775454883380200240385780927096784306966899700031161381557450081106369259979683388591959505871200608298951060072045845424076115690729211030507203567537732136359368036021167682841652793201616257048320899584739850641040537874545482991000705194682800319770759309339684673878960458669409655738930174678318759268886858539942228602784966321776947073825493956512128941267500322902766406746855618063701156929030296421271 / 1636648634002966079237929687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (-48221753290922695955007059886658608095482054729743559043125572749174961092036092417437119631362544743517914951096298304144207312605293683901783393762036277116284633725726838089783474780058084036021465750092205800521814527570650098549508734050300141487572808610624514162612647308940233652994935950598580680108944489886366459607320528480671914386654525297306609815403061280563340106781013088988626415032951843665367861617985624576118299418726073121541634396578471751028128153521 / 23703187113146405285514843750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-10154334546626704023093795488324091759685997410957622338744761938847910760088183701917400752780128627907989101179361491776192285389915385136009671502154479576671262559176819075697690888983955694861030837686828868228638981560844174211075151497093398595666420976063205205468080047196300219828237615435845258245448705667757162867821907221404406238408148990466671090356429899937391265037829974255800563385729978636950558110763696863685996062938884697151602817645629253328428956865941677282651187 / 6873924262812457532799304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1369921231772804172375859364531446030185516679907542731294568726217246047083317486258281881159710717570224131162114387588730194307400599273745164541939841115290771401982235377071931628458779768805036514409865168926657916415647399959133124600532022379200809590427763399283114624833340401562614416862285218173293747933322937872776935003852602547329661087607574540416544852193048822568685234461196564415625634647931380833318965048473088625635266350663270745113531369525860815979 / 52876340483172750252302343750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨⟨(538508166522008140771262441352618705143542664859429965163004535228678619801330142757354093162205920947993796182158113652828264790290755515028001034386184369198665166627227396338247533741659394309596941449838245139498592906752482412721099225133440326547961879683709522897280299087716642114562886596201254150148587089847534430268371550021973228410889549956840224031572730194600140415416158034331445787360419232596207758941929139119599694688951661141504335126143238466990760425702152958473076641 / 8592405328515571915999130859375000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1601196303352035696772914842529947274318739057270708736403222039710493525426560612235926393581579593327259770497679690945248772515725928714160036207014736755014825902832450451746557213561367460257782575777218747538845971367878792258295725714841148009812939317500019206667212161560577849119045101692460506713342826337216732866662615063615034406410322756306575428881089347081670410168548847727354576485085626457845123114423321703891128492432462767517750048426942079709696228549 / 16172417332045119360058593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(557465871838175726648289916577618363510096468317856976579191225988329885431416585682567693298088660005127823878573159073046324955699739542599264411889062267236848763619912729542928069264078999637484177217359166237581496263041718202719153814268282426897924337604397305816898139746808977296877918690793484881715593940911213082634532563836828717576626158636677458563433858198110909039167218345814443426990857502212999960657432236358728374470526054372941685654658886550932684071178624318870335123 / 17184810657031143831998261718750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (3533519331062110799789510140601809563225271614480333095575974632139383995562893522549268745114128899569883616812871797217158084764826747585159146234577005528842633580635660915968545881961778181830577385508131177057340618909716154258623781771226093554065828636642829197773953747284706914241759664469279359585529087342901959464202277924632559810919215978200363079752691169300302039833587965499893921263732840473583782905495438308122176292571099321057569836040746208445544711 / 177761337460949938007812500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-4428432029551021828653153286151205817799948499344238348313206886959836340084165029789972743966026418646739101604129353538007044070290540406285759382154620944766518758298998913953622898363489711128093717248971565779122326231678295043049391961611379508893844878242600103432223188706601885509427996831636345486204549961321666869729682191875450593486462847876751928490495749740215832244516302742197723469142443863482732252280808372693305913480075540261761915410011125057546566799112605033637 / 1213873748465857443808593750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1264443058382732637534813375233295776350940185997117882572932499137661089639597276761281083203145849511977001855793265862545732811212632353583463487276715930777113045467360321689197026750161913394529787059040448381745635285004435584637297405107964569347943847611288540540435966111597859059217111845299490790903525875604791863220427767858618283945660631541605422082362064068835523949353382893046440416701323680385816529414357472429995160114470408566347474686151177093857 / 3915262500916148217773437500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩, ⟨(-170259381648203604213929215237313361203919823979936481101943613930977499228585408055138749937517232823862796279415710984775666740251955442773452844714283338577225723059632692406942785686964485430303464985392493041376441290740584747603100088661370918481235738038874111099810749707102433338793098341182912148990447508773683187184268978109103039586209503837045914473062309402288244728255050436431984213184376667729834967501241288727169733374457600078842137275072131080314779997720387898224059 / 173583946030617614464628906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (18828856634630816559318796782692028030409432779960628643966073947836845115411731221795602609128108035178330269360682013255831772188548287180720019139233542494193604244893974011202158450880308166000823789052807335806042884120836491194999728669668190025014519915786532684885393562844555188169762549002742626675353620026238774860569314966724628001178153138493943450767815136006327655133877029047069994114058586425177095652399304192722607585908066577486709971882205008869885381 / 30997133219753145440112304687500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩,
  ⟨(1329340899788737096866572014706401131327574282721164770979297837635259624509377469714053075934756387438067210455480781620475256343599964409462692326463232975920731921554546435117029030864752695979629501376402059214482744832655573759020494546866635933072145807833981232327178679325966372676667959270739783991913233007493838794948713681379677746088642319363382203281870134070952494952761789414797951815778717396747537473791444057690994936146481231387252053613457685678479887503428503 / 3525089365544850016820156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (88530098994254851085190592098928324546351355194035588880646678901599291493233441868281950962977651696032407337908586991702647077289162293874930670189505157434756479345640908443617701814610520388629566272822807845554761206998015833504101071414304807463928681622430230374538891828065283353423417516667996912888058367445142247159857442945328594149593863751044056475894002720496261309408106516722024527648288692538392128179864609424307354707116284675056484831795116203851945060167742799 / 687392426281245753279930468750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (1134391682727401628197237642984136424555023941010407185910723130851201167461417199495743332635306941631904489861868163550129009481127807048985112075734323067089665042787603262890724812709088544067681675096242108297780550560066348193209750223152417618700597642694706990809174506415101582084430470915124204132849675396812885754263471213660062288254569857164975587572395330234963597674754147200182321578477365199264346502088294593642638389553517930038484219880317825818746677390139479 / 62490220571022341207266406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000), (6065164474800368461028935455569374901746793951668898637261417270640650461311235964384278887102288328501407724002773055016896948480399531178874161587687601805578226495782875269130684708049674625975807884210344038663961826580885496189838422281481841618544498445127028057601276225498670979142524719793376349095357836127845361360074229629022933699376782052175493943215570072556320628542798328290283165424149147724660812434858157484361676247884377478052186631149832517718673759743591 / 979191490429125004672265625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)⟩⟩

theorem transition34 : step 0 (step 1 (stage32)) = stage34 := by
  decide +kernel

end Computed

theorem result_eq_computed : result = Computed.stage34 := by
  have h : List.range 34 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by decide
  unfold result
  rw [h]
  simp only [List.foldr_cons, List.foldr_nil]
  change step 0 (step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 (step 10 (step 11 (step 12 (step 13 (step 14 (step 15 (step 16 (step 17 (step 18 (step 19 (step 20 (step 21 (step 22 (step 23 (step 24 (step 25 (step 26 (step 27 (step 28 (step 29 (step 30 (step 31 (step 32 (step 33 (Computed.stage0)))))))))))))))))))))))))))))))))) = Computed.stage34
  rw [Computed.transition4, Computed.transition8, Computed.transition12, Computed.transition16, Computed.transition20, Computed.transition24, Computed.transition28, Computed.transition32, Computed.transition34]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCertificateComparisons
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem central_bounds : CentralBounds result := by
  rw [result_eq_computed]
  simp only [CentralBounds, List.forall_mem_cons]
  decide +kernel

/-- Sylvester's strict inequalities and the denominator/linear-size comparisons. -/
def LinearBounds (s : State) : Prop :=
  let m := s.value.b
  let u := quotient s.value.a m
  let x := quotient s.derivB.d m
  let y := quotient s.derivZ.d m
  let κ : ℚ := (48/1000)^2
  κ < normSq x ∧
  (normSq x-κ)*(normSq y-κ) > (x.re*y.re+x.im*y.im)^2 ∧
  normSq (1 - (⟨0,centerZ/5⟩ : RationalComplex)*u) > (234/100)^2 ∧
  normSq u < (318/100)^2 ∧
  normSq x < (159/1000)^2 ∧ normSq y < (124/1000)^2 ∧
  x.re*y.im-x.im*y.re < 0

theorem linear_bounds : LinearBounds result := by
  rw [result_eq_computed]
  unfold LinearBounds
  decide +kernel

/-- Factorwise rational upper bound for the determinant on the parameter disk. -/
def determinantSqBound : ℚ :=
  ((List.range 34).map fun n =>
    ((n : ℚ)^2+(centerB+radius)^2)*(((n : ℚ)-5)^2+(centerB+radius)^2)).prod /
      (Nat.factorial 34 : ℚ)^4

theorem determinant_bound : determinantSqBound <
    (62/10000000000000 : ℚ)^2 * (normSq result.value.b)^2 := by
  rw [result_eq_computed]
  decide +kernel

theorem propagation_comparisons :
    6/10 < denominatorGap ∧ changeBound < 5/10000000 ∧
    jetError + tailError < 25/1000000000000 ∧
    (283/1000)*radius+25/1000000000000 < 3/1000000000 ∧
    (48/1000)*radius > 25/1000000000000 ∧
    (48/1000)*radius-25/1000000000000 = 91/200000000000 := by
  decide +kernel

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileMatrixProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

/-- Each factor in the finite product, including its manuscript normalization. -/
noncomputable def profileFactor (b Z : ℝ) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((n : ℂ)+1)⁻¹ • backwardMatrix 5 (Complex.I * Z) ((n : ℂ)-Complex.I*b)

noncomputable def profileProduct (b Z : ℝ) (K : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((K.factorial : ℂ)⁻¹) • backwardProduct 5 (Complex.I * Z) (-Complex.I*b) K

theorem profileFactor_product (b Z : ℝ) (K : ℕ) :
    ((List.range K).map (profileFactor b Z)).prod = profileProduct b Z K := by
  induction K with
  | zero => simp [profileProduct, backwardProduct]
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih]
    simp only [profileProduct, profileFactor, backwardProduct, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have he : (-Complex.I * (b : ℂ)) + K = (K : ℂ) - Complex.I*b := by ring
    rw [he]
    congr 1
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, _root_.mul_inv_rev]
    ring

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileCentralEnclosures
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

noncomputable def centralM : ℂ := toComplex result.value.b

theorem centralM_bounds : 9 < ‖centralM‖ ∧ ‖centralM‖ < 10 := by
  rcases central_bounds with ⟨hlo, hhi, _⟩
  have hl := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hu := (Rat.cast_lt (K := ℝ)).mpr hhi
  rw [← normSq_toComplex, Complex.normSq_eq_norm_sq] at hl hu
  norm_num only [Rat.cast_ofNat] at hl hu
  constructor <;> dsimp [centralM] <;> nlinarith [norm_nonneg (toComplex result.value.b)]

theorem centralM_ne_zero : centralM ≠ 0 := by
  exact norm_pos_iff.mp (lt_trans (by norm_num) centralM_bounds.1)

/-- Every computed derivative entry has the required size relative to m0. -/
theorem central_derivative_entries :
    (∀ v ∈ [result.derivB.a, result.derivB.b, result.derivB.c, result.derivB.d,
      result.derivZ.a, result.derivZ.b, result.derivZ.c, result.derivZ.d],
      ‖toComplex v‖ < 20*‖centralM‖) := by
  have h := central_bounds
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hder, _⟩
  intro v hv
  exact norm_toComplex_lt_mul v result.value.b 20 (by norm_num) (by
    simpa only [show (20 : ℚ)^2 = 400 by norm_num] using hder v hv)

/-- Every entry of E is below the prescribed 50000 |m0| bound. -/
theorem central_error_entries :
    ∀ e ∈ [result.error.a, result.error.b, result.error.c, result.error.d],
      0 ≤ (e : ℝ) ∧ (e : ℝ) < 50000*‖centralM‖ := by
  have h := central_bounds
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, herr⟩
  intro e he
  obtain ⟨hpos, hsq⟩ := herr e he
  have hepos : 0 ≤ (e : ℝ) := Rat.cast_nonneg.mpr hpos
  have hs := (Rat.cast_lt (K := ℝ)).mpr hsq
  push_cast at hs
  rw [← normSq_toComplex, Complex.normSq_eq_norm_sq] at hs
  refine ⟨hepos, ?_⟩
  dsimp [centralM]
  nlinarith [norm_nonneg (toComplex result.value.b)]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileMatrixMajorant
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem state_value_step (n : ℕ) (s : State) :
    complexMatrix (step n s).value = ((n : ℝ)+1)⁻¹ •
      (complexMatrix (factor n)*complexMatrix s.value) := by
  simp only [step, complexMatrix_scale_real, complexMatrix_mul]
  simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

theorem state_derivB_step (n : ℕ) (s : State) :
    complexMatrix (step n s).derivB = ((n : ℝ)+1)⁻¹ •
      (complexMatrix parameterB*complexMatrix s.value+
        complexMatrix (factor n)*complexMatrix s.derivB) := by
  simp only [step, complexMatrix_scale_real, complexMatrix_add, complexMatrix_mul]
  simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

theorem state_derivZ_step (n : ℕ) (s : State) :
    complexMatrix (step n s).derivZ = ((n : ℝ)+1)⁻¹ •
      (complexMatrix parameterZ*complexMatrix s.value+
        complexMatrix (factor n)*complexMatrix s.derivZ) := by
  simp only [step, complexMatrix_scale_real, complexMatrix_add, complexMatrix_mul]
  simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

theorem state_error_step (n : ℕ) (s : State) :
    rationalMatrix (step n s).error = ((n : ℝ)+1)⁻¹ •
      ((absoluteMatrix (factor n)+(radius : ℝ) •
          (absoluteMatrix parameterB+absoluteMatrix parameterZ))*rationalMatrix s.error+
        (absoluteMatrix parameterB+absoluteMatrix parameterZ)*
          (absoluteMatrix s.derivB+absoluteMatrix s.derivZ)) := by
  simp only [step, rationalMatrix_scale, rationalMatrix_add, rationalMatrix_mul,
    majorant, absoluteMatrix]
  simp only [Rat.cast_inv, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]

theorem profileFactor_affine (n : ℕ) (b z : ℝ) :
    profileFactor ((centerB : ℝ)+b) ((centerZ : ℝ)+z) n = ((n : ℝ)+1)⁻¹ •
      (complexMatrix (factor n)+b • complexMatrix parameterB+z • complexMatrix parameterZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [profileFactor, complexMatrix, factor, parameterB, parameterZ,
      Matrix2.toMatrix, backwardMatrix, RationalComplex.toComplex, Complex.real_smul,
      Complex.ext_iff] <;> ring

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileTaylorBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The computed K=34 majorant bounds the actual parameter-dependent product. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

theorem prefix_remainder (ns : List ℕ) (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    let s := ns.foldr step initial
    Dominates ((radius : ℝ)^2 • rationalMatrix s.error)
      ((ns.map (profileFactor ((centerB : ℝ)+b) ((centerZ : ℝ)+z))).prod-
        linearModel (complexMatrix s.value) (complexMatrix s.derivB) (complexMatrix s.derivZ) b z) := by
  induction ns with
  | nil =>
      dsimp only [List.foldr_nil]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [initial, linearModel, complexMatrix, rationalMatrix, Matrix2.zero,
          Matrix2.one, Matrix2.toMatrix]
  | cons n ns ih =>
      dsimp only at ih ⊢
      rw [List.foldr_cons, List.map_cons, List.prod_cons, profileFactor_affine,
        state_value_step, state_derivB_step, state_derivZ_step, state_error_step,
        Matrix.smul_mul]
      exact taylor_step_dominates _ _ _ _ _ _ _ _ _ _ _ _ _ b z (radius : ℝ)
        (((n : ℝ)+1)⁻¹) (by positivity) hb hz
        (absoluteMatrix_dominates (factor n)) (absoluteMatrix_dominates parameterB)
        (absoluteMatrix_dominates parameterZ) (absoluteMatrix_dominates _)
        (absoluteMatrix_dominates _) ih

/-- Parameter-uniform Taylor remainder with the precise certificate matrix E. -/
theorem profileProduct_remainder (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    Dominates ((radius : ℝ)^2 • rationalMatrix result.error)
      (profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34-
        linearModel (complexMatrix result.value) (complexMatrix result.derivB)
          (complexMatrix result.derivZ) b z) := by
  simpa only [profileFactor_product, result] using prefix_remainder (List.range 34) b z hb hz

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileEntryBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform entrywise bounds for the actual K=34 free matching product. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] profileProduct

theorem derivativeB_entry (i j : Fin 2) :
    ‖complexMatrix result.derivB i j‖ < 20*‖centralM‖ := by
  fin_cases i <;> fin_cases j <;> exact central_derivative_entries _ (by simp [Matrix2.toMatrix])

theorem derivativeZ_entry (i j : Fin 2) :
    ‖complexMatrix result.derivZ i j‖ < 20*‖centralM‖ := by
  fin_cases i <;> fin_cases j <;> exact central_derivative_entries _ (by simp [Matrix2.toMatrix])

theorem error_entry (i j : Fin 2) :
    rationalMatrix result.error i j < 50000*‖centralM‖ := by
  fin_cases i <;> fin_cases j <;> exact (central_error_entries _ (by simp [Matrix2.toMatrix])).2

/-- The entrywise complex Taylor remainder in `free:profile-enclosures`. -/
theorem profile_entry_remainder (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) (i j : Fin 2) :
    ‖profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 i j-
      complexMatrix result.value i j-
      (b : ℂ)*complexMatrix result.derivB i j-
      (z : ℂ)*complexMatrix result.derivZ i j‖ <
        50000*‖centralM‖*(radius : ℝ)^2 := by
  have h := profileProduct_remainder b z hb hz i j
  have he : 0 < (radius : ℝ)^2 := by norm_num [radius]
  have hs := mul_lt_mul_of_pos_left (error_entry i j) he
  have hnorm :
      ‖profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 i j-
        complexMatrix result.value i j-
        (b : ℂ)*complexMatrix result.derivB i j-
        (z : ℂ)*complexMatrix result.derivZ i j‖ ≤
          (radius : ℝ)^2*rationalMatrix result.error i j := by
    convert! h using 1
    all_goals try with_reducible_and_instances rfl
    simp only [linearModel, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul]
    congr 1
    ring
  exact hnorm.trans_lt (hs.trans_eq (by ring))

/-- The entire matrix varies by less than chi times the central denominator. -/
theorem profile_entry_variation (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) (i j : Fin 2) :
    ‖profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 i j-
      complexMatrix result.value i j‖ < (changeBound : ℝ)*‖centralM‖ := by
  let L := profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 i j
  let U := complexMatrix result.value i j
  let X := complexMatrix result.derivB i j
  let Y := complexMatrix result.derivZ i j
  have hδ : 0 ≤ (radius : ℝ) := by norm_num [radius]
  have hx : ‖(b : ℂ)*X‖ ≤ (radius : ℝ)*(20*‖centralM‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hb (derivativeB_entry i j).le (norm_nonneg _) hδ
  have hy : ‖(z : ℂ)*Y‖ ≤ (radius : ℝ)*(20*‖centralM‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hz (derivativeZ_entry i j).le (norm_nonneg _) hδ
  calc
    ‖L-U‖ = ‖(L-U-(b : ℂ)*X-(z : ℂ)*Y)+(b : ℂ)*X+(z : ℂ)*Y‖ := by
      congr 1; ring
    _ ≤ ‖L-U-(b : ℂ)*X-(z : ℂ)*Y‖+‖(b : ℂ)*X‖+‖(z : ℂ)*Y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < 50000*‖centralM‖*(radius : ℝ)^2+
        (radius : ℝ)*(20*‖centralM‖)+(radius : ℝ)*(20*‖centralM‖) := by
      exact add_lt_add_of_lt_of_le
        (add_lt_add_of_lt_of_le (profile_entry_remainder b z hb hz i j) hx) hy
    _ = _ := by unfold changeBound; push_cast <;> ring

noncomputable def normalizedProfile (b z : ℝ) (i j : Fin 2) : ℂ :=
  profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 i j/centralM

noncomputable def centralNormalized (i j : Fin 2) : ℂ :=
  complexMatrix result.value i j/centralM

theorem normalizedProfile_variation (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) (i j : Fin 2) :
    ‖normalizedProfile b z i j-centralNormalized i j‖ < (changeBound : ℝ) := by
  rw [normalizedProfile, centralNormalized, ← sub_div, norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr centralM_ne_zero)).mpr
    (profile_entry_variation b z hb hz i j)

@[simp] theorem centralNormalized_zero_one : centralNormalized 0 1 = 1 := by
  exact div_self centralM_ne_zero

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileLinearMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_add _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_mul _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_one _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_scale _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_scale_real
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

noncomputable def centralX : ℂ :=
  RationalComplex.toComplex (RationalComplex.quotient result.derivB.d result.value.b)
noncomputable def centralY : ℂ :=
  RationalComplex.toComplex (RationalComplex.quotient result.derivZ.d result.value.b)

/-- The concrete map has the precise lower bound needed in the degree argument. -/
theorem central_minimum_stretch (z : ℂ) :
    (48/1000 : ℝ)*‖z‖ ≤ ‖realLinearMap centralX centralY z‖ := by
  have h := linear_bounds
  rcases h with ⟨hx, hgram, _⟩
  apply realLinearMap_minimum_stretch centralX centralY (48/1000) (by norm_num) _ _ z
  · simp only [centralX, RationalComplex.normSq_toComplex]
    have hh := (Rat.cast_lt (K := ℝ)).mpr hx
    push_cast at hh ⊢
    exact hh
  · simp only [centralX, centralY, RationalComplex.normSq_toComplex,
      RationalComplex.toComplex_re, RationalComplex.toComplex_im]
    have hh := (Rat.cast_lt (K := ℝ)).mpr hgram
    push_cast at hh ⊢
    exact hh

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileNormalizedBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalized numerical bounds before division by the free-profile matching denominator. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate
open RationalComplex

attribute [local irreducible] profileProduct

theorem lt_norm_of_sq (v : RationalComplex) (c : ℚ) (hc : 0 ≤ c)
    (h : c^2 < normSq v) : (c : ℝ) < ‖toComplex v‖ := by
  have hh := (Rat.cast_lt (K := ℝ)).mpr h
  rw [← normSq_toComplex v, Complex.normSq_eq_norm_sq] at hh
  push_cast at hh
  have hc' : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc
  nlinarith [norm_nonneg (toComplex v)]

theorem central_u : centralNormalized 0 0 =
    toComplex (quotient result.value.a result.value.b) := by
  exact (toComplex_quotient _ _).symm

theorem central_u_bound : ‖centralNormalized 0 0‖ < (318/100 : ℝ) := by
  rcases linear_bounds with ⟨_, _, _, hu, _⟩
  rw [central_u]
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    norm_toComplex_lt_of_sq _ (318/100) (by norm_num) hu

theorem central_denominator_bound : (234/100 : ℝ) <
    ‖1-(Complex.I*(centerZ : ℝ)/5)*centralNormalized 0 0‖ := by
  rcases linear_bounds with ⟨_, _, hd, _⟩
  have h := lt_norm_of_sq _ (234/100) (by norm_num) hd
  have hi : toComplex (⟨0,centerZ/5⟩ : RationalComplex) = Complex.I*(centerZ : ℝ)/5 := by
    apply Complex.ext <;> simp [toComplex]
  simpa only [map_sub, map_one, map_mul, hi, ← central_u, Rat.cast_div, Rat.cast_ofNat] using h

theorem central_last_entry_bound : ‖centralNormalized 1 1‖ < (1/1000000000000 : ℝ) := by
  rcases central_bounds with ⟨_, _, _, _, _, _, hd, _⟩
  have h := norm_toComplex_lt_mul result.value.d result.value.b (1/1000000000000)
    (by norm_num) hd
  change ‖toComplex result.value.d/centralM‖ < _
  rw [norm_div]
  exact (div_lt_iff₀ (norm_pos_iff.mpr centralM_ne_zero)).mpr (by
    simpa only [centralM, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h)

theorem centralX_bound : ‖centralX‖ < (159/1000 : ℝ) := by
  rcases linear_bounds with ⟨_, _, _, _, hx, _⟩
  simpa only [centralX, Rat.cast_div, Rat.cast_ofNat] using
    norm_toComplex_lt_of_sq _ (159/1000) (by norm_num) hx

theorem centralY_bound : ‖centralY‖ < (124/1000 : ℝ) := by
  rcases linear_bounds with ⟨_, _, _, _, _, hy, _⟩
  simpa only [centralY, Rat.cast_div, Rat.cast_ofNat] using
    norm_toComplex_lt_of_sq _ (124/1000) (by norm_num) hy

theorem free_linear_size (b z : ℝ) (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    ‖(b : ℂ)*centralX+(z : ℂ)*centralY‖ ≤ (283/1000 : ℝ)*(radius : ℝ) := by
  have hδ : 0 ≤ (radius : ℝ) := by norm_num [radius]
  calc
    _ ≤ ‖(b : ℂ)*centralX‖+‖(z : ℂ)*centralY‖ := norm_add_le _ _
    _ = |b| *‖centralX‖+|z| *‖centralY‖ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (radius : ℝ)*(159/1000)+(radius : ℝ)*(124/1000) :=
      add_le_add (mul_le_mul hb centralX_bound.le (norm_nonneg _) hδ)
        (mul_le_mul hz centralY_bound.le (norm_nonneg _) hδ)
    _ = _ := by ring

theorem normalizedProfile_last_remainder (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    ‖normalizedProfile b z 1 1-((b : ℂ)*centralX+(z : ℂ)*centralY)‖ <
      (1/1000000000000 : ℝ)+50000*(radius : ℝ)^2 := by
  have hx : toComplex result.derivB.d/centralM = centralX := (toComplex_quotient _ _).symm
  have hy : toComplex result.derivZ.d/centralM = centralY := (toComplex_quotient _ _).symm
  have he : normalizedProfile b z 1 1-centralNormalized 1 1-
      ((b : ℂ)*centralX+(z : ℂ)*centralY) =
      (profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 1 1-
        toComplex result.value.d-(b : ℂ)*toComplex result.derivB.d-
        (z : ℂ)*toComplex result.derivZ.d)/centralM := by
    rw [← hx, ← hy]
    change profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 1 1/centralM-
      toComplex result.value.d/centralM-
      ((b : ℂ)*(toComplex result.derivB.d/centralM)+(z : ℂ)*(toComplex result.derivZ.d/centralM)) = _
    ring
  have hr : ‖normalizedProfile b z 1 1-centralNormalized 1 1-
      ((b : ℂ)*centralX+(z : ℂ)*centralY)‖ < 50000*(radius : ℝ)^2 := by
    rw [he, norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr centralM_ne_zero)).mpr
    convert! profile_entry_remainder b z hb hz 1 1 using 1
    all_goals try with_reducible_and_instances rfl
    ring
  calc
    _ = ‖(normalizedProfile b z 1 1-centralNormalized 1 1-
        ((b : ℂ)*centralX+(z : ℂ)*centralY))+centralNormalized 1 1‖ := by congr 1; ring
    _ ≤ ‖normalizedProfile b z 1 1-centralNormalized 1 1-
        ((b : ℂ)*centralX+(z : ℂ)*centralY)‖+‖centralNormalized 1 1‖ := norm_add_le _ _
    _ < _ := by linarith [central_last_entry_bound]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileDenominatorGap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem normalized_denominator_gap (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    (6/10 : ℝ) <
      ‖normalizedProfile b z 0 1-
        (Complex.I*((centerZ : ℝ)+z)/5)*normalizedProfile b z 0 0‖-
      (((centerZ : ℝ)+z)/5)*‖normalizedProfile b z 0 0‖ := by
  have hρ : 0 ≤ ((centerZ : ℝ)+(radius : ℝ))/5 := by norm_num [centerZ, radius]
  have he : 0 ≤ (radius : ℝ)/5 := by norm_num [radius]
  have hZ : 0 ≤ (centerZ : ℝ)+z := by
    have h := (abs_le.mp hz).1
    norm_num [centerZ, radius] at h ⊢
    linarith
  have hs : ‖Complex.I*((centerZ : ℝ)+z)/5‖ ≤ ((centerZ : ℝ)+(radius : ℝ))/5 := by
    simp only [← Complex.ofReal_add, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, abs_of_nonneg hZ]
    linarith [(abs_le.mp hz).2]
  have hdiff : ‖Complex.I*((centerZ : ℝ)+z)/5-Complex.I*(centerZ : ℝ)/5‖ ≤ (radius : ℝ)/5 := by
    have heq : Complex.I*((centerZ : ℝ)+z)/5-Complex.I*(centerZ : ℝ)/5 = Complex.I*z/5 := by
      push_cast <;> ring
    rw [heq]
    simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat]
    linarith
  have hg := gap_of_near (normalizedProfile b z 0 0) (normalizedProfile b z 0 1)
    (centralNormalized 0 0) (Complex.I*((centerZ : ℝ)+z)/5)
    (Complex.I*(centerZ : ℝ)/5) (changeBound : ℝ)
    (((centerZ : ℝ)+(radius : ℝ))/5) ((radius : ℝ)/5) (318/100) (234/100)
    hρ he
    (by simpa only [centralNormalized_zero_one] using (normalizedProfile_variation b z hb hz 0 1).le)
    (normalizedProfile_variation b z hb hz 0 0).le central_u_bound.le hs hdiff
    central_denominator_bound.le
  have hcert : (6/10 : ℝ) < (denominatorGap : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr propagation_comparisons.1
  have hid : (denominatorGap : ℝ) =
      234/100-((changeBound : ℝ)+(((centerZ : ℝ)+(radius : ℝ))/5)*(changeBound : ℝ)+
        ((radius : ℝ)/5)*(318/100))-
      (((centerZ : ℝ)+(radius : ℝ))/5)*(318/100+(changeBound : ℝ)) := by
    unfold denominatorGap
    push_cast
    ring
  rw [hid] at hcert
  have hsnorm : ‖Complex.I*((centerZ : ℝ)+z)/5‖ = ((centerZ : ℝ)+z)/5 := by
    simp only [← Complex.ofReal_add, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, abs_of_nonneg hZ]
  rw [hsnorm] at hg
  exact hcert.trans_le hg

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientAlgebra
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileNonvanishing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The computed denominator gap proves that the actual free slow profile is nonzero. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] backwardProduct normalizedMatchingB normalizedMatchingC
  profileProduct

theorem actualZ_pos (z : ℝ) (hz : |z| ≤ (radius : ℝ)) :
    0 < (centerZ : ℝ)+z := by
  have h := (abs_le.mp hz).1
  norm_num [centerZ, radius] at h ⊢
  linarith

/-- The tail used in the finite product is the actual normalized analytic tail. -/
theorem profile_tail_disk (b z : ℝ) (hz : |z| ≤ (radius : ℝ)) :
    let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
    let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
    normalizedMatchingC q 6 s 34 ≠ 0 ∧
      ‖normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34+s/5‖ ≤
        ((centerZ : ℝ)+z)/5 := by
  dsimp only
  have hZ := actualZ_pos z hz
  have h := normalizedMatching_tail_disk 0 0 34
    (-Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)) (Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ))
    (by norm_num) (by decide) (by simp) (by simp) (by simpa using hZ.ne')
  refine ⟨h.1, ?_⟩
  have hd := h.2
  simp only [Nat.cast_zero, Complex.ofReal_zero, zero_add] at hd
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hd
  have hs : ‖Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)/(5 : ℂ)‖ = ((centerZ : ℝ)+z)/5 := by
    simp only [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos hZ]
  rw [hs] at hd
  nlinarith [norm_nonneg (normalizedMatchingB (-Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)) 6
    (Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)) 34/normalizedMatchingC (-Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)) 6
    (Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)) 34+Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)/5)]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileMatchingQuotient
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual logarithmic derivative equals the quotient of the matched column. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] backwardProduct profileProduct
  normalizedMatchingB normalizedMatchingC

noncomputable def freeProfileJ (b Z : ℝ) : ℂ :=
  let q : ℂ := -Complex.I*(b : ℂ)
  q*regularizedSlowSolution (q+1) 7 (-Complex.I*(Z : ℂ))/
    regularizedSlowSolution q 6 (-Complex.I*(Z : ℂ))

/-- The normalization of the finite matrix cancels in the component ratio. -/
theorem freeProfileJ_eq_matched (b z : ℝ)
    (hz : |z| ≤ (radius : ℝ)) :
    let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
    let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
    let r := normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34
    freeProfileJ ((centerB : ℝ)+b) ((centerZ : ℝ)+z) =
      (normalizedProfile b z 1 0*r+normalizedProfile b z 1 1)/
        (normalizedProfile b z 0 0*r+normalizedProfile b z 0 1) := by
  dsimp only
  let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
  let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
  let r := normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34
  have hq : -1 < q.re := by simp [q]
  have hsre : s.re = 0 := by simp [s]
  have hsim : s.im ≠ 0 := by
    have he := (abs_le.mp hz).1
    have hZ : 0 < (centerZ : ℝ)+z := by norm_num [centerZ, radius] at he ⊢ <;> linarith
    simpa [s] using hZ.ne'
  have hC := (profile_tail_disk b z hz).1
  have hv := normalizedMatching_ratio_column q 5 34 s (by decide) hq hsre hsim hC
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, Pi.smul_apply, smul_eq_mul, slowBoundaryColumn] at h0 h1
  change backwardProduct 5 s q 34 0 0*r+backwardProduct 5 s q 34 0 1 =
    (normalizedMatchingC q 6 s 34)⁻¹*regularizedSlowSolution q 6 (-s) at h0
  change backwardProduct 5 s q 34 1 0*r+backwardProduct 5 s q 34 1 1 =
    (normalizedMatchingC q 6 s 34)⁻¹*(q*regularizedSlowSolution (q+1) 7 (-s)) at h1
  have hfac : (Nat.factorial 34 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 34
  have hn : ∀ i j, normalizedProfile b z i j =
      ((Nat.factorial 34 : ℂ)⁻¹/centralM)*backwardProduct 5 s q 34 i j := by
    intro i j
    unfold normalizedProfile profileProduct
    simp only [Matrix.smul_apply, smul_eq_mul]
    change ((Nat.factorial 34 : ℂ)⁻¹*backwardProduct 5 s q 34 i j)/centralM = _
    ring
  rw [hn 1 0, hn 1 1, hn 0 0, hn 0 1]
  simp only [mul_assoc]
  rw [← mul_add, ← mul_add]
  change freeProfileJ ((centerB : ℝ)+b) ((centerZ : ℝ)+z) =
    _*(backwardProduct 5 s q 34 1 0*r+backwardProduct 5 s q 34 1 1)/
      (_*(backwardProduct 5 s q 34 0 0*r+backwardProduct 5 s q 34 0 1))
  rw [h0, h1]
  have hscale : ((Nat.factorial 34 : ℂ)⁻¹/centralM) ≠ 0 :=
    div_ne_zero (inv_ne_zero hfac) centralM_ne_zero
  rw [mul_div_mul_left _ _ hscale, mul_div_mul_left _ _ (inv_ne_zero hC)]
  simp only [freeProfileJ, q, s, neg_mul]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileQuotientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual free-profile quotient on the certified disk. -/

namespace DefocusingNLS.ProfileCertificate

noncomputable def diskProfile (w : Metric.closedBall (0 : ℂ) (radius : ℝ)) : ℂ :=
  freeProfileJ ((centerB : ℝ)+w.val.re) ((centerZ : ℝ)+w.val.im)

theorem disk_coordinates (w : Metric.closedBall (0 : ℂ) (radius : ℝ)) :
    |w.val.re| ≤ (radius : ℝ) ∧ |w.val.im| ≤ (radius : ℝ) := by
  have h : ‖w.val‖ ≤ (radius : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using w.property
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileDeterminantBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_add _root_.OAI.DefocusingNLS.ProfileCertificate.complexMatrix_scale_real
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar determinant bound holds for the actual parameter-dependent product. -/

open Matrix BigOperators
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] backwardProduct profileProduct

theorem backward_det_normSq (b Z : ℝ) (K : ℕ) :
    Complex.normSq (backwardProduct 5 (Complex.I*Z) (-Complex.I*b) K).det =
      ∏ n ∈ Finset.range K, (((n : ℝ)^2+b^2)*(((n : ℝ)-5)^2+b^2)) := by
  induction K with
  | zero => simp [backwardProduct]
  | succ K ih =>
      rw [backwardProduct, Matrix.det_mul, Complex.normSq_mul, ih,
        det_backwardMatrix, Finset.prod_range_succ]
      congr 1
      rw [Complex.normSq_mul]
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
      ring

theorem profile_det_normSq (b Z : ℝ) (K : ℕ) :
    Complex.normSq (profileProduct b Z K).det =
      (∏ n ∈ Finset.range K, (((n : ℝ)^2+b^2)*(((n : ℝ)-5)^2+b^2)))/
        (K.factorial : ℝ)^4 := by
  rw [profileProduct, Matrix.det_smul, Fintype.card_fin, Complex.normSq_mul,
    map_pow, Complex.normSq_inv, Complex.normSq_natCast, backward_det_normSq]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, mul_pow]
  ring

theorem profile_det_bound (b Z B : ℝ) (hB : |b| ≤ B) (K : ℕ) :
    Complex.normSq (profileProduct b Z K).det ≤
      (∏ n ∈ Finset.range K, (((n : ℝ)^2+B^2)*(((n : ℝ)-5)^2+B^2)))/
        (K.factorial : ℝ)^4 := by
  rw [profile_det_normSq]
  have hBB : 0 ≤ B := (abs_nonneg b).trans hB
  have hb : b^2 ≤ B^2 := by
    have h := mul_self_le_mul_self (abs_nonneg b) hB
    nlinarith [sq_abs b]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.prod_le_prod
  · intro n _; positivity
  · intro n _
    apply mul_le_mul <;> nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ)-5)]

theorem certificate_as_real : (determinantSqBound : ℝ) =
    (∏ n ∈ Finset.range 34,
      (((n : ℝ)^2+((centerB : ℝ)+(radius : ℝ))^2)*
        (((n : ℝ)-5)^2+((centerB : ℝ)+(radius : ℝ))^2)))/(Nat.factorial 34 : ℝ)^4 := by
  unfold determinantSqBound
  simp only [bind_pure_comp, List.map_eq_map, List.map_map, Function.comp_def]
  rw [← List.prod_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  push_cast
  rfl

/-- Uniform determinant modulus bound throughout the certificate square. -/
theorem actual_profile_determinant_bound (b z : ℝ) (hb : |b| ≤ (radius : ℝ)) :
    ‖(profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34).det‖ <
      (62/10000000000000 : ℝ)*‖RationalComplex.toComplex result.value.b‖^2 := by
  have hcb : 0 ≤ (centerB : ℝ) := by norm_num [centerB]
  have hB : |(centerB : ℝ)+b| ≤ (centerB : ℝ)+(radius : ℝ) := by
    exact (abs_add_le _ _).trans (by
      simpa only [abs_of_nonneg hcb] using add_le_add le_rfl hb)
  have hu := profile_det_bound ((centerB : ℝ)+b) ((centerZ : ℝ)+z)
    ((centerB : ℝ)+(radius : ℝ)) hB 34
  rw [← certificate_as_real] at hu
  have hc := (Rat.cast_lt (K := ℝ)).mpr determinant_bound
  push_cast at hc
  rw [← RationalComplex.normSq_toComplex, Complex.normSq_eq_norm_sq] at hc
  have hs := hu.trans_lt hc
  rw [Complex.normSq_eq_norm_sq] at hs
  nlinarith [norm_nonneg ((profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34).det),
    sq_nonneg ‖RationalComplex.toComplex result.value.b‖]

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileJetError
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem normalized_first_denominator_lower (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    1-(changeBound : ℝ) ≤ ‖normalizedProfile b z 0 1‖ := by
  have h := normalizedProfile_variation b z hb hz 0 1
  rw [centralNormalized_zero_one] at h
  have hn := norm_sub_norm_le (1 : ℂ) (normalizedProfile b z 0 1)
  rw [norm_one, norm_sub_rev] at hn
  linarith

theorem normalized_zero_tail_error (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    ‖normalizedProfile b z 1 1/normalizedProfile b z 0 1-
      ((b : ℂ)*centralX+(z : ℂ)*centralY)‖ ≤ (jetError : ℝ) := by
  have h := ratio_error (normalizedProfile b z 1 1) (normalizedProfile b z 0 1)
    ((b : ℂ)*centralX+(z : ℂ)*centralY)
    ((1/1000000000000 : ℝ)+50000*(radius : ℝ)^2) (changeBound : ℝ)
    ((283/1000 : ℝ)*(radius : ℝ))
    (by positivity) (by norm_num [changeBound, radius]) (by norm_num [changeBound, radius])
    (by norm_num [radius]) (normalizedProfile_last_remainder b z hb hz).le
    (by simpa only [centralNormalized_zero_one] using (normalizedProfile_variation b z hb hz 0 1).le)
    (free_linear_size b z hb hz)
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  unfold jetError
  push_cast
  ring

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileTailError
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagation of the strict tail disk to the actual free-profile quotient. -/

open Matrix
namespace DefocusingNLS.ProfileCertificate

attribute [local irreducible] profileProduct normalizedMatchingB normalizedMatchingC

theorem normalized_profile_determinant_bound (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) :
    ‖Matrix.det (normalizedProfile b z)‖ < (62/10000000000000 : ℝ) := by
  have hm : normalizedProfile b z =
      centralM⁻¹ • profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34 := by
    ext i j
    simp only [normalizedProfile, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [hm, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, norm_inv]
  have h := actual_profile_determinant_bound b z hb
  change ‖(profileProduct ((centerB : ℝ)+b) ((centerZ : ℝ)+z) 34).det‖ <
    (62/10000000000000 : ℝ)*‖centralM‖^2 at h
  have hn : 0 < ‖centralM‖^2 := pow_pos (norm_pos_iff.mpr centralM_ne_zero) _
  have hd := (div_lt_iff₀ hn).mpr h
  convert! hd using 1
  all_goals try with_reducible_and_instances rfl
  simp only [div_eq_mul_inv, inv_pow]
  ring

theorem actual_tail_error (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    ‖freeProfileJ ((centerB : ℝ)+b) ((centerZ : ℝ)+z)-
      normalizedProfile b z 1 1/normalizedProfile b z 0 1‖ < (tailError : ℝ) := by
  let q : ℂ := -Complex.I*(((centerB : ℝ)+b : ℝ) : ℂ)
  let s : ℂ := Complex.I*(((centerZ : ℝ)+z : ℝ) : ℂ)
  let r := normalizedMatchingB q 6 s 34/normalizedMatchingC q 6 s 34
  have hδ : 0 ≤ (radius : ℝ) := by norm_num [radius]
  have hZ : 0 < (centerZ : ℝ)+z := by
    have hz' := (abs_le.mp hz).1
    norm_num [centerZ, radius] at hz' ⊢
    linarith
  have hsn : ‖s/5‖ = ((centerZ : ℝ)+z)/5 := by
    simp only [s, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_ofNat, abs_of_pos hZ]
  have hr : ‖r+s/5‖ ≤ ((centerZ : ℝ)+z)/5 := (profile_tail_disk b z hz).2
  have hru : ‖r‖ ≤ 2*((centerZ : ℝ)+(radius : ℝ))/5 := by
    have ht : ‖r‖ ≤ ‖r+s/5‖+‖s/5‖ := by
      calc
        _ = ‖(r+s/5)-s/5‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    rw [hsn] at ht
    linarith [(abs_le.mp hz).2]
  have hgap := normalized_denominator_gap b z hb hz
  simp only [← Complex.ofReal_add] at hgap
  have hden := matched_denominator_lower (normalizedProfile b z) r (s/5)
    (((centerZ : ℝ)+z)/5) hr
  have hd : (6/10 : ℝ) ≤ ‖normalizedProfile b z 0 0*r+normalizedProfile b z 0 1‖ := by
    dsimp only [s] at hden
    linarith
  have hχ : 0 < 1-(changeBound : ℝ) := by norm_num [changeBound, radius]
  have ht := matched_quotient_bound (normalizedProfile b z) r
    (1-(changeBound : ℝ)) (6/10) hχ (by norm_num)
    (normalized_first_denominator_lower b z hb hz) hd
  rw [freeProfileJ_eq_matched b z hz]
  change ‖(normalizedProfile b z 1 0*r+normalizedProfile b z 1 1)/
    (normalizedProfile b z 0 0*r+normalizedProfile b z 0 1)-
      normalizedProfile b z 1 1/normalizedProfile b z 0 1‖ < _
  apply ht.trans_lt
  have hdet := normalized_profile_determinant_bound b z hb
  have hu : 0 < 2*((centerZ : ℝ)+(radius : ℝ))/5 := by norm_num [centerZ, radius]
  have hm : ‖r‖*‖Matrix.det (normalizedProfile b z)‖ <
      (2*((centerZ : ℝ)+(radius : ℝ))/5)*(62/10000000000000) :=
    (mul_le_mul_of_nonneg_right hru (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hdet hu)
  have hquot := (div_lt_div_iff_of_pos_right (mul_pos hχ (by norm_num : (0 : ℝ)<6/10))).mpr hm
  convert! hquot using 1
  all_goals try with_reducible_and_instances rfl
  unfold tailError
  push_cast
  ring

/-- The certified small error applies to the genuine logarithmic derivative. -/
theorem free_profile_linear_error (b z : ℝ)
    (hb : |b| ≤ (radius : ℝ)) (hz : |z| ≤ (radius : ℝ)) :
    ‖freeProfileJ ((centerB : ℝ)+b) ((centerZ : ℝ)+z)-
      ((b : ℂ)*centralX+(z : ℂ)*centralY)‖ < (25/1000000000000 : ℝ) := by
  have ht := actual_tail_error b z hb hz
  have hj := normalized_zero_tail_error b z hb hz
  have hsum := (Rat.cast_lt (K := ℝ)).mpr propagation_comparisons.2.2.1
  push_cast at hsum
  calc
    _ = ‖(freeProfileJ ((centerB : ℝ)+b) ((centerZ : ℝ)+z)-
        normalizedProfile b z 1 1/normalizedProfile b z 0 1)+
      (normalizedProfile b z 1 1/normalizedProfile b z 0 1-
        ((b : ℂ)*centralX+(z : ℂ)*centralY))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ < (tailError : ℝ)+(jetError : ℝ) := add_lt_add_of_lt_of_le ht hj
    _ < _ := by linarith

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileZeroCriterion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Brouwer's theorem applied to the specific certified central linear map. -/

namespace DefocusingNLS.ProfileCertificate

theorem central_linear_injective : Function.Injective (realLinearMap centralX centralY) := by
  intro x y hxy
  have hz : realLinearMap centralX centralY (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  have hb := central_minimum_stretch (x-y)
  rw [hz, norm_zero] at hb
  have hn : ‖x-y‖ = 0 := by nlinarith [norm_nonneg (x-y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

noncomputable def centralLinearEquiv : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (realLinearMap centralX centralY).toLinearMap
    ⟨central_linear_injective, LinearMap.injective_iff_surjective.mp central_linear_injective⟩).toContinuousLinearEquiv

@[simp] theorem centralLinearEquiv_apply (z : ℂ) :
    centralLinearEquiv z = realLinearMap centralX centralY z := rfl

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileExistence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A zero of the actual free-profile matching quotient in the certified disk. -/

namespace DefocusingNLS.ProfileCertificate

theorem diskProfile_linear_error (w : Metric.closedBall (0 : ℂ) (radius : ℝ)) :
    ‖diskProfile w-realLinearMap centralX centralY w.val‖ < (25/1000000000000 : ℝ) := by
  obtain ⟨hb, hz⟩ := disk_coordinates w
  simpa only [diskProfile, realLinearMap_apply] using
    free_profile_linear_error w.val.re w.val.im hb hz

theorem diskProfile_bound (w : Metric.closedBall (0 : ℂ) (radius : ℝ)) :
    ‖diskProfile w‖ < (3/1000000000 : ℝ) := by
  obtain ⟨hb, hz⟩ := disk_coordinates w
  have he := diskProfile_linear_error w
  have hl := free_linear_size w.val.re w.val.im hb hz
  rw [← realLinearMap_apply] at hl
  have hc := (Rat.cast_lt (K := ℝ)).mpr propagation_comparisons.2.2.2.1
  push_cast at hc
  have hn : ‖diskProfile w‖ ≤
      ‖diskProfile w-realLinearMap centralX centralY w.val‖+
        ‖realLinearMap centralX centralY w.val‖ := by
    calc
      _ = ‖(diskProfile w-realLinearMap centralX centralY w.val)+
          realLinearMap centralX centralY w.val‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  linarith

/-- The free matching condition is the vanishing of the actual spatial derivative. -/
theorem freeProfileJ_eq_log_derivative (b Z : ℝ) (hZ : 0 < Z) :
    freeProfileJ b Z =
      -deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ))/
        regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ)) := by
  have h := (hasDerivAt_regularizedSlowSolution_shift_closed
    (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))
    (by simp) (by simp) (by simpa using hZ.ne')).deriv
  rw [h]
  unfold freeProfileJ
  ring

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_ProfileProductMatching
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

noncomputable def profileProductLinearEquiv : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr centralLinearEquiv

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPaperRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeInitialField
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeInitialExistence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeShootingData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The nonsingular amplitude-to-velocity formula and its inner-ball potential bounds. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialAverage_const (c r : ℝ) : radialAverage (fun _ => c) r=c/12 := by
  simp only [radialAverage,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

theorem radialAverage_mono (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (r : ℝ) (hr : 0 ≤ r) (hfg : ∀ t ∈ Icc 0 r, f t ≤ g t) :
    radialAverage f r ≤ radialAverage g r := by
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (((hf.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1)
    (((hg.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1)
  intro s hs
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs.1 11)
  exact hfg _ ⟨mul_nonneg hr hs.1,mul_le_of_le_one_right hr hs.2⟩

noncomputable def radialVelocityRatio (c : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  c*radialAverage (fun t => (A t)^2) r/(A r)^2

noncomputable def radialAmplitudePotential (c b : ℝ) (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  b+r^2/16-r^2*(radialVelocityRatio c A r)^2/4

theorem radialVelocityRatio_bounds (c R : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6)
    (A : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialVelocityRatio c A r ∈ Icc (49/100 : ℝ) (51/100) := by
  have hsq : (999/1000 : ℝ)^2 ≤ (A r)^2 := by
    nlinarith [(hAI r hr).1]
  have hsq1 : (A r)^2 ≤ 1 := by
    have hi := hAI r hr
    exact pow_le_one₀ (le_trans (by norm_num) hi.1) hi.2
  have hpos : 0 < (A r)^2 := by nlinarith
  have hl := radialAverage_mono (fun _ => (999/1000 : ℝ)^2) (fun t => (A t)^2)
    continuous_const (hA.pow 2) r hr.1 (by
      intro t ht
      have hi := (hAI t ⟨ht.1,ht.2.trans hr.2⟩).1
      nlinarith)
  have hu := radialAverage_mono (fun t => (A t)^2) (fun _ => (1 : ℝ))
    (hA.pow 2) continuous_const r hr.1 (by
      intro t ht
      have hi := hAI t ⟨ht.1,ht.2.trans hr.2⟩
      nlinarith [hi.1,hi.2])
  rw [radialAverage_const] at hl hu
  have ha0 : 0 ≤ radialAverage (fun t => (A t)^2) r := by linarith
  have hnlo : (599/100 : ℝ)*((999/1000 : ℝ)^2/12) ≤
      c*radialAverage (fun t => (A t)^2) r :=
    mul_le_mul hc.1 hl (by positivity) (by linarith [hc.1])
  have hnhi : c*radialAverage (fun t => (A t)^2) r ≤ (6 : ℝ)*(1/12) :=
    mul_le_mul hc.2 hu ha0 (by norm_num)
  constructor
  · apply (le_div_iff₀ hpos).2
    nlinarith
  · apply (div_le_iff₀ hpos).2
    nlinarith

theorem radialAmplitudePotential_bounds (c b R : ℝ)
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hR : R^2 ≤ 11) (A : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialAmplitudePotential c b A r ∈ Icc (3/10 : ℝ) (1/2) := by
  have hw := radialVelocityRatio_bounds c R hc A hA hAI r hr
  have hl : (49/100 : ℝ)^2 ≤ (radialVelocityRatio c A r)^2 := by nlinarith [hw.1]
  have hu : (radialVelocityRatio c A r)^2 ≤ (51/100 : ℝ)^2 := by nlinarith [hw.1,hw.2]
  have hrR : r^2 ≤ 11 := ((sq_le_sq₀ hr.1 (hr.1.trans hr.2)).2 hr.2).trans hR
  have hp := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have hm := mul_le_mul_of_nonneg_left hl (sq_nonneg r)
  unfold radialAmplitudePotential
  constructor <;> nlinarith [hb.1,hb.2,sq_nonneg r]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialVelocityEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialAverage_sub (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    radialAverage (f-g) r=radialAverage f r-radialAverage g r := by
  unfold radialAverage
  simp only [Pi.sub_apply,sub_mul]
  apply intervalIntegral.integral_sub
  · exact ((hf.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1
  · exact ((hg.comp (continuous_const.mul continuous_id)).mul
      (continuous_id.pow 11)).intervalIntegrable 0 1

theorem radial_unit_square_difference (x y D : ℝ) (hD : 0 ≤ D)
    (hx : x ∈ Icc (999/1000 : ℝ) 1) (hy : y ∈ Icc (999/1000 : ℝ) 1)
    (hxy : |x-y| ≤ D) : |x^2-y^2| ≤ 2*D := by
  have he : x^2-y^2=(x-y)*(x+y) := by ring
  rw [he,abs_mul,abs_of_nonneg (by linarith [hx.1,hy.1] : 0 ≤ x+y)]
  have h := mul_le_mul hxy (by linarith [hx.2,hy.2] : x+y ≤ 2)
    (by linarith [hx.1,hy.1] : 0 ≤ x+y) hD
  linarith

theorem radialAverage_square_difference (R D : ℝ) (hD : 0 ≤ D) (A B : ℝ → ℝ)
    (hA : Continuous A) (hB : Continuous B)
    (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (hBI : ∀ t ∈ Icc 0 R, B t ∈ Icc (999/1000 : ℝ) 1)
    (hAB : ∀ t ∈ Icc 0 R, |A t-B t| ≤ D) (r : ℝ) (hr : r ∈ Icc 0 R) :
    |radialAverage (fun t => (A t)^2) r-radialAverage (fun t => (B t)^2) r| ≤ D/6 := by
  let f : ℝ → ℝ := (fun t => (A t)^2)-(fun t => (B t)^2)
  have hf : Continuous f := (hA.pow 2).sub (hB.pow 2)
  have hfb : ∀ t ∈ Icc 0 r, |f t| ≤ 2*D := by
    intro t ht
    have htR : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hr.2⟩
    exact radial_unit_square_difference (A t) (B t) D hD (hAI t htR) (hBI t htR) (hAB t htR)
  have hu := radialAverage_mono f (fun _ => 2*D) hf continuous_const r hr.1
    (fun t ht => (le_abs_self (f t)).trans (hfb t ht))
  have hl := radialAverage_mono (fun _ => -(2*D)) f continuous_const hf r hr.1
    (fun t ht => (abs_le.1 (hfb t ht)).1)
  rw [radialAverage_const] at hu hl
  have he : radialAverage f r=radialAverage (fun t => (A t)^2) r-
      radialAverage (fun t => (B t)^2) r := radialAverage_sub _ _ (hA.pow 2) (hB.pow 2) r
  rw [he] at hu hl
  exact abs_le.2 ⟨by linarith,by linarith⟩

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

theorem radialAverage_unit_square_bounds (R : ℝ) (A : ℝ → ℝ) (hA : Continuous A)
    (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    radialAverage (fun t => (A t)^2) r ∈ Icc 0 (1/12 : ℝ) := by
  have hl := radialAverage_mono (fun _ => (0 : ℝ)) (fun t => (A t)^2)
    continuous_const (hA.pow 2) r hr.1 (fun t _ => sq_nonneg (A t))
  have hu := radialAverage_mono (fun t => (A t)^2) (fun _ => (1 : ℝ))
    (hA.pow 2) continuous_const r hr.1 (by
      intro t ht
      have hi := hAI t ⟨ht.1,ht.2.trans hr.2⟩
      nlinarith [hi.1,hi.2])
  rw [radialAverage_const] at hl hu
  constructor <;> linarith

theorem radialVelocityRatio_difference (c R D : ℝ) (hc : c ∈ Icc (599/100 : ℝ) 6)
    (hD : 0 ≤ D) (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (hBI : ∀ t ∈ Icc 0 R, B t ∈ Icc (999/1000 : ℝ) 1)
    (hAB : ∀ t ∈ Icc 0 R, |A t-B t| ≤ D) (r : ℝ) (hr : r ∈ Icc 0 R) :
    |radialVelocityRatio c A r-radialVelocityRatio c B r| ≤ 3*D := by
  exact radial_velocity_quotient_difference c _ _ (A r) (B r) D hD
    ⟨by linarith [hc.1],hc.2⟩ (radialAverage_unit_square_bounds R B hB hBI r hr)
    (hAI r hr) (hBI r hr)
    (radialAverage_square_difference R D hD A B hA hB hAI hBI hAB r hr)
    (radial_unit_square_difference (A r) (B r) D hD (hAI r hr) (hBI r hr) (hAB r hr))

theorem radialAmplitudePotential_difference (c b R D : ℝ)
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hR : R^2 ≤ 11) (hD : 0 ≤ D)
    (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAI : ∀ t ∈ Icc 0 R, A t ∈ Icc (999/1000 : ℝ) 1)
    (hBI : ∀ t ∈ Icc 0 R, B t ∈ Icc (999/1000 : ℝ) 1)
    (hAB : ∀ t ∈ Icc 0 R, |A t-B t| ≤ D) (r : ℝ) (hr : r ∈ Icc 0 R) :
    |radialAmplitudePotential c b A r-radialAmplitudePotential c b B r| ≤ 10*D := by
  have hρA := radialVelocityRatio_bounds c R hc A hA hAI r hr
  have hρB := radialVelocityRatio_bounds c R hc B hB hBI r hr
  have hρ := radialVelocityRatio_difference c R D hc hD A B hA hB hAI hBI hAB r hr
  have hs : |(radialVelocityRatio c A r)^2-(radialVelocityRatio c B r)^2| ≤ (153/50 : ℝ)*D := by
    have he : (radialVelocityRatio c A r)^2-(radialVelocityRatio c B r)^2=
        (radialVelocityRatio c A r-radialVelocityRatio c B r)*
          (radialVelocityRatio c A r+radialVelocityRatio c B r) := by ring
    rw [he,abs_mul,abs_of_nonneg (by linarith [hρA.1,hρB.1] : 0 ≤ radialVelocityRatio c A r+radialVelocityRatio c B r)]
    have h := mul_le_mul hρ (by linarith [hρA.2,hρB.2] :
      radialVelocityRatio c A r+radialVelocityRatio c B r ≤ (102/100 : ℝ))
      (by linarith [hρA.1,hρB.1]) (by positivity : 0 ≤ 3*D)
    nlinarith
  have hrR : r^2 ≤ 11 := ((sq_le_sq₀ hr.1 (hr.1.trans hr.2)).2 hr.2).trans hR
  have he : radialAmplitudePotential c b A r-radialAmplitudePotential c b B r=
      r^2/4*((radialVelocityRatio c B r)^2-(radialVelocityRatio c A r)^2) := by
    unfold radialAmplitudePotential
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^2/4),abs_sub_comm]
  have h := mul_le_mul (by linarith : r^2/4 ≤ (11/4 : ℝ)) hs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 11/4)
  nlinarith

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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPolarDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem differentiable_radialShootingAmplitude (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖) (a : ℝ) :
    Differentiable ℝ (radialShootingAmplitude R L M hR hL hM N hN hBound hLip a) := by
  intro r
  have hf := continuous_radialInitialForcing R (1+L*R) N hN
    (radialShootingState R L M hR hL hM N hN hBound hLip a)
  exact ((hasDerivAt_radialVolterra _ hf r).const_add a).differentiableAt

theorem differentiableAt_deriv_radialShootingAmplitude (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a r : ℝ) (hr : r ≠ 0) :
    DifferentiableAt ℝ (deriv (radialShootingAmplitude R L M hR hL hM N hN hBound hLip a)) r := by
  let f := radialInitialForcing R (1+L*R) N
    (radialShootingState R L M hR hL hM N hN hBound hLip a)
  have hf : Continuous f := continuous_radialInitialForcing R (1+L*R) N hN _
  have he : deriv (radialShootingAmplitude R L M hR hL hM N hN hBound hLip a)=
      fun t => t*radialAverage f t := by
    funext t
    exact ((hasDerivAt_radialVolterra f hf t).const_add a).deriv
  rw [he]
  exact ((hasDerivAt_id r).mul (hasDerivAt_radialAverage f hf r hr)).differentiableAt

theorem radialShootingAmplitude_eq (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a r : ℝ) (hr : r ∈ Icc 0 R) :
    radialShootingAmplitude R L M hR hL hM N hN hBound hLip a r=
      Real.exp ((1+L*R)*r)*radialShootingState R L M hR hL hM N hN hBound hLip a r := by
  rw [radialShootingState_fixed R L M hR hL hM N hN hBound hLip a r]
  simp only [radialInitialPicard,radialClamp_eq R r hr,radialShootingAmplitude]
  rw [← mul_assoc,← Real.exp_add]
  ring_nf
  simp only [Real.exp_zero,mul_one]

theorem radialShootingAmplitude_equation (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a : ℝ) :
    let A := radialShootingAmplitude R L M hR hL hM N hN hBound hLip a
    Continuous A ∧ A 0=a ∧ HasDerivAt A 0 0 ∧
      (∀ r ∈ Icc 0 R, A r=a+radialVolterra (fun t => N t (A t)) r) ∧
      (∀ r ∈ Ioo 0 R, deriv (deriv A) r+11/r*deriv A r=N r (A r)) := by
  let A := radialShootingAmplitude R L M hR hL hM N hN hBound hLip a
  let v := radialShootingState R L M hR hL hM N hN hBound hLip a
  let f := radialInitialForcing R (1+L*R) N v
  have hf : Continuous f := continuous_radialInitialForcing R (1+L*R) N hN v
  have hd (r : ℝ) : HasDerivAt A (r*radialAverage f r) r := by
    convert! (hasDerivAt_radialVolterra f hf r).const_add a using 1
    all_goals try with_reducible_and_instances rfl
  have heq : EqOn f (fun t => N t (A t)) (Icc 0 R) := by
    intro r hr
    dsimp only [f,radialInitialForcing]
    rw [radialClamp_eq R r hr]
    rw [show A r=Real.exp ((1+L*R)*r)*v r from
      radialShootingAmplitude_eq R L M hR hL hM N hN hBound hLip a r hr]
  refine ⟨(show Differentiable ℝ A from fun r => (hd r).differentiableAt).continuous,?_,?_,?_,?_⟩
  · simp only [radialShootingAmplitude,radialVolterra_zero,add_zero]
  · simpa only [zero_mul] using hd 0
  · intro r hr
    change a+radialVolterra f r=a+radialVolterra (fun t => N t (A t)) r
    rw [radialVolterra_congr f _ r hr.1 (fun t ht => heq ⟨ht.1,ht.2.trans hr.2⟩)]
  · intro r hr
    have hderiv : deriv A=deriv (radialVolterra f) := by
      funext t
      exact (hd t).deriv.trans (hasDerivAt_radialVolterra f hf t).deriv.symm
    rw [hderiv,radialVolterra_radial_equation f hf r hr.1.ne']
    exact heq ⟨hr.1.le,hr.2.le⟩

theorem continuous_radialShootingAmplitude_endpoint (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖) :
    Continuous (fun a => radialShootingAmplitude R L M hR hL hM N hN hBound hLip a R) := by
  have he : (fun a => radialShootingAmplitude R L M hR hL hM N hN hBound hLip a R)=
      fun a => Real.exp ((1+L*R)*R)*
        radialShootingState R L M hR hL hM N hN hBound hLip a R := by
    funext a
    exact radialShootingAmplitude_eq R L M hR hL hM N hN hBound hLip a R ⟨hR,le_rfl⟩
  rw [he]
  exact continuous_radialShootingEndpoint R L M hR hL hM N hN hBound hLip

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingBarrier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant barriers for the radial shooting family, proved along Picard iterates. -/

open Set Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem radialVolterra_nonneg (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, 0 ≤ f t) : 0 ≤ radialVolterra f r := by
  simpa only [radialVolterra,radialDirichletKernel] using
    radialDirichletKernel_nonneg r 0 f le_rfl hr hf

theorem radialVolterra_nonpos (f : ℝ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 r, f t ≤ 0) : radialVolterra f r ≤ 0 := by
  have h := radialVolterra_nonneg (-f) r hr (fun t ht => neg_nonneg.2 (hf t ht))
  simpa only [radialVolterra,radialAverage,Pi.neg_apply,neg_mul,mul_neg,
    intervalIntegral.integral_neg,neg_nonneg] using h

theorem radialInitialPicard_unweight (R η a : ℝ) (N : ℝ → ℝ → ℝ)
    (v : ℝ →ᵇ ℝ) (r : ℝ) (hr : r ∈ Icc 0 R) :
    Real.exp (η*r)*radialInitialPicard R η a N v r=
      a+radialVolterra (radialInitialForcing R η N v) r := by
  simp only [radialInitialPicard,radialClamp_eq R r hr]
  rw [← mul_assoc,← Real.exp_add]
  ring_nf
  simp only [Real.exp_zero,one_mul]

noncomputable def radialWeightedConstant (R η a : ℝ) (hR : 0 ≤ R) (hη : 0 ≤ η) :
    ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r => Real.exp (-η*radialClamp R r)*a)
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_radialClamp R))).mul
      continuous_const) ‖a‖ (by
      intro r
      have hr := (radialClamp_mem R r hR).1
      have he : Real.exp (-η*radialClamp R r) ≤ 1 := by
        rw [← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        nlinarith
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) he)

theorem radialWeightedConstant_unweight (R η a : ℝ) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (r : ℝ) (hr : r ∈ Icc 0 R) :
    Real.exp (η*r)*radialWeightedConstant R η a hR hη r=a := by
  change Real.exp (η*r)*(Real.exp (-η*radialClamp R r)*a)=a
  rw [radialClamp_eq R r hr,← mul_assoc,← Real.exp_add]
  ring_nf
  simp only [Real.exp_zero,one_mul]

theorem radialShooting_lower_start (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a : ℝ) (ha : ∀ t ∈ Icc 0 R, ∀ x ≤ a, N t x ≤ 0) :
    ∀ r ∈ Icc 0 R, radialShootingAmplitude R L M hR hL hM N hN hBound hLip a r ≤ a := by
  let η := 1+L*R
  have hη : 0 ≤ η := by dsimp only [η] <;> positivity
  let P := boundedRadialInitialPicard R η a M hR hη hM N hN hBound
  let b := radialWeightedConstant R η a hR hη
  have hP : ContractingWith ⟨1/12, by norm_num⟩ P :=
    radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip
  have hi : ∀ n : ℕ, ∀ r ∈ Icc 0 R, Real.exp (η*r)*(P^[n] b) r ≤ a := by
    intro n
    induction n with
    | zero =>
      intro r hr
      exact (radialWeightedConstant_unweight R η a hR hη r hr).le
    | succ n hn =>
      intro r hr
      rw [Function.iterate_succ_apply']
      change Real.exp (η*r)*radialInitialPicard R η a N (P^[n] b) r ≤ a
      rw [radialInitialPicard_unweight R η a N _ r hr]
      have hV := radialVolterra_nonpos (radialInitialForcing R η N (P^[n] b)) r hr.1 (by
        intro t ht
        have htR : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hr.2⟩
        simp only [radialInitialForcing,radialClamp_eq R t htR]
        exact ha t htR _ (hn t htR))
      linarith
  intro r hr
  rw [radialShootingAmplitude_eq R L M hR hL hM N hN hBound hLip a r hr]
  have ht : Tendsto (fun n => (P^[n] b) r) atTop (𝓝 (hP.fixedPoint P r)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const r).continuous.continuousAt.tendsto).comp
      (hP.tendsto_iterate_fixedPoint b)
  exact le_of_tendsto (ht.const_mul (Real.exp (η*r))) (Eventually.of_forall (fun n => hi n r hr))

theorem radialShooting_upper_start (R L M : ℝ) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (N : ℝ → ℝ → ℝ)
    (hN : Continuous (Function.uncurry N))
    (hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M)
    (hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖)
    (a : ℝ) (ha : ∀ t ∈ Icc 0 R, ∀ x, a ≤ x → 0 ≤ N t x) :
    ∀ r ∈ Icc 0 R, a ≤ radialShootingAmplitude R L M hR hL hM N hN hBound hLip a r := by
  let η := 1+L*R
  have hη : 0 ≤ η := by dsimp only [η] <;> positivity
  let P := boundedRadialInitialPicard R η a M hR hη hM N hN hBound
  let b := radialWeightedConstant R η a hR hη
  have hP : ContractingWith ⟨1/12, by norm_num⟩ P :=
    radialInitialPicard_contracting R a L M hR hL hM N hN hBound hLip
  have hi : ∀ n : ℕ, ∀ r ∈ Icc 0 R, a ≤ Real.exp (η*r)*(P^[n] b) r := by
    intro n
    induction n with
    | zero =>
      intro r hr
      exact (radialWeightedConstant_unweight R η a hR hη r hr).ge
    | succ n hn =>
      intro r hr
      rw [Function.iterate_succ_apply']
      change a ≤ Real.exp (η*r)*radialInitialPicard R η a N (P^[n] b) r
      rw [radialInitialPicard_unweight R η a N _ r hr]
      have hV := radialVolterra_nonneg (radialInitialForcing R η N (P^[n] b)) r hr.1 (by
        intro t ht
        have htR : t ∈ Icc 0 R := ⟨ht.1,ht.2.trans hr.2⟩
        simp only [radialInitialForcing,radialClamp_eq R t htR]
        exact ha t htR _ (hn t htR))
      linarith
  intro r hr
  rw [radialShootingAmplitude_eq R L M hR hL hM N hN hBound hLip a r hr]
  have ht : Tendsto (fun n => (P^[n] b) r) atTop (𝓝 (hP.fixedPoint P r)) :=
    ((BoundedContinuousFunction.lipschitz_eval_const r).continuous.continuousAt.tendsto).comp
      (hP.tendsto_iterate_fixedPoint b)
  exact ge_of_tendsto (ht.const_mul (Real.exp (η*r))) (Eventually.of_forall (fun n => hi n r hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarDirichlet
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive scalar inner profiles obtained by radial shooting and the minimum principle. -/

open Set
namespace DefocusingNLS

theorem exists_radial_scalar_dirichlet_regular (p : ℕ) (R lo hi C : ℝ) (hR : 0 < R)
    (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ 1) (hC : 0 ≤ C)
    (V : ℝ → ℝ) (hV : Continuous V) (hVC : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ C)
    (hLower : ∀ r ∈ Icc 0 R, lo^p ≤ V r*lo)
    (hUpper : ∀ r ∈ Icc 0 R, V r*hi ≤ hi^p) :
    ∃ A : ℝ → ℝ, Differentiable ℝ A ∧
      (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r) ∧
      A R=lo ∧ HasDerivAt A 0 0 ∧
      (∀ r ∈ Icc 0 R, A r ∈ Icc lo hi) ∧
      (∀ r ∈ Ioo 0 R,
        -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r) := by
  let N := radialTruncatedNonlinearity p lo hi V
  let L : ℝ := (p : ℝ)+C
  let M : ℝ := 1+C
  have hL : 0 ≤ L := by dsimp only [L] <;> positivity
  have hM : 0 ≤ M := by dsimp only [M] <;> positivity
  have hN : Continuous (Function.uncurry N) :=
    continuous_radialTruncatedNonlinearity p lo hi V hV
  have hBound : ∀ t ∈ Icc 0 R, ∀ x : ℝ, ‖N t x‖ ≤ M := by
    intro t ht x
    exact radialTruncatedNonlinearity_bound p lo hi C hlo hlohi hhi hC V t (hVC t ht) x
  have hLip : ∀ t ∈ Icc 0 R, ∀ x y : ℝ, ‖N t x-N t y‖ ≤ L*‖x-y‖ := by
    intro t ht x y
    exact radialTruncatedNonlinearity_lipschitz p lo hi C hlo hlohi hhi hC V t (hVC t ht) x y
  have hNeg : ∀ t ∈ Icc 0 R, ∀ x ≤ lo, N t x ≤ 0 := by
    intro t ht x hx
    have hc : radialAmplitudeClamp lo hi x=lo :=
      max_eq_left ((min_le_right hi x).trans hx)
    change (radialAmplitudeClamp lo hi x)^p-V t*radialAmplitudeClamp lo hi x ≤ 0
    rw [hc]
    linarith [hLower t ht]
  have hPos : ∀ t ∈ Icc 0 R, ∀ x, hi ≤ x → 0 ≤ N t x := by
    intro t ht x hx
    have hc : radialAmplitudeClamp lo hi x=hi := by
      simp only [radialAmplitudeClamp,min_eq_left hx,max_eq_right hlohi]
    change 0 ≤ (radialAmplitudeClamp lo hi x)^p-V t*radialAmplitudeClamp lo hi x
    rw [hc]
    linarith [hUpper t ht]
  let F := fun a => radialShootingAmplitude R L M hR.le hL hM N hN hBound hLip a R
  have hFc : Continuous F :=
    continuous_radialShootingAmplitude_endpoint R L M hR.le hL hM N hN hBound hLip
  have hFl : F lo ≤ lo :=
    radialShooting_lower_start R L M hR.le hL hM N hN hBound hLip lo hNeg R ⟨hR.le,le_rfl⟩
  have hFu : lo ≤ F hi := hlohi.trans
    (radialShooting_upper_start R L M hR.le hL hM N hN hBound hLip hi hPos R ⟨hR.le,le_rfl⟩)
  obtain ⟨a,ha,hend⟩ := intermediate_value_Icc hlohi hFc.continuousOn ⟨hFl,hFu⟩
  let A := radialShootingAmplitude R L M hR.le hL hM N hN hBound hLip a
  have hAd : Differentiable ℝ A :=
    differentiable_radialShootingAmplitude R L M hR.le hL hM N hN hBound hLip a
  obtain ⟨_,_,hzero,_,hEq⟩ :=
    radialShootingAmplitude_equation R L M hR.le hL hM N hN hBound hLip a
  have hAR : A R=lo := hend
  have hLow : ∀ r ∈ Icc 0 R, lo ≤ A r :=
    radial_minimum_principle R lo hR A hAd hzero.deriv (hAR.ge) (by
      intro r hr hlt
      rw [hEq r hr]
      exact hNeg r ⟨hr.1.le,hr.2.le⟩ _ hlt.le)
  have hHigh : ∀ r ∈ Icc 0 R, A r ≤ hi := by
    have hD : Differentiable ℝ (fun r => -A r) := hAd.neg
    have hd : deriv (fun r => -A r)=fun r => -deriv A r := by
      ext r
      exact deriv.neg
    have hzeroA : deriv A 0=0 := hzero.deriv
    have hz : deriv (fun r => -A r) 0=0 := by
      rw [hd]
      change -deriv A 0=0
      rw [hzeroA,neg_zero]
    have hB : -hi ≤ -A R := neg_le_neg (hAR.le.trans hlohi)
    have hm := radial_minimum_principle R (-hi) hR (fun r => -A r) hD hz hB (by
      intro r hr hlt
      rw [hd]
      have hdd : deriv (fun t => -deriv A t) r= -deriv (deriv A) r := deriv.neg
      rw [hdd]
      dsimp only
      have h := hPos r ⟨hr.1.le,hr.2.le⟩ (A r) (by linarith)
      rw [← hEq r hr] at h
      linarith)
    intro r hr
    linarith [hm r hr]
  refine ⟨A,hAd,?_,hAR,hzero,fun r hr => ⟨hLow r hr,hHigh r hr⟩,?_⟩
  · intro r hr
    exact differentiableAt_deriv_radialShootingAmplitude R L M hR.le hL hM N hN hBound hLip a r hr.1.ne'
  · intro r hr
    have h := hEq r hr
    change deriv (deriv A) r+11/r*deriv A r=
      (radialAmplitudeClamp lo hi (A r))^p-V r*radialAmplitudeClamp lo hi (A r) at h
    rw [radialAmplitudeClamp_eq lo hi (A r) ⟨hLow r ⟨hr.1.le,hr.2.le⟩,
      hHigh r ⟨hr.1.le,hr.2.le⟩⟩] at h
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarProfile
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The prescribed-potential inner amplitude, with the manuscript's pressure bound. -/

open Set
namespace DefocusingNLS

theorem exists_radial_scalar_profile_regular (p : ℕ) (hp : 2 ≤ p) (R lo : ℝ)
    (hR : 0 < R) (hlo : 0 < lo) (hSmall : lo^(p-1) ≤ (3/10 : ℝ))
    (V : ℝ → ℝ) (hV : Continuous V)
    (hVB : ∀ r ∈ Icc 0 R, V r ∈ Icc (3/10 : ℝ) (1/2)) :
    ∃ A : ℝ → ℝ, Differentiable ℝ A ∧
      (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv A) r) ∧
      A R=lo ∧ HasDerivAt A 0 0 ∧
      (∀ r ∈ Icc 0 R, lo ≤ A r ∧ (A r)^(p-1) ≤ (1/2 : ℝ)) ∧
      (∀ r ∈ Ioo 0 R,
        -deriv (deriv A) r-11/r*deriv A r+(A r)^p=V r*A r) := by
  have hn : p-1 ≠ 0 := by omega
  have ht : (1/2 : ℝ) ∈ Icc ((0 : ℝ)^(p-1)) ((1 : ℝ)^(p-1)) := by
    simp only [zero_pow hn,one_pow,mem_Icc]
    norm_num
  obtain ⟨hi,hhi,hpow⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    (continuous_id.pow (p-1)).continuousOn ht
  change hi^(p-1)=(1/2 : ℝ) at hpow
  have hlohi : lo ≤ hi := by
    by_contra! hlt
    have h := pow_le_pow_left₀ hhi.1 hlt.le (p-1)
    rw [hpow] at h
    linarith
  have hp' : p-1+1=p := by omega
  have hLower : ∀ r ∈ Icc 0 R, lo^p ≤ V r*lo := by
    intro r hr
    rw [← hp',pow_succ]
    exact mul_le_mul_of_nonneg_right (hSmall.trans (hVB r hr).1) hlo.le
  have hUpper : ∀ r ∈ Icc 0 R, V r*hi ≤ hi^p := by
    intro r hr
    rw [← hp',pow_succ,hpow]
    exact mul_le_mul_of_nonneg_right (hVB r hr).2 hhi.1
  have hVC : ∀ r ∈ Icc 0 R, ‖V r‖ ≤ (1/2 : ℝ) := by
    intro r hr
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by norm_num) (hVB r hr).1)]
    exact (hVB r hr).2
  obtain ⟨A,hAd,hD,hAR,hA0,hAI,hEq⟩ := exists_radial_scalar_dirichlet_regular p R lo hi (1/2)
    hR hlo.le hlohi hhi.2 (by norm_num) V hV hVC hLower hUpper
  refine ⟨A,hAd,hD,hAR,hA0,?_,hEq⟩
  intro r hr
  refine ⟨(hAI r hr).1,?_⟩
  exact (pow_le_pow_left₀ (hlo.le.trans (hAI r hr).1) (hAI r hr).2 (p-1)).trans_eq hpow

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar output exists for the actual amplitude-dependent inner potential. -/

open Set
namespace DefocusingNLS

theorem exists_radial_inner_output (p : ℕ) (hp : 2 ≤ p) (R lo c b : ℝ)
    (hR : 0 < R) (hR2 : R^2 ≤ 11) (hlo : (999/1000 : ℝ) ≤ lo)
    (hSmall : lo^(p-1) ≤ (3/10 : ℝ))
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (A : ℝ → ℝ) (hA : Continuous A) (hAI : ∀ r, A r ∈ Icc lo 1) :
    ∃ H : ℝ → ℝ, Differentiable ℝ H ∧
      (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv H) r) ∧
      H R=lo ∧ HasDerivAt H 0 0 ∧
      (∀ r ∈ Icc 0 R, lo ≤ H r ∧ (H r)^(p-1) ≤ (1/2 : ℝ)) ∧
      (∀ r ∈ Ioo 0 R,
        -deriv (deriv H) r-11/r*deriv H r+(H r)^p=
          radialAmplitudePotential c b A r*H r) := by
  have hAP (r : ℝ) : 0 < A r := lt_of_lt_of_le
    (by norm_num : (0 : ℝ) < 999/1000) (hlo.trans (hAI r).1)
  have hρ : Continuous (radialVelocityRatio c A) := by
    exact (continuous_const.mul (continuous_radialAverage (fun t => (A t)^2) (hA.pow 2))).div
      (hA.pow 2) (fun r => pow_ne_zero 2 (hAP r).ne')
  have hPot : Continuous (radialAmplitudePotential c b A) := by
    unfold radialAmplitudePotential
    exact continuous_const.add ((continuous_id.pow 2).div_const 16) |>.sub
      (((continuous_id.pow 2).mul (hρ.pow 2)).div_const 4)
  let V := fun r => radialAmplitudePotential c b A (radialClamp R r)
  have hV : Continuous V := hPot.comp (continuous_radialClamp R)
  have hVB : ∀ r ∈ Icc 0 R, V r ∈ Icc (3/10 : ℝ) (1/2) := by
    intro r hr
    change radialAmplitudePotential c b A (radialClamp R r) ∈ _
    rw [radialClamp_eq R r hr]
    exact radialAmplitudePotential_bounds c b R hc hb hR2 A hA
      (fun s _ => ⟨hlo.trans (hAI s).1,(hAI s).2⟩) r hr
  obtain ⟨H,hH,hD,hHR,hH0,hHI,hEq⟩ := exists_radial_scalar_profile_regular p hp R lo hR
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 999/1000) hlo) hSmall V hV hVB
  refine ⟨H,hH,hD,hHR,hH0,hHI,?_⟩
  intro r hr
  have h := hEq r hr
  change -deriv (deriv H) r-11/r*deriv H r+(H r)^p=
    radialAmplitudePotential c b A (radialClamp R r)*H r at h
  rwa [radialClamp_eq R r ⟨hr.1.le,hr.2.le⟩] at h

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

def RadialInnerOutputSpec (p : ℕ) (R lo c b : ℝ) (A H : ℝ → ℝ) : Prop :=
  Differentiable ℝ H ∧
  (∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv H) r) ∧
  H R=lo ∧ HasDerivAt H 0 0 ∧
  (∀ r ∈ Icc 0 R, H r ∈ Icc lo 1 ∧ (H r)^(p-1) ≤ (1/2 : ℝ)) ∧
  (∀ r ∈ Ioo 0 R, -deriv (deriv H) r-11/r*deriv H r+(H r)^p=
    radialAmplitudePotential c b A r*H r)

theorem exists_radial_inner_output_spec (p : ℕ) (hp : 2 ≤ p) (R lo c b : ℝ)
    (hR : 0 < R) (hR2 : R^2 ≤ 11) (hlo : (999/1000 : ℝ) ≤ lo)
    (hSmall : lo^(p-1) ≤ (3/10 : ℝ))
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (A : ℝ → ℝ) (hA : Continuous A) (hAI : ∀ r, A r ∈ Icc lo 1) :
    ∃ H : ℝ → ℝ, RadialInnerOutputSpec p R lo c b A H := by
  obtain ⟨H,hH,hDH,hHR,hH0,hHI,hHE⟩ := exists_radial_inner_output p hp R lo c b
    hR hR2 hlo hSmall hc hb A hA hAI
  refine ⟨H,hH,hDH,hHR,hH0,?_,hHE⟩
  intro r hr
  have h := hHI r hr
  have h1 : H r ≤ 1 := by
    by_contra! hgt
    have hpow : 1 ≤ (H r)^(p-1) := one_le_pow₀ hgt.le
    linarith
  exact ⟨⟨h.1,h1⟩,h.2⟩

theorem radial_inner_output_contraction (p : ℕ) (hp : 10 ≤ p) (R lo c b m D : ℝ)
    (hR : 1 ≤ R) (hR2 : R^2 ≤ 11) (hlo : 1-(1/10000 : ℝ)^2/5 ≤ lo)
    (hm : (999/1000 : ℝ) ≤ m) (hm1 : m ≤ 1) (hmp : m^(p-1)=(1/5 : ℝ))
    (hc : c ∈ Icc (599/100 : ℝ) 6) (hb : b ∈ Icc (334/1000 : ℝ) (335/1000))
    (hD : 0 ≤ D) (A B H K : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B)
    (hAI : ∀ r ∈ Icc 0 R, A r ∈ Icc (999/1000 : ℝ) 1)
    (hBI : ∀ r ∈ Icc 0 R, B r ∈ Icc (999/1000 : ℝ) 1)
    (hAB : ∀ r ∈ Icc 0 R, |A r-B r| ≤ D)
    (hH : RadialInnerOutputSpec p R lo c b A H)
    (hK : RadialInnerOutputSpec p R lo c b B K) :
    ∀ r ∈ Icc 0 R, |H r-K r| ≤ (10*(10/(p : ℝ)+(8/10000 : ℝ)^2))*D := by
  have hlo0 : 0 ≤ lo := by linarith
  have hHV : ∀ r ∈ Ioo 0 R, radialAmplitudePotential c b A r ∈ Icc (3/10 : ℝ) (1/2) :=
    fun r hr => radialAmplitudePotential_bounds c b R hc hb hR2 A hA hAI r ⟨hr.1.le,hr.2.le⟩
  have hKV : ∀ r ∈ Ioo 0 R, radialAmplitudePotential c b B r ∈ Icc (3/10 : ℝ) (1/2) :=
    fun r hr => radialAmplitudePotential_bounds c b R hc hb hR2 B hB hBI r ⟨hr.1.le,hr.2.le⟩
  have hHN : ∀ r ∈ Icc 0 R, 0 ≤ H r := fun r hr => hlo0.trans (hH.2.2.2.2.1 r hr).1.1
  have hKN : ∀ r ∈ Icc 0 R, 0 ≤ K r := fun r hr => hlo0.trans (hK.2.2.2.2.1 r hr).1.1
  have hHC := radial_scalar_core_lower p (by omega) R m lo hR hR2 hm hm1 hmp hlo
    H (radialAmplitudePotential c b A) hH.1 hH.2.1 hH.2.2.2.1.deriv hH.2.2.1 hHN hHV hH.2.2.2.2.2
  have hKC := radial_scalar_core_lower p (by omega) R m lo hR hR2 hm hm1 hmp hlo
    K (radialAmplitudePotential c b B) hK.1 hK.2.1 hK.2.2.2.1.deriv hK.2.2.1 hKN hKV hK.2.2.2.2.2
  have h := radial_scalar_difference_bound p hp R m (10*D) hR hR2 (by positivity)
    (by linarith) hmp (radialAmplitudePotential c b A) (radialAmplitudePotential c b B)
    H K hH.1 hK.1 hH.2.1 hK.2.1 hH.2.2.2.1.deriv hK.2.2.2.1.deriv
    (hH.2.2.1.trans hK.2.2.1.symm) hHN
    (fun r hr => ⟨hKN r hr,(hK.2.2.2.2.1 r hr).1.2⟩) hHC hKC
    (fun r hr => (hHV r hr).2)
    (fun r hr => radialAmplitudePotential_difference c b R D hc hR2 hD A B hA hB hAI hBI hAB r ⟨hr.1.le,hr.2.le⟩)
    hH.2.2.2.2.2 hK.2.2.2.2.2
  intro r hr
  exact (h r hr).trans_eq (by ring)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerFixedPoint
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radialInnerClampedInput_continuous (P : RadialInnerData) (A : ℝ →ᵇ ℝ) :
    Continuous (radialInnerClampedInput P A) :=
  (radialAmplitudeClamp_lipschitz P.lo 1).continuous.comp A.continuous

theorem radialInnerClampedInput_mem (P : RadialInnerData) (A : ℝ →ᵇ ℝ) (r : ℝ) :
    radialInnerClampedInput P A r ∈ Icc P.lo 1 :=
  radialAmplitudeClamp_mem P.lo 1 (A r) P.hlo1

noncomputable def radialInnerRaw (P : RadialInnerData) (A : ℝ →ᵇ ℝ) : ℝ → ℝ :=
  Classical.choose (exists_radial_inner_output_spec P.p (by have := P.hp; omega)
    P.R P.lo P.c P.b (by linarith [P.hR]) P.hR2 P.lo_lower P.hSmall P.hc P.hb
    (radialInnerClampedInput P A) (radialInnerClampedInput_continuous P A)
    (radialInnerClampedInput_mem P A))

theorem radialInnerRaw_spec (P : RadialInnerData) (A : ℝ →ᵇ ℝ) :
    RadialInnerOutputSpec P.p P.R P.lo P.c P.b (radialInnerClampedInput P A) (radialInnerRaw P A) :=
  Classical.choose_spec (exists_radial_inner_output_spec P.p (by have := P.hp; omega)
    P.R P.lo P.c P.b (by linarith [P.hR]) P.hR2 P.lo_lower P.hSmall P.hc P.hb
    (radialInnerClampedInput P A) (radialInnerClampedInput_continuous P A)
    (radialInnerClampedInput_mem P A))

noncomputable def radialInnerOperator (P : RadialInnerData) (A : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r => radialInnerRaw P A (radialClamp P.R r))
    ((radialInnerRaw_spec P A).1.continuous.comp (continuous_radialClamp P.R)) 1 (by
      intro r
      have hr := radialClamp_mem P.R r (by linarith [P.hR])
      have h := ((radialInnerRaw_spec P A).2.2.2.2.1 _ hr).1
      rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [P.lo_lower,h.1])]
      exact h.2)

theorem radialInnerOperator_contracting (P : RadialInnerData) :
    ContractingWith ⟨1/2,by norm_num⟩ (radialInnerOperator P) := by
  refine ⟨by change (1/2 : ℝ) < 1; norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro A B
  rw [dist_eq_norm,dist_eq_norm]
  change ‖radialInnerOperator P A-radialInnerOperator P B‖ ≤ (1/2 : ℝ)*‖A-B‖
  have hAB : ∀ r ∈ Icc 0 P.R,
      |radialInnerClampedInput P A r-radialInnerClampedInput P B r| ≤ ‖A-B‖ := by
    intro r _
    have h := (radialAmplitudeClamp_lipschitz P.lo 1).dist_le_mul (A r) (B r)
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul] at h
    exact (Real.norm_eq_abs _ ▸ h).trans ((A-B).norm_coe_le_norm r)
  have h := radial_inner_output_contraction P.p (by have := P.hp; omega)
    P.R P.lo P.c P.b P.m ‖A-B‖ P.hR P.hR2 P.hlo P.hm P.hm1 P.hmp P.hc P.hb
    (norm_nonneg _) _ _ _ _ (radialInnerClampedInput_continuous P A)
    (radialInnerClampedInput_continuous P B)
    (fun r _ => ⟨P.lo_lower.trans (radialInnerClampedInput_mem P A r).1,
      (radialInnerClampedInput_mem P A r).2⟩)
    (fun r _ => ⟨P.lo_lower.trans (radialInnerClampedInput_mem P B r).1,
      (radialInnerClampedInput_mem P B r).2⟩) hAB (radialInnerRaw_spec P A) (radialInnerRaw_spec P B)
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro r
  change ‖radialInnerRaw P A (radialClamp P.R r)-radialInnerRaw P B (radialClamp P.R r)‖ ≤ _
  rw [Real.norm_eq_abs]
  exact (h _ (radialClamp_mem P.R r (by linarith [P.hR]))).trans
    (mul_le_mul_of_nonneg_right (radial_inner_contraction_constant P.p P.hp) (norm_nonneg _))

theorem exists_radial_coupled_profile (P : RadialInnerData) :
    ∃ H : ℝ → ℝ, Differentiable ℝ H ∧
      (∀ r ∈ Ioo 0 P.R, DifferentiableAt ℝ (deriv H) r) ∧
      H P.R=P.lo ∧ HasDerivAt H 0 0 ∧
      (∀ r ∈ Icc 0 P.R, H r ∈ Icc P.lo 1 ∧ (H r)^(P.p-1) ≤ (1/2 : ℝ)) ∧
      (∀ r ∈ Ioo 0 P.R,
        -deriv (deriv H) r-11/r*deriv H r+(H r)^P.p=
          radialAmplitudePotential P.c P.b H r*H r) := by
  let A := (radialInnerOperator_contracting P).fixedPoint (radialInnerOperator P)
  let H := radialInnerRaw P A
  have hH := radialInnerRaw_spec P A
  have hFix : radialInnerOperator P A=A := (radialInnerOperator_contracting P).fixedPoint_isFixedPt
  have hAH : EqOn (fun r => A r) H (Icc 0 P.R) := by
    intro r hr
    have h := congrArg (fun f : ℝ →ᵇ ℝ => f r) hFix
    change radialInnerRaw P A (radialClamp P.R r)=A r at h
    rw [radialClamp_eq P.R r hr] at h
    exact h.symm
  have hCH : EqOn (radialInnerClampedInput P A) H (Icc 0 P.R) := by
    intro r hr
    change radialAmplitudeClamp P.lo 1 (A r)=H r
    have hrEq : A r=H r := hAH hr
    rw [hrEq]
    exact radialAmplitudeClamp_eq P.lo 1 (H r) (hH.2.2.2.2.1 r hr).1
  refine ⟨H,hH.1,hH.2.1,hH.2.2.1,hH.2.2.2.1,hH.2.2.2.2.1,?_⟩
  intro r hr
  have he := hH.2.2.2.2.2 r hr
  rw [radialAmplitudePotential_congr P.c P.b P.R (radialInnerClampedInput P A) H hCH r
    ⟨hr.1.le,hr.2.le⟩] at he
  exact he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerCoreLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact core level tends to one; every limit of the actual inner profiles is flat there. -/

open Set Filter Topology
namespace DefocusingNLS

theorem RadialInnerData.coreLevel_eq (P : RadialInnerData) :
    P.m=(1/5 : ℝ)^((P.p-1 : ℕ) : ℝ)⁻¹ := by
  rw [← P.hmp]
  exact (Real.pow_rpow_inv_natCast (by linarith [P.hm]) (by have := P.hp; omega)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarLargePower
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical nonlinear inner family and its continuous complex boundary map. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialInnerShootingThreshold : ℕ := Classical.choose exists_radialInnerShootingData

theorem radialInnerShootingData_exists (n : ℕ) (w : RadialShootingDisk) :
    ∃ P : RadialInnerData, P.p=2*(n+radialInnerShootingThreshold)+1 ∧ P.R=innerBoundaryRadius ∧
      P.lo=‖(radialFreeInnerJet w innerBoundaryRadius).1‖ ∧
      P.c=6-1/((n+radialInnerShootingThreshold : ℕ) : ℝ) ∧ P.b=radialShootingB w :=
  Classical.choose_spec exists_radialInnerShootingData (n+radialInnerShootingThreshold)
    (by unfold radialInnerShootingThreshold; omega) w

noncomputable def radialShootingInnerData (n : ℕ) (w : RadialShootingDisk) : RadialInnerData :=
  Classical.choose (radialInnerShootingData_exists n w)

noncomputable def radialShootingInnerAmplitude (n : ℕ) (w : RadialShootingDisk) : ℝ → ℝ :=
  Classical.choose (exists_radial_coupled_profile (radialShootingInnerData n w))

noncomputable def radialShootingInnerComplex (n : ℕ) (w : RadialShootingDisk) : ℝ → ℂ :=
  radialPolar (radialShootingInnerAmplitude n w)
    (radialPhase (radialShootingInnerData n w).c
      (radialClampedAmplitude innerBoundaryRadius (radialShootingInnerAmplitude n w)))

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

noncomputable def radialPhysicalExterior (ν : ℂ) (Z : ℝ → ℂ × ℂ) (r : ℝ) : ℂ :=
  Complex.exp (ν*(Real.log r : ℂ))*(Z (Real.log r)).1

noncomputable def radialShootingExteriorProfile (n : ℕ) (z : ProfileMatchingBall) : ℝ → ℂ :=
  radialPhysicalExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
    (radialExteriorCanonical (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The selected shooting profile solves the actual stationary equation on the inner ball. -/

open Set
namespace DefocusingNLS

noncomputable def radialShootingA (n : ℕ) : ℝ :=
  1/(2*((n+radialInnerShootingThreshold : ℕ) : ℝ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialProfileSplice
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A globally differentiable, nonvanishing radial profile from actual matched boundary data. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedProfile (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℂ :=
  if r ≤ innerBoundaryRadius then radialShootingInnerComplex n (profileMatchingParameter z) r
  else radialShootingExteriorProfile n z r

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

theorem eval_acceleration (ν : ℂ) (n : ℕ) (f g : ℝ → ℂ) (t : ℝ) :
    eval f g t (acceleration ν n) =
      -(2 * ν + 10 + Complex.I * (Real.exp (2 * t) / 2 : ℝ)) * g t -
        ν * (ν + 10) * f t + oddPowerNonlinearity n (f t) := by
  simp only [acceleration, eval, eval_pow, oddPowerNonlinearity, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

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

theorem radialExterior_position_derivatives_exponential_bound
    (ν : ℂ) (n : ℕ) (Z : ℝ → ℂ × ℂ) (L U M : ℝ) (hM : 0 ≤ M)
    (hZ : ∀ t, L < t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (hb : ∀ t, U ≤ t → ‖Z t‖ ≤ M) (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => (Z s).1) t‖ ≤ B * Real.exp (C * t) := by
  let f : ℝ → ℂ := fun t => (Z t).1
  let g : ℝ → ℂ := fun t => (Z t).2
  have hf : ∀ t, L < t → HasDerivAt f (g t) t := by
    intro t ht
    exact (hZ t ht).fst
  have hg : ∀ t, L < t →
      HasDerivAt g (RadialODEExpr.eval f g t (RadialODEExpr.acceleration ν n)) t := by
    intro t ht
    have hh := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hZ t ht)
    change HasDerivAt g
      (-(2 * ν + 10 + Complex.I * (Real.exp (2 * t) / 2 : ℝ)) * g t -
        ν * (ν + 10) * f t + oddPowerNonlinearity n (f t)) t at hh
    simpa only [RadialODEExpr.eval_acceleration] using hh
  obtain ⟨C, B, hC, hB, hbound⟩ := RadialODEExpr.eval_exponential_bound
    ((RadialODEExpr.differentiate ν n)^[k] RadialODEExpr.position) f g M U hM
    (fun t ht => (norm_fst_le (Z t)).trans (hb t ht))
    (fun t ht => (norm_snd_le (Z t)).trans (hb t ht))
  let T := max U (max 0 (L + 1))
  have hLT : L < T := lt_of_lt_of_le (by linarith : L < L + 1)
    ((le_max_right 0 _).trans (le_max_right U _))
  refine ⟨C, B, T, hC, hB, hLT, ?_⟩
  intro t ht
  rw [RadialODEExpr.iteratedDeriv_position ν n f g L hf hg k t (hLT.trans_le ht)]
  exact hbound t ((le_max_left U _).trans ht)
    (((le_max_left 0 _).trans (le_max_right U _)).trans ht)

theorem HasRadialOutgoingExpansion.derivatives_exponential_bound
    {ν m : ℂ} {n : ℕ} {Z : ℝ → ℂ × ℂ} (h : HasRadialOutgoingExpansion ν n m Z)
    (L : ℝ) (hZ : ∀ t, L < t → HasDerivAt Z (radialExteriorODEField ν n t (Z t)) t)
    (k : ℕ) :
    ∃ C B T : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ L < T ∧ ∀ t, T ≤ t →
      ‖iteratedDeriv k (fun s => (Z s).1) t‖ ≤ B * Real.exp (C * t) := by
  have he : ∀ᶠ t in atTop, ‖Z t‖ < ‖(m, (0 : ℂ))‖ + 1 :=
    h.tendsto.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨U, hU⟩ := eventually_atTop.mp he
  exact radialExterior_position_derivatives_exponential_bound ν n Z L U
    (‖(m, (0 : ℂ))‖ + 1) (by positivity) hZ (fun t ht => (hU t ht).le) k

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialResidual
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Triangular polynomial residuals for the two circular spectral channels. -/

open Polynomial
namespace DefocusingNLS

noncomputable def spectralPolynomialResidual (h ν η : ℂ) (A B U V : ℂ[X]) : ℂ[X] :=
  radialPolynomialEuler (radialPolynomialEuler U)+C (2*ν+10)*radialPolynomialEuler U+
    C (ν*(ν+10)-η)*U-C (h*Complex.I)*U.derivative-A*U-B*V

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

noncomputable def spectralPolynomialResidualPair (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) : ℂ[X] × ℂ[X] :=
  (spectralPolynomialResidual 1 νp η (spectralDiagonalPolynomial m P)
      (spectralCrossPolynomial m P) U.1 U.2,
   spectralPolynomialResidual (-1) νm η
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) U.2 U.1)

noncomputable def spectralOutgoingPolynomial (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (C c.1,C c.2)
  | j+1 =>
    let U := spectralOutgoingPolynomial νp νm η m P c j
    let R := spectralPolynomialResidualPair νp νm η m P U
    (U.1+monomial (j+1) (R.1.coeff j/(Complex.I*(j+1 : ℕ))),
     U.2+monomial (j+1) (R.2.coeff j/(-Complex.I*(j+1 : ℕ))))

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFiniteJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialJordanMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nontrivial classical radial Jordan pair with the actual finite-energy conditions. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

def HasRadialJordanMode (n : ℕ) (z : ProfileMatchingBall) (ell N : ℕ) (lam : ℂ) : Prop :=
  ∃ u : RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam,
    ∃ v w : ℝ → ℂ, ContDiff ℝ 2 v ∧ ContDiff ℝ 2 w ∧
      IsHarmonicRadialSourcePair (radialShootingA n) (radialShootingB (profileMatchingParameter z))
        (n+radialInnerShootingThreshold) (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam
        v w u.first u.second ∧
      IntegrableOn (fun r => r^11*‖iteratedDeriv N v r‖^2) (Ioi 0) ∧
      IntegrableOn (fun r => r^11*‖iteratedDeriv N w r‖^2) (Ioi 0) ∧
      ∃ M : ℝ, 0≤M ∧ ∀ r, ‖(v r,w r)‖≤M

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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

noncomputable def spectralHarmonicDerivative (ell : ℕ) (R : ℝ) :
    SpectralHarmonicEnergy ell R →L[ℝ] SpectralRadialL2 R :=
  ((spectralRadialDerivative R).comp (spectralHarmonicRadialForget ell R)).restrictScalars ℝ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoercivePenalty
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialJet
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial approximate solutions of the full two-channel spectral equation. -/

open Polynomial Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularPolynomialJet (U : ℂ[X] × ℂ[X]) (t : ℝ) : E₄ :=
  ((radialExteriorPolynomialFunction U.1 t,
    radialExteriorPolynomialFunction (radialPolynomialEuler U.1) t),
   (radialExteriorPolynomialFunction U.2 t,
    radialExteriorPolynomialFunction (radialPolynomialEuler U.2) t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMassDivergence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact radial divergence identity for the true mass density and velocity. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMassDensity (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  r^11*‖radialMatchedProfile n z r‖^2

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMassDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonsingular derivative of the radial mass density and its logarithmic form. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMassSlope (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  11*r^10*‖radialMatchedProfile n z r‖^2+
    2*r^11*(star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGreenEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact radial weighted Green identity for the matched profile. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

/-- The mass density times the scalar weighted Laplace operator, in its
nonsingular divergence form. -/
noncomputable def radialMassLaplacian (n : ℕ) (z : ProfileMatchingBall)
    (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(radialMassDensity n z r*deriv (deriv f) r+radialMassSlope n z r*deriv f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformTailDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single large-radius deformation bound for every sufficiently large matched power. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedVelocity (n : ℕ) (z : ProfileMatchingBall) : ℝ → ℝ :=
  radialVelocity (6-2*radialShootingA n) (fun t => ‖radialMatchedProfile n z t‖)

def HasPositiveMatchedDeformation (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : Prop :=
  (1/4 : ℝ) ≤ radialMatchedVelocity n z r/r ∧
    (1/4 : ℝ) ≤ deriv (radialMatchedVelocity n z) r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialScalarForms
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Green form and transport form used by the real spectral system. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialScalarAction (n : ℕ) (z : ProfileMatchingBall)
    (q f : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialMassLaplacian n z f r+radialMassDensity n z r*q r*f r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralTesting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Testing the complexified radial spectral equation in real coordinates. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialSpectralTest (n : ℕ) (z : ProfileMatchingBall)
    (s t : ℝ) (f g : ℝ → ℝ) (r : ℝ) : ℝ :=
  s*f r+t*g r+radialMatchedVelocity n z r*deriv f r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSpectralCoercivity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coercivity of the exact upper-half-plane energy form. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialSpectralPressure (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularDensity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Regular weighted angular coefficients at the radial origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialAngularDensity (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  r^9*‖radialMatchedProfile n z r‖^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularScalar
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a spherical-harmonic eigenvalue to the regular scalar spectral forms. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialAngularScalarAction (n : ℕ) (z : ProfileMatchingBall) (η : ℝ)
    (q f : ℝ → ℝ) (r : ℝ) : ℝ :=
  radialScalarAction n z q f r+η*radialAngularDensity n z r*f r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialAngularUpperExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Upper real-part exclusion in every spherical-harmonic channel of the actual profile. -/

open Set Filter Asymptotics
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

/-- The four real equations with angular eigenvalue η = ℓ(ℓ+10). -/
def HasAngularSpectralSystem (n : ℕ) (z : ProfileMatchingBall) (η σ τ : ℝ)
    (f : Fin 4 → ℝ → ℝ) : Prop := ∀ r, 0 ≤ r →
  radialAngularScalarAction n z η (radialSpectralPressure n z) (f 0) r+radialMassDensity n z r*
    radialSpectralTest n z σ (-τ) (f 2) (f 3) r=0 ∧
  radialAngularScalarAction n z η (radialSpectralPressure n z) (f 1) r+radialMassDensity n z r*
    radialSpectralTest n z σ τ (f 3) (f 2) r=0 ∧
  radialAngularScalarAction n z η (fun _ => 0) (f 2) r-radialMassDensity n z r*
    radialSpectralTest n z σ (-τ) (f 0) (f 1) r=0 ∧
  radialAngularScalarAction n z η (fun _ => 0) (f 3) r-radialMassDensity n z r*
    radialSpectralTest n z σ τ (f 1) (f 0) r=0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRemoteSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationFatou
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCompactContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFamilyContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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


