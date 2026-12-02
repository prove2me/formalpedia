-- Prove2me | Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
-- name    : OAIQ533NLSB004
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:34:57.113156+00:00
-- url     : https://prove2.me/theorems/2ba5b381-50ca-5714-9fe1-8240eda93b32
-- title:
--   Definitions bundle OAIQ533NLSB004 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 420 declarations of OpenAI's Lean: 125 definitions, 2 inductive types or structures, 1 instance and 292 theorems. The definitions and types are `OAI.DefocusingNLS.CutoffStableParameter`, `OAI.DefocusingNLS.ExpandingCompactApproximation`, `OAI.DefocusingNLS.ExteriorCertificate.determinantMargin`, `OAI.DefocusingNLS.ExteriorCertificate.diagonal`, `OAI.DefocusingNLS.ExteriorCertificate.formPolynomial`, `OAI.DefocusingNLS.ExteriorCertificate.hermitian`, `OAI.DefocusingNLS.ExteriorCertificate.imaginaryBound`, `OAI.DefocusingNLS.ExteriorCertificate.imaginaryBoundPolynomial`, `OAI.DefocusingNLS.ExteriorCertificate.lowerOffDiagonal`, `OAI.DefocusingNLS.ExteriorCertificate.negImagCoefficients`, `OAI.DefocusingNLS.ExteriorCertificate.negImagProjection`, `OAI.DefocusingNLS.ExteriorCertificate.polynomialState`, `OAI.DefocusingNLS.ExteriorCertificate.positiveCoefficients`, `OAI.DefocusingNLS.ExteriorCertificate.realBound`, `OAI.DefocusingNLS.ExteriorCertificate.realBoundPolynomial`, `OAI.DefocusingNLS.ExteriorCertificate.realCoefficients`, `OAI.DefocusingNLS.ExteriorCertificate.realProjection`, `OAI.DefocusingNLS.ExteriorCertificate.state`, `OAI.DefocusingNLS.ExteriorCertificate.step`, `OAI.DefocusingNLS.HasContinuousCoordinateStableOrbits`, `OAI.DefocusingNLS.HasContinuousCutoffNonlinearSteps`, `OAI.DefocusingNLS.HasContinuousDiagonalCoordinateData`, `OAI.DefocusingNLS.HasContinuousDiagonalCoordinateOrbits`, `OAI.DefocusingNLS.HasContinuousTorusCoordinateData`, `OAI.DefocusingNLS.HasContractingTorusCoordinateTransfer`, `OAI.DefocusingNLS.HasPhysicalCoordinateStableOrbits`, `OAI.DefocusingNLS.HasPhysicalCutoffOrbit`, `OAI.DefocusingNLS.IsCanonicalHolomorphicColumn`, `OAI.DefocusingNLS.SpectralHarmonicWeight`, `OAI.DefocusingNLS.SpectralPenaltyFamily`, `OAI.DefocusingNLS.boundedRealDiagonal`, `OAI.DefocusingNLS.boundedRealDiagonalVector`, `OAI.DefocusingNLS.circularTailEvaluation`, `OAI.DefocusingNLS.circularUnweight`, `OAI.DefocusingNLS.cutoffProfileCoefficient`, `OAI.DefocusingNLS.cutoffProfileEndpoint`, `OAI.DefocusingNLS.expandingCoordinates`, `OAI.DefocusingNLS.expandingPerturbationReaction`, `OAI.DefocusingNLS.expandingPhysicalInitialEquiv`, `OAI.DefocusingNLS.expandingPointEvaluation` and 87 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_BoundaryCertificateSemantics`, `DefocusingNLS_Certificates_BoundaryFormEvaluation`, `DefocusingNLS_Certificates_BoundaryHermitianPolynomial`, `DefocusingNLS_Certificates_ContinuousCoordinateStableOrbit`, `DefocusingNLS_Certificates_ExteriorCertificatePositivity`, `DefocusingNLS_Certificates_ExteriorCertificateRecipe`, `DefocusingNLS_Certificates_ExteriorFormBounds`, `DefocusingNLS_Certificates_ExteriorFormPolynomial`, `DefocusingNLS_Certificates_ExteriorImaginaryDegree`, `DefocusingNLS_Certificates_ExteriorImaginaryProjection`, `DefocusingNLS_Certificates_ExteriorLeadingCoefficient`, `DefocusingNLS_Certificates_ExteriorPolynomial`, `DefocusingNLS_Certificates_ExteriorPolynomialDegree`, `DefocusingNLS_Certificates_ExteriorPolynomialInequalities`, `DefocusingNLS_Certificates_ExteriorPositiveEvaluation`, `DefocusingNLS_Certificates_ExteriorQuotientBounds`, `DefocusingNLS_Certificates_ExteriorQuotientDisk`, `DefocusingNLS_Certificates_ExteriorRealProjection`, `DefocusingNLS_Certificates_FreeExterior`, `DefocusingNLS_Certificates_PolynomialEnclosure`, `DefocusingNLS_Linear_ExpandingBlowupObservation`, `DefocusingNLS_Linear_ExpandingCoefficientCompactness`, `DefocusingNLS_Linear_ExpandingContinuousRealization`, `DefocusingNLS_Linear_ExpandingCoordinateMap`, `DefocusingNLS_Linear_ExpandingEvaluation`, `DefocusingNLS_Linear_ExpandingFiniteSlab`, `DefocusingNLS_Linear_ExpandingGlobalTrajectory`, `DefocusingNLS_Linear_ExpandingInitialData`, `DefocusingNLS_Linear_ExpandingLocalizationBound`, `DefocusingNLS_Linear_ExpandingLocalizationEnergy`, `DefocusingNLS_Linear_ExpandingPerturbationExistence`, `DefocusingNLS_Linear_ExpandingPerturbationReaction`, `DefocusingNLS_Linear_ExpandingPhysicalLocalization`, `DefocusingNLS_Linear_ExpandingProfileOperator`, `DefocusingNLS_Linear_ExpandingProfilePropagator`, `DefocusingNLS_Linear_ExpandingProfileUniformBound`, `DefocusingNLS_Linear_ExpandingScaleTransfer`, `DefocusingNLS_Linear_ExpandingSmoothCutoff`, `DefocusingNLS_Linear_ExpandingSmoothFilter`, `DefocusingNLS_Linear_ExpandingSobolevComparison`, `DefocusingNLS_Linear_ExpandingSobolevEquiv`, `DefocusingNLS_Linear_ExpandingSpacetimeObservation`, `DefocusingNLS_Linear_ExpandingTorus`, `DefocusingNLS_Linear_ExpandingWeightedLocal`, `DefocusingNLS_Linear_HomogeneousCZero`, `DefocusingNLS_Linear_HomogeneousCompactObservation`, `DefocusingNLS_Linear_HomogeneousComplexCoordinates`, `DefocusingNLS_Linear_HomogeneousComplexSemigroup`, `DefocusingNLS_Linear_HomogeneousComplexification`, `DefocusingNLS_Linear_HomogeneousConjugation`, `DefocusingNLS_Linear_HomogeneousConvolutionBound`, `DefocusingNLS_Linear_HomogeneousConvolutionWeights`, `DefocusingNLS_Linear_HomogeneousDilation`, `DefocusingNLS_Linear_HomogeneousDuhamel`, `DefocusingNLS_Linear_HomogeneousDuhamelRestart`, `DefocusingNLS_Linear_HomogeneousDyadicPartition`, `DefocusingNLS_Linear_HomogeneousEnergyComponents`, `DefocusingNLS_Linear_HomogeneousEnergyInterpolation`, `DefocusingNLS_Linear_HomogeneousFourierL1`, `DefocusingNLS_Linear_HomogeneousFourierMeasure`, `DefocusingNLS_Linear_HomogeneousFourierPairing`, `DefocusingNLS_Linear_HomogeneousFreeContinuity`, `DefocusingNLS_Linear_HomogeneousFreeGroup`, `DefocusingNLS_Linear_HomogeneousFreeJointContinuity`, `DefocusingNLS_Linear_HomogeneousFreeOperator`, `DefocusingNLS_Linear_HomogeneousFreePhysical`, `DefocusingNLS_Linear_HomogeneousGeneratorPerturbation`, `DefocusingNLS_Linear_HomogeneousInteractionPicture`, `DefocusingNLS_Linear_HomogeneousInverseWeight`, `DefocusingNLS_Linear_HomogeneousL2Product`, `DefocusingNLS_Linear_HomogeneousLinearization`, `DefocusingNLS_Linear_HomogeneousLinearizedBound`, `DefocusingNLS_Linear_HomogeneousLinearizedFlow`, `DefocusingNLS_Linear_HomogeneousLinearizedSemigroup`, `DefocusingNLS_Linear_HomogeneousNonlinearity`, `DefocusingNLS_Linear_HomogeneousOrderedDerivatives`, `DefocusingNLS_Linear_HomogeneousPhysicalDerivative`, `DefocusingNLS_Linear_HomogeneousPhysicalInjective`, `DefocusingNLS_Linear_HomogeneousPhysicalMap`, `DefocusingNLS_Linear_HomogeneousPotentialPicard`, `DefocusingNLS_Linear_HomogeneousRealStableCoordinates`, `DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier`, `DefocusingNLS_Linear_HomogeneousSchwartzConvolution`, `DefocusingNLS_Linear_HomogeneousTopCommutator`, `DefocusingNLS_Linear_HomogeneousTranslation`, `DefocusingNLS_Linear_HomogeneousWeightedDuhamel`, `DefocusingNLS_Linear_HomogeneousWeightedObservation`, `DefocusingNLS_Linear_HomogeneousYConvolution`, `DefocusingNLS_Linear_HomogeneousYLocalization`, `DefocusingNLS_Linear_HomogeneousYNorm`, `DefocusingNLS_Linear_HomogeneousYProduct`, `DefocusingNLS_Linear_HomogeneousYSpace`, `DefocusingNLS_Linear_LocalizationFourierEnergy`, `DefocusingNLS_Linear_LocalizationWeightComparison`, `DefocusingNLS_Linear_SchwartzAnnulusSampling`, `DefocusingNLS_Linear_SchwartzFourierConvolution`, `DefocusingNLS_Linear_SchwartzFrequencyCutoff`, `DefocusingNLS_Linear_SchwartzPeriodization`, `DefocusingNLS_Linear_SchwartzSamplingBound`, `DefocusingNLS_Linear_SchwartzSamplingContinuity`, `DefocusingNLS_Linear_SchwartzSamplingDilation`, `DefocusingNLS_Linear_SchwartzSamplingJetBound`, `DefocusingNLS_Linear_SchwartzSobolevLocalization`, `DefocusingNLS_Linear_SobolevPhase`, `DefocusingNLS_Linear_TorusStableBlocks`, `DefocusingNLS_Nonlinear_ContinuousCutoffStableOrbit`, `DefocusingNLS_Nonlinear_ContinuousTorusCoordinateData`, `DefocusingNLS_Nonlinear_ContinuousTorusCoordinateTransfer`, `DefocusingNLS_Nonlinear_CutoffContinuousLinearization`, `DefocusingNLS_Nonlinear_CutoffCoordinateInverse`, `DefocusingNLS_Nonlinear_CutoffFamilyContinuity`, `DefocusingNLS_Nonlinear_CutoffFourierDefect`, `DefocusingNLS_Nonlinear_CutoffGlobalOrbit`, `DefocusingNLS_Nonlinear_CutoffMovingPath`, `DefocusingNLS_Nonlinear_CutoffProfileEndpoint`, `DefocusingNLS_Nonlinear_CutoffStableTransfer`, `DefocusingNLS_Nonlinear_CutoffStepForcing`, `DefocusingNLS_Nonlinear_DiagonalCoordinateStableOrbit`, `DefocusingNLS_Nonlinear_GaussianEnclosure`, `DefocusingNLS_Nonlinear_PhysicalCoordinateStableOrbit`, `DefocusingNLS_Nonlinear_PhysicalCutoffOrbit`, `DefocusingNLS_Nonlinear_PhysicalStartingData`, `DefocusingNLS_Nonlinear_SampledSchwartzFrame`, `DefocusingNLS_Profile_RadialFreeMatchingWronskian`, `DefocusingNLS_Profile_RadialFreeRiccati`, `DefocusingNLS_Profile_RadialInnerShootingFamily`, `DefocusingNLS_Profile_RadialMatchedMultiplierLimit`, `DefocusingNLS_Profile_RadialMatchingMap`, `DefocusingNLS_Profile_RadianFourierContinuity`, `DefocusingNLS_Profile_RadianFourierDerivatives`, `DefocusingNLS_Profile_RadianFourierLocalization`, `DefocusingNLS_Profile_RadianFourierSeries`, `DefocusingNLS_Spectrum_SpectralCircularTail`, `DefocusingNLS_Spectrum_SpectralCircularUnweight`, `DefocusingNLS_Spectrum_SpectralHarmonicForm`, `DefocusingNLS_Spectrum_SpectralHarmonicObservation`, `DefocusingNLS_Spectrum_SpectralHarmonicPenalty`, `DefocusingNLS_Spectrum_SpectralHolomorphicSingularLimit`, `DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier`, `DefocusingNLS_Spectrum_SpectralPenaltyFamily`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`; the bundles `OAIQ533NLSB000`, `OAIQ533NLSB001` and `OAIQ533NLSB002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB007` and `OAIQ533NLSB008`; the statements `OAI.DefocusingNLS.continuousDiagonalCoordinateOrbits_of_linear`, `OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps`, `OAI.DefocusingNLS.cutoffProfile_coordinate_transfer_of_inverse`, `OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer`, `OAI.DefocusingNLS.physicalCoordinateStableOrbits_open`, `OAI.DefocusingNLS.radialMatchedCanonicalValueDet_joint_tendsto` and `OAI_DefocusingNLS_spectralCaseII_uniform_comparisons`; the proofs of `OAI.DefocusingNLS.closedCountingHalfPlaneZeroCount_eq_open`, `OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps`, `OAI.DefocusingNLS.cutoffProfile_diagonal_coordinate_transfer`, `OAI.DefocusingNLS.exists_spectral_counting_boundary`, `OAI_DefocusingNLS_spectralCaseII_uniform_comparisons` and `OAI_DefocusingNLS_spectralCaseI_comparisons`.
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
import Mathlib.Analysis.Normed.Group.Basic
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
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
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
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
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
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_01.hex_df.Def_OAIQ533NLSB000
import Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianEnclosure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sound Gaussian-integer error balls

The center is a Gaussian integer and the radius is an integer. The product
radius bounds the error arising from both factors.
-/

namespace DefocusingNLS

namespace GaussianEnclosure

theorem magnitude_nonneg (z : GaussianInt) : 0 ≤ magnitude z := add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem norm_center_le_magnitude (z : GaussianInt) : ‖(z : ℂ)‖ ≤ (magnitude z : ℝ) := by
  rw [GaussianInt.toComplex_def]
  apply (norm_add_le _ _).trans
  change ‖((z.re : ℝ) : ℂ)‖ + ‖((z.im : ℝ) : ℂ) * Complex.I‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    magnitude, Int.cast_add, Int.cast_abs]
  exact le_rfl

theorem error_nonneg {a : GaussianEnclosure} {z : ℂ} (h : a.Encloses z) : 0 ≤ a.error := by
  have h' : (0 : ℝ) ≤ a.error := (norm_nonneg _).trans h
  exact_mod_cast h'

theorem add_sound {a b : GaussianEnclosure} {x y : ℂ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (add a b).Encloses (x + y) := by
  change ‖x + y - ((a.center + b.center : GaussianInt) : ℂ)‖ ≤ ((a.error + b.error : ℤ) : ℝ)
  rw [GaussianInt.toComplex_add, Int.cast_add]
  calc
    _ = ‖(x - (a.center : ℂ)) + (y - (b.center : ℂ))‖ := by congr 1; ring
    _ ≤ ‖x - (a.center : ℂ)‖ + ‖y - (b.center : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ha hb

theorem neg_sound {a : GaussianEnclosure} {z : ℂ} (h : a.Encloses z) : (neg a).Encloses (-z) := by
  change ‖-z - ((-a.center : GaussianInt) : ℂ)‖ ≤ (a.error : ℝ)
  rw [GaussianInt.toComplex_neg]
  calc
    _ = ‖-(z - (a.center : ℂ))‖ := by congr 1; ring
    _ = ‖z - (a.center : ℂ)‖ := norm_neg _
    _ ≤ _ := h

theorem conj_sound {a : GaussianEnclosure} {z : ℂ} (h : a.Encloses z) : (conj a).Encloses (star z) := by
  change ‖star z - ((star a.center : GaussianInt) : ℂ)‖ ≤ (a.error : ℝ)
  rw [GaussianInt.toComplex_star]
  change ‖star z - star (a.center : ℂ)‖ ≤ _
  rw [← star_sub, norm_star]
  exact h

theorem mul_sound {a b : GaussianEnclosure} {x y : ℂ} (ha : a.Encloses x) (hb : b.Encloses y) :
    (mul a b).Encloses (x * y) := by
  have hae : (0 : ℝ) ≤ a.error := by exact_mod_cast error_nonneg ha
  have hbe : (0 : ℝ) ≤ b.error := by exact_mod_cast error_nonneg hb
  have ham := norm_center_le_magnitude a.center
  have hbm := norm_center_le_magnitude b.center
  change ‖x * y - ((a.center * b.center : GaussianInt) : ℂ)‖ ≤ _
  rw [GaussianInt.toComplex_mul]
  calc
    _ = ‖(x - (a.center : ℂ)) * (y - (b.center : ℂ)) +
        (x - (a.center : ℂ)) * (b.center : ℂ) +
          (a.center : ℂ) * (y - (b.center : ℂ))‖ := by congr 1; ring
    _ ≤ (‖(x - (a.center : ℂ)) * (y - (b.center : ℂ))‖ +
        ‖(x - (a.center : ℂ)) * (b.center : ℂ)‖) +
          ‖(a.center : ℂ) * (y - (b.center : ℂ))‖ := by
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((a.error : ℝ) * b.error + a.error * (magnitude b.center : ℝ)) +
        (magnitude a.center : ℝ) * b.error := by
      simp only [norm_mul]
      exact add_le_add
        (add_le_add (mul_le_mul ha hb (norm_nonneg _) hae)
          (mul_le_mul ha hbm (norm_nonneg _) hae))
        (mul_le_mul ham hb (norm_nonneg _) (by exact_mod_cast magnitude_nonneg a.center))
    _ = _ := by simp only [mul, Int.cast_add, Int.cast_mul] <;> ring

end GaussianEnclosure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialEnclosure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial semantics for integer coefficient enclosures

Lists are in ascending coefficient order. The recursive semantics keeps all
roundoff radii, including those of coefficients whose centers cancel.
-/

open Polynomial

namespace DefocusingNLS
namespace GaussianEnclosure

theorem zero_sound : zero.Encloses 0 := by simp [Encloses, zero]

theorem zero_encloses_iff (z : ℂ) : zero.Encloses z ↔ z = 0 := by
  simp [Encloses, zero]

theorem addPolynomial_sound {as bs : List GaussianEnclosure} {p q : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) (hq : EnclosesPolynomial bs q) :
    EnclosesPolynomial (addPolynomial as bs) (p + q) := by
  induction as generalizing bs p q with
  | nil =>
    change p = 0 at hp
    subst p
    simpa [addPolynomial] using hq
  | cons a as ih =>
    cases bs with
    | nil =>
      change q = 0 at hq
      subst q
      simpa [addPolynomial] using hp
    | cons b bs =>
      obtain ⟨x, p', hx, hp', rfl⟩ := hp
      obtain ⟨y, q', hy, hq', rfl⟩ := hq
      refine ⟨x + y, p' + q', add_sound hx hy, ih hp' hq', ?_⟩
      simp only [map_add]
      ring

theorem scalePolynomial_sound {a : GaussianEnclosure} {as : List GaussianEnclosure}
    {z : ℂ} {p : Polynomial ℂ} (hz : a.Encloses z) (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (scalePolynomial a as) (C z * p) := by
  induction as generalizing p with
  | nil =>
    change p = 0 at hp
    subst p
    simp [EnclosesPolynomial, scalePolynomial]
  | cons b bs ih =>
    obtain ⟨x, q, hx, hq, rfl⟩ := hp
    refine ⟨z * x, C z * q, mul_sound hz hx, ih hq, ?_⟩
    simp only [map_mul]
    ring

theorem shiftPolynomial_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) : EnclosesPolynomial (zero :: as) (X * p) :=
  ⟨0, p, zero_sound, hp, by simp⟩

theorem mulPolynomial_sound {as bs : List GaussianEnclosure} {p q : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) (hq : EnclosesPolynomial bs q) :
    EnclosesPolynomial (mulPolynomial as bs) (p * q) := by
  induction as generalizing p with
  | nil =>
    change p = 0 at hp
    subst p
    simp [mulPolynomial, EnclosesPolynomial]
  | cons a as ih =>
    obtain ⟨z, p', hz, hp', rfl⟩ := hp
    have h := addPolynomial_sound (scalePolynomial_sound hz hq)
      (shiftPolynomial_sound (ih hp'))
    have he : (C z + X * p') * q = C z * q + X * (p' * q) := by ring
    rw [he]
    exact h

theorem negPolynomial_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) : EnclosesPolynomial (negPolynomial as) (-p) := by
  induction as generalizing p with
  | nil =>
    change p = 0 at hp
    subst p
    simp [EnclosesPolynomial, negPolynomial]
  | cons a as ih =>
    obtain ⟨z, q, hz, hq, rfl⟩ := hp
    refine ⟨-z, -q, neg_sound hz, ih hq, ?_⟩
    simp only [map_neg]
    ring

theorem subPolynomial_sound {as bs : List GaussianEnclosure} {p q : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) (hq : EnclosesPolynomial bs q) :
    EnclosesPolynomial (subPolynomial as bs) (p - q) := by
  simpa only [subPolynomial, sub_eq_add_neg] using addPolynomial_sound hp (negPolynomial_sound hq)

theorem conjPolynomial_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) :
    EnclosesPolynomial (conjPolynomial as) (p.map (starRingEnd ℂ)) := by
  induction as generalizing p with
  | nil =>
    change p = 0 at hp
    subst p
    simp [EnclosesPolynomial, conjPolynomial]
  | cons a as ih =>
    obtain ⟨z, q, hz, hq, rfl⟩ := hp
    exact ⟨star z, q.map (starRingEnd ℂ), conj_sound hz, ih hq, by simp⟩

theorem coefficient_sound {as : List GaussianEnclosure} {p : Polynomial ℂ}
    (hp : EnclosesPolynomial as p) (n : ℕ) :
    (as[n]?.getD zero).Encloses (p.coeff n) := by
  induction as generalizing p n with
  | nil =>
    change p = 0 at hp
    subst p
    simpa using zero_sound
  | cons a as ih =>
    obtain ⟨z, q, hz, hq, rfl⟩ := hp
    cases n with
    | zero => simpa using hz
    | succ n => simpa [coeff_X_mul] using ih hq n

/-- Coefficientwise semantics permits truncation only when the actual discarded
coefficients vanish, regardless of the size of their computed radii. -/
theorem enclosesPolynomial_of_coefficients (as : List GaussianEnclosure) (p : Polynomial ℂ)
    (h : ∀ n, (as[n]?.getD zero).Encloses (p.coeff n)) : EnclosesPolynomial as p := by
  induction as generalizing p with
  | nil =>
    apply Polynomial.ext
    intro n
    exact (zero_encloses_iff _).mp (h n)
  | cons a as ih =>
    refine ⟨p.coeff 0, p.divX, ?_, ?_, ?_⟩
    · simpa using h 0
    · apply ih
      intro n
      simpa only [coeff_divX, List.getElem?_cons_succ] using h (n + 1)
    · exact (add_comm _ _).trans (X_mul_divX_add p) |>.symm

end GaussianEnclosure
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHermitianPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Hermitian polynomial and its reflected boundary sum -/

open Polynomial Matrix

namespace DefocusingNLS

theorem coeff_conjugatePolynomial (p : Polynomial ℂ) (n : ℕ) :
    (conjugatePolynomial p).coeff n = star (p.coeff n) := by
  simp [conjugatePolynomial]

theorem conjugatePolynomial_degree (p : Polynomial ℂ) :
    (conjugatePolynomial p).natDegree ≤ p.natDegree := natDegree_map_le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificateSemantics
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the boundary coefficient recipe -/

open Polynomial

namespace DefocusingNLS.GaussianEnclosure

theorem realPart_pos {a : GaussianEnclosure} {z : ℂ} (ha : a.Encloses z)
    (hpos : a.error < a.center.re) : 0 < z.re := by
  have h := (Complex.abs_re_le_norm (z - (a.center : ℂ))).trans ha
  have hp : (a.error : ℝ) < (a.center.re : ℝ) := by exact_mod_cast hpos
  rw [Complex.sub_re, ← GaussianInt.intCast_re] at h
  have hlow := (abs_le.mp h).1
  linarith

theorem realPart_sound {a : GaussianEnclosure} {z : ℂ} (ha : a.Encloses z) :
    (⟨⟨a.center.re, 0⟩, a.error⟩ : GaussianEnclosure).Encloses (z.re : ℂ) := by
  have h := (Complex.abs_re_le_norm (z - (a.center : ℂ))).trans ha
  rw [Complex.sub_re, ← GaussianInt.intCast_re] at h
  change ‖(z.re : ℂ) - (GaussianInt.toComplex ⟨a.center.re, 0⟩)‖ ≤ _
  have hc : GaussianInt.toComplex ⟨a.center.re, 0⟩ = ((a.center.re : ℝ) : ℂ) := by
    rw [GaussianInt.toComplex_def', Int.cast_zero, zero_mul, add_zero]
    norm_cast
  rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h

end DefocusingNLS.GaussianEnclosure

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryFormEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Evaluation of the certified Hermitian polynomial -/

open Polynomial Matrix

namespace DefocusingNLS

theorem conjugatePolynomial_eval_real (p : Polynomial ℂ) (v : ℝ) :
    (conjugatePolynomial p).eval (v : ℂ) = star (p.eval (v : ℂ)) := by
  simpa [conjugatePolynomial] using
    (Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) (v : ℂ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTorus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform point observation for the expanding-torus norm

Torus coordinates are normalized by the expanding scale. The coefficient norm
is exactly the volume-weighted `Y_L` norm, with no change of Fourier weight.
-/

open Filter Topology

namespace DefocusingNLS

/-- The observation constant is independent of the torus radius. -/
theorem expandingTorusFunction_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    ‖expandingTorusFunction a k L f‖ ≤ expandingEmbeddingBound a k * ‖f‖ := by
  have hs : Summable (fun n => ‖expandingTorusTerm a k L f n‖) := by
    simpa [expandingTorusTerm, norm_smul] using
      summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f
  calc
    _ ≤ ∑' n, ‖expandingTorusTerm a k L f n‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' n, ‖expandingFourierCoefficient a k L f n‖ := by
      simp [expandingTorusTerm, norm_smul]
    _ ≤ _ := tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded observation for the exact expanding-torus model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

noncomputable def expandingPointObservationVector (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (x : SchrodingerTorus) : FourierL2 :=
  ⟨fun n => (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
    conj (torusCharacter n x), by
    apply memℓp_gen
    have hs := (summable_expandingSobolevWeight_inv a k L ha ha1 hk hL).1.mul_left
      (((2 * Real.pi) ^ 12)⁻¹)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_conj,
      torusCharacter_norm_apply, mul_one, expanding_observation_weight_sq a k L hL] using hs⟩

noncomputable def expandingPointEvaluation (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (x : SchrodingerTorus) : FourierL2 →L[ℂ] ℂ :=
  innerSL ℂ (expandingPointObservationVector a k L ha ha1 hk hL x)

theorem hasSum_expandingPointEvaluation (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (x : SchrodingerTorus) (f : FourierL2) :
    HasSum (fun n => expandingFourierCoefficient a k L f n * torusCharacter n x)
      (expandingPointEvaluation a k L ha ha1 hk hL x f) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (expandingPointObservationVector a k L ha ha1 hk hL x) f
  simpa [expandingPointObservationVector, expandingPointEvaluation, expandingFourierCoefficient,
    RCLike.inner_apply', mul_assoc, mul_left_comm, mul_comm] using h

theorem expandingTorusFunction_eq_evaluation (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (x : SchrodingerTorus) (f : FourierL2) :
    expandingTorusFunction a k L f x = expandingPointEvaluation a k L ha ha1 hk hL x f := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  exact (hasSum_expandingPointEvaluation a k L ha ha1 hk hL x f).tsum_eq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem summable_localization_majorant :
    Summable (fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹) := by
  have h := summable_sobolev_variances 0 7 (by norm_num)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  norm_num [Real.rpow_neg]

/-- Every Schwartz localization kernel has a uniform lattice-periodization bound. -/
theorem exists_schwartz_periodization_bound (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset frequencyLattice) (x : EuclideanSpace ℝ (Fin 12)),
      ∑ n ∈ S, ‖K (x - n)‖ ≤ C := by
  classical
  obtain ⟨M, hM, hdecay⟩ := schwartz_decay_fourteen K
  let D : ℝ := 13 ^ (14 : ℕ) * M
  let seq := fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hseq : Summable seq := summable_localization_majorant
  refine ⟨D * ∑' n, seq n, mul_nonneg hD (tsum_nonneg (fun _ => by dsimp [seq] <;> positivity)), ?_⟩
  intro S x
  let b := (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis
  let l : frequencyLattice := ZSpan.floor b x
  let z := ZSpan.fract b x
  have hz : ‖z‖ ≤ 12 := by
    have h := ZSpan.norm_fract_le b x
    simpa [b, OrthonormalBasis.norm_eq_one] using h
  have hx (n : frequencyLattice) : x - (n : EuclideanSpace ℝ (Fin 12)) =
      z - ((n - l : frequencyLattice) : EuclideanSpace ℝ (Fin 12)) := by
    dsimp [z, ZSpan.fract]
    change x - (n : EuclideanSpace ℝ (Fin 12)) = (x - (l : EuclideanSpace ℝ (Fin 12))) -
      ((n : EuclideanSpace ℝ (Fin 12)) - (l : EuclideanSpace ℝ (Fin 12)))
    abel
  have hs : Summable (fun n => seq (n - l)) := (Equiv.subRight l).summable_iff.mpr hseq
  calc
    _ ≤ D * ∑ n ∈ S, seq (n - l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro n _
      rw [hx]
      exact bounded_shift_decay K M hdecay z hz (n - l)
    _ ≤ D * ∑' n, seq (n - l) := mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum S (fun _ _ => by dsimp [seq] <;> positivity)) hD
    _ = _ := by
      congr 1
      exact (Equiv.subRight l).tsum_eq seq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply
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

theorem radianFourierKernel_apply (χ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel χ ξ = radianFourierIntegral χ ξ := by
  change 𝓕 (χ : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [Real.fourier_eq']
  unfold radianFourierIntegral
  apply integral_congr_ae
  filter_upwards [] with y
  rw [real_inner_smul_right]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp

/-- Positive dilation in physical space gives exactly the twelve-dimensional Jacobian. -/
theorem radianFourier_dilation (L : ℝ) (hL : 0 < L) (f : E → ℂ) (ξ : E) :
    radianFourierIntegral (fun y => f (L⁻¹ • y)) ξ =
      (L ^ (12 : ℕ) : ℝ) • radianFourierIntegral f (L • ξ) := by
  let g : E → ℂ := fun x => Complex.exp ((-⟪x, L • ξ⟫ : ℝ) * Complex.I) * f x
  have hg (y : E) : Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * f (L⁻¹ • y) =
      g (L⁻¹ • y) := by
    simp only [g, real_inner_smul_left, real_inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]
  unfold radianFourierIntegral
  simp_rw [hg]
  simpa only [finrank_euclideanSpace_fin] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) g hL.le

theorem radianFourier_modulated_sum (χ : 𝓢(E, ℂ))
    (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) (ξ : E) :
    radianFourierIntegral (fun y => χ y * ∑ n ∈ S,
        v n * Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I)) ξ =
      ∑ n ∈ S, v n * radianFourierIntegral χ (ξ - n) := by
  have hterm (n : frequencyLattice) : Integrable (fun y : E =>
      v n * (Complex.exp ((-⟪y, ξ - n⟫ : ℝ) * Complex.I) * χ y)) := by
    apply Integrable.const_mul
    apply χ.integrable.bdd_mul (c := 1) (by fun_prop)
    filter_upwards [] with y
    exact (Complex.norm_exp_ofReal_mul_I _).le
  unfold radianFourierIntegral
  have heq (y : E) :
      Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) *
        (χ y * ∑ n ∈ S, v n * Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I)) =
      ∑ n ∈ S, v n * (Complex.exp ((-⟪y, ξ - n⟫ : ℝ) * Complex.I) * χ y) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have he : Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I) =
        Complex.exp ((-⟪y, ξ - n⟫ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add, inner_sub_right]
      congr 1
      push_cast
      ring
    calc
      _ = v n * ((Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) *
        Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I)) * χ y) := by ring
      _ = _ := by rw [he]
  simp_rw [heq]
  rw [integral_finsetSum S (fun n _ => hterm n)]
  simp only [integral_const_mul]

/-- The exact finite Fourier cutoff formula, in the manuscript's radian convention. -/
theorem localizedFourierPolynomial_transform (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) (ξ : E) :
    radianFourierIntegral (localizedFourierPolynomial L χ S v) ξ =
      (L ^ (12 : ℕ) : ℝ) • ∑ n ∈ S, v n * radianFourierKernel χ (L • ξ - n) := by
  unfold localizedFourierPolynomial
  rw [radianFourier_dilation L hL (fun y => χ y * ∑ n ∈ S,
    v n * Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I)) ξ, radianFourier_modulated_sum]
  simp only [radianFourierKernel_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierSeries
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical localized Fourier series

Absolute summability gives the actual continuous periodic function on Euclidean
space. Its localized Fourier transform is the limit of the exact finite-cutoff
formula; domination is supplied by the integrable Schwartz cutoff.
-/

open Filter MeasureTheory Topology
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_spatialFourierSeries (v : frequencyLattice → ℂ)
    (hv : Summable (fun n => ‖v n‖)) : Continuous (spatialFourierSeries v) := by
  apply continuous_tsum (u := fun n => ‖v n‖)
  · intro n
    exact continuous_const.mul (continuous_spatialFourierCharacter n)
  · exact hv
  · intro n y
    simp only [norm_mul, spatialFourierCharacter_norm, mul_one, le_refl]

theorem spatialFourierSeries_norm_le (v : frequencyLattice → ℂ)
    (hv : Summable (fun n => ‖v n‖)) (y : E) :
    ‖spatialFourierSeries v y‖ ≤ ∑' n, ‖v n‖ := by
  unfold spatialFourierSeries
  have hn : Summable (fun n => ‖v n * spatialFourierCharacter n y‖) := by
    simpa only [norm_mul, spatialFourierCharacter_norm, mul_one] using hv
  simpa only [norm_mul, spatialFourierCharacter_norm, mul_one] using norm_tsum_le_tsum_norm hn

theorem integrable_localizedFourierSeries (L : ℝ) (hL : 0 < L) (χ : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (hv : Summable (fun n => ‖v n‖)) :
    Integrable (localizedFourierSeries L χ v) := by
  apply (χ.integrable.comp_smul (inv_ne_zero hL.ne')).mul_bdd
    (((continuous_spatialFourierSeries v hv).comp (continuous_const_smul L⁻¹)).aestronglyMeasurable)
  exact Eventually.of_forall (fun y => spatialFourierSeries_norm_le v hv (L⁻¹ • y))

/-- The infinite physical Fourier transform is the limit of the finite cutoff transforms. -/
theorem hasSum_localizedFourierSeries_transform (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (v : frequencyLattice → ℂ)
    (hv : Summable (fun n => ‖v n‖)) (ξ : E) :
    HasSum (fun n => (L ^ (12 : ℕ) : ℝ) •
      (v n * radianFourierKernel χ (L • ξ - n)))
      (radianFourierIntegral (localizedFourierSeries L χ v) ξ) := by
  classical
  let G : frequencyLattice → E → ℂ := fun n y =>
    Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * localizedFourierPolynomial L χ {n} v y
  have hχ : Integrable (fun y : E => χ (L⁻¹ • y)) :=
    χ.integrable.comp_smul (inv_ne_zero hL.ne')
  have hnorm (n : frequencyLattice) (y : E) : ‖G n y‖ = ‖χ (L⁻¹ • y)‖ * ‖v n‖ := by
    simp only [G, localizedFourierPolynomial, Finset.sum_singleton, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, mul_one]
  have hG (n : frequencyLattice) : Integrable (G n) := by
    apply (hχ.norm.mul_const ‖v n‖).mono' (by
      have hc : Continuous (G n) := by
        have hcχ : Continuous χ := χ.continuous
        unfold G localizedFourierPolynomial
        simp only [Finset.sum_singleton]
        fun_prop
      exact hc.aestronglyMeasurable)
    exact Eventually.of_forall (fun y => (hnorm n y).le)
  have hnormI (n : frequencyLattice) : (∫ y, ‖G n y‖) = (∫ y, ‖χ (L⁻¹ • y)‖) * ‖v n‖ := by
    simp_rw [hnorm]
    exact integral_mul_const _ _
  have hGI : Summable (fun n => ∫ y, ‖G n y‖) := by
    simpa only [hnormI] using hv.mul_left (∫ y, ‖χ (L⁻¹ • y)‖)
  have hsum := hasSum_integral_of_summable_integral_norm hG hGI
  have hpoint (y : E) : (∑' n, G n y) =
      Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * localizedFourierSeries L χ v y := by
    simp only [G, localizedFourierPolynomial, Finset.sum_singleton,
      localizedFourierSeries, spatialFourierSeries, spatialFourierCharacter,
      ← tsum_mul_left]
  have hterm (n : frequencyLattice) : (∫ y, G n y) =
      (L ^ (12 : ℕ) : ℝ) • (v n * radianFourierKernel χ (L • ξ - n)) := by
    simpa only [radianFourierIntegral, G, Finset.sum_singleton] using
      localizedFourierPolynomial_transform L hL χ {n} v ξ
  simpa only [hterm, hpoint, radianFourierIntegral] using hsum

theorem tendsto_localizedFourierPolynomial_transform (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (v : frequencyLattice → ℂ)
    (hv : Summable (fun n => ‖v n‖)) (ξ : E) :
    Tendsto (fun S : Finset frequencyLattice =>
      radianFourierIntegral (localizedFourierPolynomial L χ S v) ξ) atTop
      (𝓝 (radianFourierIntegral (localizedFourierSeries L χ v) ξ)) := by
  have h := hasSum_localizedFourierSeries_transform L hL χ v hv ξ
  change Tendsto (fun S : Finset frequencyLattice => ∑ n ∈ S,
    (L ^ (12 : ℕ) : ℝ) • (v n * radianFourierKernel χ (L • ξ - n))) atTop _ at h
  simpa only [localizedFourierPolynomial_transform L hL, Finset.smul_sum] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual torus cutoff in Euclidean coordinates

This identifies the Euclidean Fourier-series localization with χ(y/L)v(y)
for the previously constructed continuous function on the expanding torus.
-/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integrable_expandingPhysicalLocalization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) : Integrable (expandingPhysicalLocalization a k L χ f) := by
  rw [expandingPhysicalLocalization_eq_series a k L ha ha1 hk hL]
  exact integrable_localizedFourierSeries L (by linarith) χ _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationWeightComparison
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem localization_low_weight_le (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) ≤ expandingSobolevWeightSq a k L n := by
  unfold expandingSobolevWeightSq
  exact le_add_of_nonneg_right (by positivity)

/-- The extra high-order Bessel term is uniformly absorbed by the exact Y_L weight. -/
theorem localization_high_weight_le (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    L ^ (12 - 2 * k) * (1 + ‖n‖ ^ 2) ^ k ≤
      2 ^ k * expandingSobolevWeightSq a k L n := by
  have hscale : L ^ (12 - 2 * k) ≤ L ^ (2 * a) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hlow : 1 ≤ (1 + ‖n‖ ^ 2) ^ (6 - a) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖n‖]) (by linarith)
  have hconstant : L ^ (12 - 2 * k) ≤ L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) :=
    hscale.trans (le_mul_of_one_le_right (by positivity) hlow)
  calc
    _ ≤ L ^ (12 - 2 * k) * (2 ^ k * (1 + ‖n‖ ^ (2 * k))) :=
      mul_le_mul_of_nonneg_left (localization_high_bessel_le k ‖n‖ (by linarith) (norm_nonneg n))
        (by positivity)
    _ = 2 ^ k * (L ^ (12 - 2 * k) + L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k)) := by ring
    _ ≤ 2 ^ k * (L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) +
        L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k)) := by gcongr
    _ = _ := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSobolevLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

/-- Uniform finite-sum estimate for the Sobolev-weighted localization kernel. -/
theorem exists_schwartz_sobolev_localization_bound (s : ℝ) (hs : 0 ≤ s)
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset frequencyLattice) (v : frequencyLattice → ℂ),
      Integrable (fun x => (1 + ‖x‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) ∧
        (∫ x, (1 + ‖x‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) ≤
          C * ∑ n ∈ S, (1 + ‖n‖ ^ 2) ^ s * ‖v n‖ ^ 2 := by
  classical
  let W := weightedSchwartzKernel s K
  let P : EuclideanSpace ℝ (Fin 12) → ℂ := fun x => (‖W x‖ : ℂ)
  obtain ⟨C₀, hC₀, hperiod⟩ := exists_schwartz_periodization_bound W
  have hP : Integrable P := W.integrable.norm.ofReal
  have hPn (x : EuclideanSpace ℝ (Fin 12)) : ‖P x‖ = ‖W x‖ := by
    simp only [P, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  let C₁ := C₀ * ∫ x, ‖W x‖
  have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ (integral_nonneg (fun _ => norm_nonneg _))
  let c : ℝ := 2 ^ (s / 2)
  refine ⟨c ^ 2 * C₁, mul_nonneg (sq_nonneg _) hC₁, ?_⟩
  intro S v
  let A : frequencyLattice → ℂ := fun n => ((1 + ‖n‖ ^ 2) ^ (s / 2) * ‖v n‖ : ℝ)
  let F : EuclideanSpace ℝ (Fin 12) → ℝ := fun x =>
    ∑ n ∈ S, (1 + ‖n‖ ^ 2) ^ (s / 2) * ‖v n‖ * ‖W (x - n)‖
  have hF_nonneg (x) : 0 ≤ F x := by
    apply Finset.sum_nonneg
    intro n _
    positivity
  have hF_eq (x) : ‖∑ n ∈ S, A n * P (x - n)‖ = F x := by
    have heq : (∑ n ∈ S, A n * P (x - n)) = (F x : ℂ) := by
      simp only [A, P, F, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF_nonneg x)]
  obtain ⟨hFI, hFB⟩ := mixedFourier_integral_bound S A P hP C₀ hC₀ (by
    intro x
    simpa only [hPn] using hperiod S x)
  simp only [hF_eq] at hFI hFB
  have hpoint (x : EuclideanSpace ℝ (Fin 12)) :
      (1 + ‖x‖ ^ 2) ^ (s / 2) * ‖∑ n ∈ S, v n * K (x - n)‖ ≤ c * F x := by
    calc
      _ ≤ (1 + ‖x‖ ^ 2) ^ (s / 2) * ∑ n ∈ S, ‖v n‖ * ‖K (x - n)‖ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [norm_mul] using norm_sum_le S (fun n => v n * K (x - n))
      _ = ∑ n ∈ S, (1 + ‖x‖ ^ 2) ^ (s / 2) * (‖v n‖ * ‖K (x - n)‖) := by
        rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ S, c * ((1 + ‖n‖ ^ 2) ^ (s / 2) * ‖v n‖ * ‖W (x - n)‖) := by
        apply Finset.sum_le_sum
        intro n _
        calc
          _ ≤ (2 ^ (s / 2) * (1 + ‖n‖ ^ 2) ^ (s / 2) *
              (1 + ‖x - n‖ ^ 2) ^ (s / 2)) * (‖v n‖ * ‖K (x - n)‖) :=
            mul_le_mul_of_nonneg_right (localization_bessel_product s hs x n) (by positivity)
          _ = _ := by
            rw [show ‖W (x - n)‖ = _ from weightedSchwartzKernel_norm s K (x - n)]
            dsimp [c]
            ring
      _ = _ := by rw [← Finset.mul_sum]
  have hsquare (x : EuclideanSpace ℝ (Fin 12)) :
      (1 + ‖x‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2 ≤ c ^ 2 * F x ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤
      (1 + ‖x‖ ^ 2) ^ (s / 2) * ‖∑ n ∈ S, v n * K (x - n)‖) (hpoint x) 2
    simpa only [mul_pow, localization_bessel_square] using h
  have hcont : Continuous (fun x =>
      (1 + ‖x‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) := by
    have hK : Continuous K := K.continuous
    fun_prop
  have hI : Integrable (fun x =>
      (1 + ‖x‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) := by
    apply (hFI.const_mul (c ^ 2)).mono' hcont.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hsquare x
  refine ⟨hI, (integral_mono hI (hFI.const_mul (c ^ 2)) hsquare).trans ?_⟩
  rw [integral_const_mul]
  have hAn (n : frequencyLattice) : ‖A n‖ ^ 2 = (1 + ‖n‖ ^ 2) ^ s * ‖v n‖ ^ 2 := by
    simp only [A, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), mul_pow]
    have hn := localization_bessel_square s (n : EuclideanSpace ℝ (Fin 12))
    change ((1 + ‖n‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖n‖ ^ 2) ^ s at hn
    rw [hn]
  simp only [hPn, hAn] at hFB
  exact (mul_le_mul_of_nonneg_left hFB (sq_nonneg c)).trans_eq (by dsimp [C₁] <;> ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLocalizationEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform two-order localization energy bound

This combines the mixed Fourier estimate with precisely the manuscript's
Y_L weights at s₀ = 6-a and k. It is the finite Fourier energy estimate;
the physical cutoff and Fourier-normalization identification is separate.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem exists_expanding_localization_energy_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (S : Finset frequencyLattice) (v : frequencyLattice → ℂ),
      L ^ (2 * a) * (∫ x, (1 + ‖x‖ ^ 2) ^ (6 - a) *
          ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) +
        L ^ (12 - 2 * k) * (∫ x, (1 + ‖x‖ ^ 2) ^ k *
          ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) ≤
        C * ∑ n ∈ S, expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hlow⟩ := exists_schwartz_sobolev_localization_bound (6 - a) (by linarith) K
  obtain ⟨C₁, hC₁, hhigh⟩ := exists_schwartz_sobolev_localization_bound k (by linarith) K
  refine ⟨C₀ + C₁ * 2 ^ k, by positivity, ?_⟩
  intro L hL S v
  let E : ℝ := ∑ n ∈ S, expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2
  have hlowSum : L ^ (2 * a) * ∑ n ∈ S, (1 + ‖n‖ ^ 2) ^ (6 - a) * ‖v n‖ ^ 2 ≤ E := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (localization_low_weight_le a k L hL n) (sq_nonneg ‖v n‖)
  have hhighSum : L ^ (12 - 2 * k) * ∑ n ∈ S, (1 + ‖n‖ ^ 2) ^ k * ‖v n‖ ^ 2 ≤
      2 ^ k * E := by
    rw [Finset.mul_sum, show 2 ^ k * E =
      ∑ n ∈ S, 2 ^ k * (expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2) by
        dsimp [E]; rw [Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro n _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
      (localization_high_weight_le a k L ha ha1 hk hL n) (sq_nonneg ‖v n‖)
  have hlo := mul_le_mul_of_nonneg_left (hlow S v).2
    (show 0 ≤ L ^ (2 * a) by positivity)
  have hhi := mul_le_mul_of_nonneg_left (hhigh S v).2
    (show 0 ≤ L ^ (12 - 2 * k) by positivity)
  have hlo' := mul_le_mul_of_nonneg_left hlowSum hC₀
  have hhi' := mul_le_mul_of_nonneg_left hhighSum hC₁
  dsimp [E] at *
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationFourierEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem homogeneousKernel_bessel_control (s : ℝ) (hs : 0 ≤ s)
    (K : 𝓢(E, ℂ)) (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) :
    Integrable (fun ξ => ‖ξ‖ ^ (2 * s) * ‖∑ n ∈ S, v n * K (ξ - n)‖ ^ 2) ∧
      (∫ ξ, ‖ξ‖ ^ (2 * s) * ‖∑ n ∈ S, v n * K (ξ - n)‖ ^ 2) ≤
        ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s * ‖∑ n ∈ S, v n * K (ξ - n)‖ ^ 2 := by
  have hweight (ξ : E) : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
    calc
      _ = (‖ξ‖ ^ 2) ^ s := by rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg ξ)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) hs
  obtain ⟨C, hC, hb⟩ := exists_schwartz_sobolev_localization_bound s hs K
  have hBI := (hb S v).1
  have hcont : Continuous (fun ξ : E => ‖ξ‖ ^ (2 * s) *
      ‖∑ n ∈ S, v n * K (ξ - n)‖ ^ 2) := by
    have hK : Continuous K := K.continuous
    have hpow : Continuous (fun ξ : E => ‖ξ‖ ^ (2 * s)) :=
      continuous_norm.rpow_const (fun _ => Or.inr (by positivity))
    fun_prop
  have hI : Integrable (fun ξ : E => ‖ξ‖ ^ (2 * s) *
      ‖∑ n ∈ S, v n * K (ξ - n)‖ ^ 2) := by
    apply hBI.mono' hcont.aestronglyMeasurable
    filter_upwards [] with ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hweight ξ) (sq_nonneg _)
  exact ⟨hI, integral_mono hI hBI (fun ξ => mul_le_mul_of_nonneg_right (hweight ξ) (sq_nonneg _))⟩

/-- Each finite physical cutoff has finite homogeneous Fourier energy. -/
theorem integrable_localizedFourierPolynomial_energy (s L : ℝ) (hs : 0 ≤ s) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) :
    Integrable (fun ξ => ‖ξ‖ ^ (2 * s) *
      ‖radianFourierIntegral (localizedFourierPolynomial L χ S v) ξ‖ ^ 2) := by
  have h := (homogeneousKernel_bessel_control s hs (radianFourierKernel χ) S v).1
  have hc := (h.comp_smul hL.ne').const_mul (L ^ (24 - 2 * s))
  convert hc using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  rw [localizedFourierPolynomial_transform L hL]
  exact homogeneousKernel_density_scale s L hL
    (fun x => ∑ n ∈ S, v n * radianFourierKernel χ (x - n)) ξ

/-- The finite Fourier version of the manuscript's uniform cutoff estimate.
The right side is the exact Y_L coefficient density, before the common (2π)^12 normalization. -/
theorem exists_localizedFourierPolynomial_energy_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (S : Finset frequencyLattice) (v : frequencyLattice → ℂ),
      homogeneousFourierEnergy (6 - a) (localizedFourierPolynomial L χ S v) +
        homogeneousFourierEnergy k (localizedFourierPolynomial L χ S v) ≤
          C * ∑ n ∈ S, expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_expanding_localization_energy_bound a k ha ha1 hk
    (radianFourierKernel χ)
  refine ⟨C, hC, ?_⟩
  intro L hL S v
  have hLp : 0 < L := by linarith
  have henergy (s : ℝ) (hs : 0 ≤ s) :
      homogeneousFourierEnergy s (localizedFourierPolynomial L χ S v) ≤
        L ^ (12 - 2 * s) * ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ s *
          ‖∑ n ∈ S, v n * radianFourierKernel χ (ξ - n)‖ ^ 2 := by
    unfold homogeneousFourierEnergy
    simp_rw [localizedFourierPolynomial_transform L hLp]
    rw [homogeneousKernel_dilation s L hLp
      (fun ξ => ∑ n ∈ S, v n * radianFourierKernel χ (ξ - n))]
    exact mul_le_mul_of_nonneg_left
      (homogeneousKernel_bessel_control s hs (radianFourierKernel χ) S v).2 (by positivity)
  have hlo := henergy (6 - a) (by linarith)
  have hhi := henergy k (by linarith)
  have hexp : 12 - 2 * (6 - a) = 2 * a := by ring
  rw [hexp] at hlo
  exact (add_le_add hlo hhi).trans (hbound L hL S v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLocalizationBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform localization on the actual expanding-torus space

The finite-cutoff estimate passes to the continuous periodic Fourier series.
The coefficient normalization is exactly the Y_L normalization already used
for the expanding flow, and every constant is independent of L ≥ 1.
-/

open Filter MeasureTheory Topology
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_localizedFourierSeries_energy_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (v : frequencyLattice → ℂ),
      Summable (fun n => ‖v n‖) →
      Summable (fun n => expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2) →
      Integrable (fun ξ => ‖ξ‖ ^ (2 * (6 - a)) *
        ‖radianFourierIntegral (localizedFourierSeries L χ v) ξ‖ ^ 2) ∧
      Integrable (fun ξ => ‖ξ‖ ^ (2 * k) *
        ‖radianFourierIntegral (localizedFourierSeries L χ v) ξ‖ ^ 2) ∧
      homogeneousFourierEnergy (6 - a) (localizedFourierSeries L χ v) +
        homogeneousFourierEnergy k (localizedFourierSeries L χ v) ≤
          C * ∑' n, expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2 := by
  obtain ⟨C, hC, hfinite⟩ := exists_localizedFourierPolynomial_energy_bound a k ha ha1 hk χ
  refine ⟨2 * C, by positivity, ?_⟩
  intro L hL v hv hW
  have hLp : 0 < L := by linarith
  let B : ℝ := C * ∑' n, expandingSobolevWeightSq a k L n * ‖v n‖ ^ 2
  have hB : 0 ≤ B := mul_nonneg hC (tsum_nonneg (fun n =>
    mul_nonneg (expandingSobolevWeightSq_pos a k L hL n).le (sq_nonneg _)))
  have hfiniteB (S : Finset frequencyLattice) :
      homogeneousFourierEnergy (6 - a) (localizedFourierPolynomial L χ S v) +
        homogeneousFourierEnergy k (localizedFourierPolynomial L χ S v) ≤ B := by
    exact (hfinite L hL S v).trans (mul_le_mul_of_nonneg_left
      (hW.sum_le_tsum S (fun n _ =>
        mul_nonneg (expandingSobolevWeightSq_pos a k L hL n).le (sq_nonneg _))) hC)
  have horder (s : ℝ) (hs : s = 6 - a ∨ s = k) :
      Integrable (fun ξ => ‖ξ‖ ^ (2 * s) *
        ‖radianFourierIntegral (localizedFourierSeries L χ v) ξ‖ ^ 2) ∧
      homogeneousFourierEnergy s (localizedFourierSeries L χ v) ≤ B := by
    have hsp : 0 ≤ s := by rcases hs with rfl | rfl <;> linarith
    have hb (S : Finset frequencyLattice) :
        homogeneousFourierEnergy s (localizedFourierPolynomial L χ S v) ≤ B := by
      rcases hs with rfl | rfl
      · exact (le_add_of_nonneg_right (integral_nonneg (fun ξ => by positivity))).trans (hfiniteB S)
      · exact (le_add_of_nonneg_left (integral_nonneg (fun ξ => by positivity))).trans (hfiniteB S)
    have hlim (ξ : E) := tendsto_localizedFourierPolynomial_transform L hLp χ v hv ξ
    have hpass := localization_integral_limit
      (fun S ξ => ‖ξ‖ ^ (2 * s) *
        ‖radianFourierIntegral (localizedFourierPolynomial L χ S v) ξ‖ ^ 2)
      (fun ξ => ‖ξ‖ ^ (2 * s) *
        ‖radianFourierIntegral (localizedFourierSeries L χ v) ξ‖ ^ 2)
      B hB (fun S => integrable_localizedFourierPolynomial_energy s L hsp hLp χ S v)
      (fun _ _ => by positivity) (fun _ => by positivity)
      (fun ξ => ((hlim ξ).norm.pow 2).const_mul _) hb
    exact hpass
  have hlow := horder (6 - a) (Or.inl rfl)
  have hhigh := horder k (Or.inr rfl)
  refine ⟨hlow.1, hhigh.1, ?_⟩
  have hlo := hlow.2
  have hhi := hhigh.2
  dsimp [B] at hlo hhi
  nlinarith

theorem expanding_coefficient_localization_energy (a k L : ℝ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    expandingSobolevWeightSq a k L n * ‖expandingFourierCoefficient a k L f n‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖f n‖ ^ 2 := by
  unfold expandingFourierCoefficient
  rw [norm_mul, mul_pow, expanding_observation_weight_sq a k L hL]
  calc
    _ = ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (expandingSobolevWeightSq a k L n * (expandingSobolevWeightSq a k L n)⁻¹) *
          ‖f n‖ ^ 2 := by ring
    _ = _ := by rw [mul_inv_cancel₀ (expandingSobolevWeightSq_pos a k L hL n).ne']; ring

/-- The actual physical cutoff has a uniform two-order homogeneous Fourier bound.
This is the squared version of (lin:J-bound), with fixed Fourier normalization absorbed in C. -/
theorem exists_expandingPhysicalLocalization_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (f : FourierL2),
      Integrable (fun ξ => ‖ξ‖ ^ (2 * (6 - a)) *
        ‖radianFourierIntegral (expandingPhysicalLocalization a k L χ f) ξ‖ ^ 2) ∧
      Integrable (fun ξ => ‖ξ‖ ^ (2 * k) *
        ‖radianFourierIntegral (expandingPhysicalLocalization a k L χ f) ξ‖ ^ 2) ∧
      homogeneousFourierEnergy (6 - a) (expandingPhysicalLocalization a k L χ f) +
        homogeneousFourierEnergy k (expandingPhysicalLocalization a k L χ f) ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_localizedFourierSeries_energy_bound a k ha ha1 hk χ
  refine ⟨C * ((2 * Real.pi) ^ (12 : ℕ))⁻¹, by positivity, ?_⟩
  intro L hL f
  have hs : Summable (fun n : frequencyLattice => ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hW : Summable (fun n => expandingSobolevWeightSq a k L n *
      ‖expandingFourierCoefficient a k L f n‖ ^ 2) := by
    simp only [expanding_coefficient_localization_energy a k L hL]
    exact hs.mul_left _
  have heq : (∑' n, expandingSobolevWeightSq a k L n *
      ‖expandingFourierCoefficient a k L f n‖ ^ 2) =
        ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖f‖ ^ 2 := by
    simp_rw [expanding_coefficient_localization_energy a k L hL]
    rw [tsum_mul_left]
    congr 1
    have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using he.symm
  rw [expandingPhysicalLocalization_eq_series a k L ha ha1 hk hL]
  have h := hbound L hL (expandingFourierCoefficient a k L f)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f) hW
  refine ⟨h.1, h.2.1, ?_⟩
  have hb := h.2.2
  rw [heq] at hb
  simpa only [mul_assoc] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Fourier measure of the manuscript's homogeneous Hilbert space

Its L² norm is exactly the sum of the two homogeneous Sobolev energies,
with the radian Plancherel factor (2π)^(-12). The measure is locally finite
and has temperate growth, which permits the library's Schwartz density theorem.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierWeight_pos (a k : ℝ) (ξ : E) (hξ : ξ ≠ 0) :
    0 < homogeneousFourierWeight a k ξ := by
  unfold homogeneousFourierWeight
  exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _) (by positivity))

theorem homogeneousFourierMeasure_locallyFinite (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    IsLocallyFiniteMeasure (homogeneousFourierMeasure a k) :=
  IsLocallyFiniteMeasure.withDensity_ofReal (continuous_homogeneousFourierWeight a k ha1 hk)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYSpace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous space Y as a completed Fourier Hilbert space

The weighted L² model is complete. The radian Fourier image of Schwartz is
dense and injective, so this is precisely a completion of the Schwartz domain
with the homogeneous norm, rather than an added global L² requirement.
-/

open MeasureTheory
open scoped SchwartzMap FourierTransform ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_surjective : Function.Surjective radianFourierKernel := by
  intro K
  let A : E ≃L[ℝ] E :=
    (Units.mk0 ((2 * Real.pi)⁻¹) (by positivity)) • ContinuousLinearEquiv.refl ℝ E
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm K
  refine ⟨𝓕⁻ ψ, ?_⟩
  ext ξ
  change (𝓕 (𝓕⁻ ψ)) (A ξ) = K ξ
  rw [FourierTransform.fourier_fourierInv_eq]
  change K (A.symm (A ξ)) = K ξ
  rw [A.symm_apply_apply]

/-- The Schwartz Fourier domain is dense in the completed homogeneous space. -/
theorem homogeneousSchwartzEmbedding_dense (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    DenseRange (homogeneousSchwartzEmbedding a k ha ha1 hk) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := homogeneousFourierMeasure a k)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  change DenseRange (fun K : 𝓢(E, ℂ) => K.toLp 2 (homogeneousFourierMeasure a k)) at hd
  exact hd.comp radianFourierKernel_surjective.denseRange (by fun_prop)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYNorm
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact norm in the homogeneous completion

This identifies the weighted Fourier L² norm with the manuscript's two
homogeneous Sobolev energies, including the radian Plancherel constant.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integral_homogeneousFourierMeasure (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (g : E → ℝ)
    (hlow : Integrable (fun ξ => ‖ξ‖ ^ (2 * (6 - a)) * g ξ))
    (hhigh : Integrable (fun ξ => ‖ξ‖ ^ (2 * k) * g ξ)) :
    (∫ ξ, g ξ ∂homogeneousFourierMeasure a k) =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        ((∫ ξ, ‖ξ‖ ^ (2 * (6 - a)) * g ξ) + (∫ ξ, ‖ξ‖ ^ (2 * k) * g ξ)) := by
  unfold homogeneousFourierMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul]
  have heq (ξ : E) : homogeneousFourierWeight a k ξ * g ξ =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (‖ξ‖ ^ (2 * (6 - a)) * g ξ + ‖ξ‖ ^ (2 * k) * g ξ) := by
    unfold homogeneousFourierWeight
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_add hlow hhigh]

theorem integrable_homogeneousSchwartz (s : ℝ) (hs : 0 ≤ s) (χ : 𝓢(E, ℂ)) :
    Integrable (fun ξ => ‖ξ‖ ^ (2 * s) * ‖radianFourierKernel χ ξ‖ ^ 2) := by
  have h := integrable_localizedFourierPolynomial_energy s 1 hs zero_lt_one χ {0} (fun _ => 1)
  have heq : localizedFourierPolynomial 1 χ {0} (fun _ => 1) = (χ : E → ℂ) := by
    funext y
    simp [localizedFourierPolynomial]
  rw [heq] at h
  simpa only [radianFourierKernel_apply] using h

/-- The norm of the dense Schwartz embedding is exactly the norm defining Y. -/
theorem homogeneousSchwartzEmbedding_norm_sq (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    ‖homogeneousSchwartzEmbedding a k ha ha1 hk χ‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (homogeneousFourierEnergy (6 - a) χ + homogeneousFourierEnergy k χ) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  rw [homogeneousSchwartzEmbedding_apply]
  have hn := SchwartzMap.norm_toLp' (f := radianFourierKernel χ)
    (μ := homogeneousFourierMeasure a k) (p := 2) (by norm_num) (by norm_num)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hn' : ‖(radianFourierKernel χ).toLp 2 (homogeneousFourierMeasure a k)‖ =
      Real.sqrt (∫ ξ, ‖radianFourierKernel χ ξ‖ ^ 2 ∂homogeneousFourierMeasure a k) := by
    simpa only [Real.sqrt_eq_rpow, one_div] using hn
  rw [hn', Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
  rw [integral_homogeneousFourierMeasure a k ha1 hk _
    (integrable_homogeneousSchwartz (6 - a) (by linarith) χ)
    (integrable_homogeneousSchwartz k (by linarith) χ)]
  simp only [homogeneousFourierEnergy, radianFourierKernel_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem radianFourierIntegral_eq_fourier (f : E → ℂ) (ξ : E) :
    radianFourierIntegral f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [Real.fourier_eq']
  unfold radianFourierIntegral
  apply integral_congr_ae
  filter_upwards [] with y
  rw [real_inner_smul_right]
  simp only [smul_eq_mul]
  congr 2
  push_cast
  field_simp

theorem continuous_radianFourierIntegral {f : E → ℂ} (hf : Integrable f) :
    Continuous (radianFourierIntegral f) := by
  have hF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  have he : radianFourierIntegral f = (fun ξ => 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) :=
    funext (radianFourierIntegral_eq_fourier f)
  rw [he]
  exact hF.comp (continuous_const_smul ((2 * Real.pi)⁻¹))

theorem radianFourierIntegral_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    radianFourierIntegral (f + g) = radianFourierIntegral f + radianFourierIntegral g := by
  funext ξ
  simp only [radianFourierIntegral, Pi.add_apply, mul_add]
  exact integral_add (integrable_radianFourierIntegrand hf ξ)
    (integrable_radianFourierIntegrand hg ξ)

theorem radianFourierIntegral_smul (c : ℂ) (f : E → ℂ) :
    radianFourierIntegral (c • f) = c • radianFourierIntegral f := by
  funext ξ
  simp only [radianFourierIntegral, Pi.smul_apply, smul_eq_mul]
  have heq (y : E) :
      Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * (c * f y) =
        c * (Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * f y) := by ring
  simp_rw [heq]
  exact integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem memLp_expandingPhysicalLocalization_fourier (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    MemLp (radianFourierIntegral (expandingPhysicalLocalization a k L χ f)) 2
      (homogeneousFourierMeasure a k) := by
  have hc := continuous_radianFourierIntegral
    (integrable_expandingPhysicalLocalization a k L ha ha1 hk hL χ f)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  obtain ⟨C, hC, hb⟩ := exists_expandingPhysicalLocalization_bound a k ha ha1 hk χ
  have h := hb L hL f
  unfold homogeneousFourierMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hi := (h.1.add h.2.1).const_mul (((2 * Real.pi) ^ (12 : ℕ))⁻¹)
  convert hi using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  rw [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k ξ)]
  simp only [smul_eq_mul, homogeneousFourierWeight, Pi.add_apply]
  ring

/-- The Fourier representative of the actual physical localization. -/
noncomputable def homogeneousLocalization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) : HomogeneousY a k :=
  (memLp_expandingPhysicalLocalization_fourier a k L ha ha1 hk hL χ f).toLp
    (radianFourierIntegral (expandingPhysicalLocalization a k L χ f))

theorem homogeneousLocalization_norm_sq (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    ‖homogeneousLocalization a k L ha ha1 hk hL χ f‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (homogeneousFourierEnergy (6 - a) (expandingPhysicalLocalization a k L χ f) +
          homogeneousFourierEnergy k (expandingPhysicalLocalization a k L χ f)) := by
  rw [homogeneousLocalization, norm_toLp_two_sq]
  obtain ⟨C, hC, hb⟩ := exists_expandingPhysicalLocalization_bound a k ha ha1 hk χ
  exact integral_homogeneousFourierMeasure a k ha1 hk _ (hb L hL f).1 (hb L hL f).2.1

theorem expandingPhysicalLocalization_add (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f g : FourierL2) :
    expandingPhysicalLocalization a k L χ (f + g) =
      expandingPhysicalLocalization a k L χ f + expandingPhysicalLocalization a k L χ g := by
  funext y
  simp only [expandingPhysicalLocalization,
    expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_add, mul_add, Pi.add_apply]

theorem expandingPhysicalLocalization_smul (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (c : ℂ) (f : FourierL2) :
    expandingPhysicalLocalization a k L χ (c • f) =
      c • expandingPhysicalLocalization a k L χ f := by
  funext y
  simp only [expandingPhysicalLocalization,
    expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

noncomputable def homogeneousLocalizationLinearMap (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) : FourierL2 →ₗ[ℂ] HomogeneousY a k where
  toFun := homogeneousLocalization a k L ha ha1 hk hL χ
  map_add' f g := by
    have he : radianFourierIntegral (expandingPhysicalLocalization a k L χ (f + g)) =
        radianFourierIntegral (expandingPhysicalLocalization a k L χ f) +
          radianFourierIntegral (expandingPhysicalLocalization a k L χ g) := by
      rw [expandingPhysicalLocalization_add a k L ha ha1 hk hL,
        radianFourierIntegral_add
          (integrable_expandingPhysicalLocalization a k L ha ha1 hk hL χ f)
          (integrable_expandingPhysicalLocalization a k L ha ha1 hk hL χ g)]
    exact (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))).trans
      (MemLp.toLp_add _ _)
  map_smul' c f := by
    have he : radianFourierIntegral (expandingPhysicalLocalization a k L χ (c • f)) =
        c • radianFourierIntegral (expandingPhysicalLocalization a k L χ f) := by
      rw [expandingPhysicalLocalization_smul a k L ha ha1 hk hL,
        radianFourierIntegral_smul]
    exact (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (congrFun he))).trans
      (MemLp.toLp_const_smul _ _)

/-- One constant controls the actual localization operator on every expanding torus. -/
theorem exists_homogeneousLocalization_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalization a k L ha ha1 hk hL χ f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC, hb⟩ := exists_expandingPhysicalLocalization_bound a k ha ha1 hk χ
  refine ⟨Real.sqrt (((2 * Real.pi) ^ (12 : ℕ))⁻¹ * C), Real.sqrt_nonneg _, ?_⟩
  intro L hL f
  have hs := mul_le_mul_of_nonneg_left (hb L hL f).2.2
    (show 0 ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ by positivity)
  rw [← homogeneousLocalization_norm_sq a k L ha ha1 hk hL χ f] at hs
  have hC' : 0 ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * C := by positivity
  have hsq := Real.sq_sqrt hC'
  have hroot := Real.sqrt_nonneg (((2 * Real.pi) ^ (12 : ℕ))⁻¹ * C)
  nlinarith [norm_nonneg (homogeneousLocalization a k L ha ha1 hk hL χ f), norm_nonneg f,
    mul_nonneg hroot (norm_nonneg f)]

noncomputable def homogeneousLocalizationCLM (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) : FourierL2 →L[ℂ] HomogeneousY a k :=
  (homogeneousLocalizationLinearMap a k L ha ha1 hk hL χ).mkContinuous
    (Classical.choose (exists_homogeneousLocalization_bound a k ha ha1 hk χ))
    ((Classical.choose_spec (exists_homogeneousLocalization_bound a k ha ha1 hk χ)).2 L hL)

@[simp] theorem homogeneousLocalizationCLM_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    homogeneousLocalizationCLM a k L ha ha1 hk hL χ f =
      homogeneousLocalization a k L ha ha1 hk hL χ f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCoordinateMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite coordinates of localized torus data -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def expandingCoordinates (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F) (L : {L : ℝ // 1 ≤ L}) : FourierL2 →L[ℝ] F :=
  π.comp ((homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ).restrictScalars ℝ)

@[simp] theorem expandingCoordinates_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F) (L : {L : ℝ // 1 ≤ L}) (f : FourierL2) :
    expandingCoordinates a k ha ha1 hk χ π L f =
      π (homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInverseWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrability of the inverse homogeneous Fourier weight

The low-frequency exponent is strictly below dimension twelve and the
high-frequency exponent is strictly above it. This is the continuous
counterpart of the checked expanding-torus inverse-weight sum.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierWeight_inv_bound (a k : ℝ) (ξ : E) (hξ : ξ ≠ 0)
    (s : ℝ) (hs : s = 6 - a ∨ s = k) :
    (homogeneousFourierWeight a k ξ)⁻¹ ≤
      (2 * Real.pi) ^ (12 : ℕ) * ‖ξ‖ ^ (-(2 * s)) := by
  have hlow : 0 < ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * s) := by
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _)
  have hle : ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * s) ≤
      homogeneousFourierWeight a k ξ := by
    rcases hs with rfl | rfl
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  calc
    _ ≤ (((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * s))⁻¹ := inv_anti₀ hlow hle
    _ = _ := by rw [mul_inv_rev, inv_inv, Real.rpow_neg (norm_nonneg ξ)]; ring

/-- The inverse of the exact Y Fourier weight is integrable over all frequencies. -/
theorem integrable_homogeneousFourierWeight_inv (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Integrable (fun ξ => (homogeneousFourierWeight a k ξ)⁻¹) := by
  have hm : AEStronglyMeasurable (fun ξ => (homogeneousFourierWeight a k ξ)⁻¹) volume :=
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.inv.aestronglyMeasurable
  have hn : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have hsmall : IntegrableOn (fun ξ => (homogeneousFourierWeight a k ξ)⁻¹)
      (Metric.ball (0 : E) 1) := by
    apply integrableOn_ball_of_norm_le_rpow (by norm_num : 1 ≤ Module.finrank ℝ E)
      (α := 2 * (6 - a)) (C := (2 * Real.pi) ^ (12 : ℕ)) (by norm_num <;> linarith)
      ?_ hm
    filter_upwards [ae_restrict_of_ae hn] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (homogeneousFourierWeight_nonneg a k ξ))]
    exact homogeneousFourierWeight_inv_bound a k ξ hξ (6 - a) (Or.inl rfl)
  have hbase : Integrable (fun ξ : E => (1 + ‖ξ‖) ^ (-(2 * k))) := by
    apply integrable_one_add_norm
    norm_num
    linarith
  have hlarge : IntegrableOn (fun ξ => (homogeneousFourierWeight a k ξ)⁻¹)
      (Metric.ball (0 : E) 1)ᶜ := by
    apply ((hbase.const_mul ((2 * Real.pi) ^ (12 : ℕ) * 2 ^ (2 * k))).integrableOn).mono'
      hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ hξ
    have hr : 1 ≤ ‖ξ‖ := by simpa only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hξ
    have hn0 : ξ ≠ 0 := by intro hz; simp only [hz, norm_zero] at hr <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (homogeneousFourierWeight_nonneg a k ξ))]
    calc
      _ ≤ (2 * Real.pi) ^ (12 : ℕ) * ‖ξ‖ ^ (-(2 * k)) :=
        homogeneousFourierWeight_inv_bound a k ξ hn0 k (Or.inr rfl)
      _ ≤ (2 * Real.pi) ^ (12 : ℕ) * (((1 + ‖ξ‖) / 2) ^ (-(2 * k))) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos
            (show 0 < (1 + ‖ξ‖) / 2 by positivity)
            (show (1 + ‖ξ‖) / 2 ≤ ‖ξ‖ by linarith)
            (show -(2 * k) ≤ 0 by linarith)) (by positivity)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
        ring
  have hu := hsmall.union hlarge
  simpa only [Set.union_compl_self, integrableOn_univ] using hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierL1
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier L¹ control by the exact homogeneous norm

Cauchy--Schwarz with the integrable inverse weight gives an actual L¹
Fourier representative for every vector of Y, with no quotient by polynomials.
-/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integrable_and_integral_norm_of_memLp_homogeneous (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) {f : E → ℂ}
    (hf : MemLp f 2 (homogeneousFourierMeasure a k)) :
    Integrable f ∧ (∫ ξ, ‖f ξ‖) ≤
      Real.sqrt (∫ ξ, (homogeneousFourierWeight a k ξ)⁻¹) *
        Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂homogeneousFourierMeasure a k) := by
  have hn : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have hm := (continuous_homogeneousFourierWeight a k ha1 hk).measurable
  have hμ : volume ≪ homogeneousFourierMeasure a k := by
    apply withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable
    filter_upwards [hn] with ξ hξ
    exact (ENNReal.ofReal_pos.mpr (homogeneousFourierWeight_pos a k ξ hξ)).ne'
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable.mono_ac hμ
  have hfsq : Integrable (fun ξ => ‖f ξ‖ ^ 2) (homogeneousFourierMeasure a k) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hweighted : Integrable (fun ξ => homogeneousFourierWeight a k ξ * ‖f ξ‖ ^ 2) := by
    have ht := (integrable_withDensity_iff_integrable_smul'
      hm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hfsq
    simpa only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul] using ht
  let A : E → ℝ := fun ξ => Real.sqrt (homogeneousFourierWeight a k ξ) * ‖f ξ‖
  let B : E → ℝ := fun ξ => (Real.sqrt (homogeneousFourierWeight a k ξ))⁻¹
  have hAmeas : AEStronglyMeasurable A volume := hm.sqrt.aestronglyMeasurable.mul hfm.norm
  have hBmeas : AEStronglyMeasurable B volume := hm.sqrt.inv.aestronglyMeasurable
  have hAsq (ξ : E) : A ξ ^ 2 = homogeneousFourierWeight a k ξ * ‖f ξ‖ ^ 2 := by
    simp only [A, mul_pow, Real.sq_sqrt (homogeneousFourierWeight_nonneg a k ξ)]
  have hBsq (ξ : E) : B ξ ^ 2 = (homogeneousFourierWeight a k ξ)⁻¹ := by
    simp only [B, inv_pow, Real.sq_sqrt (homogeneousFourierWeight_nonneg a k ξ)]
  have hA : MemLp A 2 volume := (memLp_two_iff_integrable_sq hAmeas).mpr (by
    simpa only [hAsq] using hweighted)
  have hB : MemLp B 2 volume := (memLp_two_iff_integrable_sq hBmeas).mpr (by
    simpa only [hBsq] using integrable_homogeneousFourierWeight_inv a k ha ha1 hk)
  have hAB : A * B =ᵐ[volume] fun ξ => ‖f ξ‖ := by
    filter_upwards [hn] with ξ hξ
    have hpos := Real.sqrt_pos.mpr (homogeneousFourierWeight_pos a k ξ hξ)
    dsimp [A, B]
    field_simp
  have hint : Integrable (fun ξ => ‖f ξ‖) := (hA.integrable_mul hB).congr hAB
  refine ⟨(integrable_norm_iff hfm).mp hint, ?_⟩
  have hholder : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have heA : (∫ ξ, A ξ ^ 2) = ∫ ξ, ‖f ξ‖ ^ 2 ∂homogeneousFourierMeasure a k := by
    simp_rw [hAsq]
    unfold homogeneousFourierMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul]
  have heB : (∫ ξ, B ξ ^ 2) = ∫ ξ, (homogeneousFourierWeight a k ξ)⁻¹ := by
    simp_rw [hBsq]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hholder
    (ae_of_all _ (fun ξ => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    (ae_of_all _ (fun ξ => inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (by simpa using hA) (by simpa using hB)
  change (∫ ξ, A ξ * B ξ) ≤ (∫ ξ, A ξ ^ 2) ^ (1 / 2 : ℝ) *
    (∫ ξ, B ξ ^ 2) ^ (1 / 2 : ℝ) at hh
  have heAB : (∫ ξ, A ξ * B ξ) = ∫ ξ, ‖f ξ‖ := integral_congr_ae hAB
  rw [heAB] at hh
  simp only [Real.rpow_two] at hh
  rw [heA, heB, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  simpa only [mul_comm] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCZero
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous functions represented by the homogeneous space

Every Y vector has an integrable Fourier representative. Its inverse Fourier
integral is continuous, vanishes at infinity, and obeys a uniform norm bound.
-/

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def inverseRadianFourier (f : E → ℂ) (y : E) : ℂ :=
  (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) * radianFourierIntegral f (-y)

theorem continuous_inverseRadianFourier {f : E → ℂ} (hf : Integrable f) :
    Continuous (inverseRadianFourier f) :=
  continuous_const.mul ((continuous_radianFourierIntegral hf).comp continuous_neg)

theorem zero_at_infty_inverseRadianFourier (f : E → ℂ) :
    Tendsto (inverseRadianFourier f) (cocompact E) (𝓝 0) := by
  let A : E ≃L[ℝ] E :=
    (Units.mk0 (-(2 * Real.pi)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (by positivity)))) • ContinuousLinearEquiv.refl ℝ E
  have hF : Tendsto (𝓕 f) (cocompact E) (𝓝 0) :=
    tendsto_integral_exp_inner_smul_cocompact f
  have ht := hF.comp A.toHomeomorph.toCocompactMap.cocompact_tendsto'
  change Tendsto (fun y => (𝓕 f) (A y)) (cocompact E) (𝓝 0) at ht
  have he (y : E) : radianFourierIntegral f (-y) = (𝓕 f) (A y) := by
    rw [radianFourierIntegral_eq_fourier]
    simp only [A, ContinuousLinearEquiv.smul_apply, ContinuousLinearEquiv.refl_apply,
      Units.val_mk0, neg_smul, smul_neg]
  have heq : inverseRadianFourier f = fun y =>
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) * (𝓕 f) (A y) := by
    funext y
    exact congrArg (fun z : ℂ => (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) * z) (he y)
  rw [heq]
  simpa only [mul_zero] using ht.const_mul ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ)

theorem inverseRadianFourier_norm_le (f : E → ℂ) (y : E) :
    ‖inverseRadianFourier f y‖ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ∫ ξ, ‖f ξ‖ := by
  rw [inverseRadianFourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold radianFourierIntegral
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext ξ
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

noncomputable def homogeneousPhysicalFunction (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) : C₀(E, ℂ) where
  toFun := inverseRadianFourier f
  continuous_toFun := continuous_inverseRadianFourier
    (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).1
  zero_at_infty' := zero_at_infty_inverseRadianFourier f

@[simp] theorem homogeneousPhysicalFunction_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalFunction a k ha ha1 hk f y = inverseRadianFourier f y := rfl

/-- Whole-space point observation has one finite constant determined by the exact weight. -/
theorem homogeneousPhysicalFunction_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousPhysicalFunction a k ha ha1 hk f‖ ≤
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        Real.sqrt (∫ ξ, (homogeneousFourierWeight a k ξ)⁻¹)) * ‖f‖ := by
  have hn : Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂homogeneousFourierMeasure a k) = ‖f‖ := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have hl1 := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).2
  rw [hn] at hl1
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro y
  exact (inverseRadianFourier_norm_le f y).trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hl1
      (show 0 ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ by positivity))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded linear physical realization of the homogeneous space

Almost-everywhere arithmetic of the Fourier representatives becomes exact
arithmetic of the inverse Fourier functions.
-/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem volume_absolutelyContinuous_homogeneousFourierMeasure (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) : volume ≪ homogeneousFourierMeasure a k := by
  apply withDensity_absolutelyContinuous'
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.ennreal_ofReal.aemeasurable
  have hn : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [hn] with ξ hξ
  exact (ENNReal.ofReal_pos.mpr (homogeneousFourierWeight_pos a k ξ hξ)).ne'

theorem inverseRadianFourier_congr_ae {f g : E → ℂ} (h : f =ᵐ[volume] g) :
    inverseRadianFourier f = inverseRadianFourier g := by
  funext y
  simp only [inverseRadianFourier, radianFourierIntegral_eq_fourier,
    Real.fourier_congr_ae h]

theorem inverseRadianFourier_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    inverseRadianFourier (f + g) = inverseRadianFourier f + inverseRadianFourier g := by
  funext y
  simp only [inverseRadianFourier, radianFourierIntegral_add hf hg, Pi.add_apply, mul_add]

theorem inverseRadianFourier_smul (c : ℂ) (f : E → ℂ) :
    inverseRadianFourier (c • f) = c • inverseRadianFourier f := by
  funext y
  simp only [inverseRadianFourier, radianFourierIntegral_smul, Pi.smul_apply, smul_eq_mul]
  ring

noncomputable def homogeneousPhysicalLinearMap (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : HomogeneousY a k →ₗ[ℂ] C₀(E, ℂ) where
  toFun := homogeneousPhysicalFunction a k ha ha1 hk
  map_add' f g := by
    apply DFunLike.ext
    intro y
    have hfg : ((f + g : HomogeneousY a k) : E → ℂ) =ᵐ[volume]
        (fun ξ => f ξ + g ξ) := (Lp.coeFn_add f g).filter_mono
      (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
    have he := inverseRadianFourier_congr_ae hfg
    change inverseRadianFourier (f + g : HomogeneousY a k) =
      inverseRadianFourier ((f : E → ℂ) + (g : E → ℂ)) at he
    rw [inverseRadianFourier_add
      (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).1
      (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp g)).1] at he
    exact congrFun he y
  map_smul' c f := by
    apply DFunLike.ext
    intro y
    have hcf : ((c • f : HomogeneousY a k) : E → ℂ) =ᵐ[volume]
        (fun ξ => c • f ξ) := (Lp.coeFn_smul c f).filter_mono
      (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
    have he := inverseRadianFourier_congr_ae hcf
    change inverseRadianFourier (c • f : HomogeneousY a k) =
      inverseRadianFourier (c • (f : E → ℂ)) at he
    rw [inverseRadianFourier_smul] at he
    exact congrFun he y

noncomputable def homogeneousPhysicalCLM (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : HomogeneousY a k →L[ℂ] C₀(E, ℂ) :=
  (homogeneousPhysicalLinearMap a k ha ha1 hk).mkContinuous
    (((2 * Real.pi) ^ (12 : ℕ))⁻¹ * Real.sqrt (∫ ξ, (homogeneousFourierWeight a k ξ)⁻¹))
    (homogeneousPhysicalFunction_norm_le a k ha ha1 hk)

@[simp] theorem homogeneousPhysicalCLM_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousPhysicalCLM a k ha ha1 hk f = homogeneousPhysicalFunction a k ha ha1 hk f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeOperator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply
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

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFrequencyEmbedding (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : 𝓢(E, ℂ) →L[ℂ] HomogeneousY a k := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  exact SchwartzMap.toLpCLM ℂ ℂ 2 (homogeneousFourierMeasure a k)

theorem homogeneousFrequencyEmbedding_dense (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    DenseRange (homogeneousFrequencyEmbedding a k ha ha1 hk) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  exact SchwartzMap.denseRange_toLpCLM (F := ℂ) (μ := homogeneousFourierMeasure a k)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)

theorem homogeneousFrequencyEmbedding_norm_sq (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (homogeneousFrequencyEnergy (6 - a) ψ + homogeneousFrequencyEnergy k ψ) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  obtain ⟨χ, hχ⟩ := radianFourierKernel_surjective ψ
  have h := homogeneousSchwartzEmbedding_norm_sq a k ha ha1 hk χ
  simpa only [homogeneousSchwartzEmbedding_apply, hχ, homogeneousFrequencyEmbedding,
    SchwartzMap.toLpCLM_apply, homogeneousFrequencyEnergy, homogeneousFourierEnergy,
    ← radianFourierKernel_apply] using h

theorem homogeneousFrequencyEmbedding_norm_sq_integral (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ ^ 2 =
      ∫ ξ, ‖ψ ξ‖ ^ 2 ∂homogeneousFourierMeasure a k := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have hn := SchwartzMap.norm_toLp' (f := ψ)
    (μ := homogeneousFourierMeasure a k) (p := 2) (by norm_num) (by norm_num)
  have he : ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ =
      Real.sqrt (∫ ξ, ‖ψ ξ‖ ^ 2 ∂homogeneousFourierMeasure a k) := by
    simpa only [homogeneousFrequencyEmbedding, SchwartzMap.toLpCLM_apply,
      ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using hn
  rw [he, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

theorem homogeneousFreeFourier_norm_bound (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFreeFourier a b s ψ)‖ ≤
      homogeneousFreeBound a k s * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  let c := ((2 * Real.pi) ^ (12 : ℕ))⁻¹
  let E₁ := homogeneousFrequencyEnergy (6 - a) ψ
  let E₂ := homogeneousFrequencyEnergy k ψ
  let C := homogeneousFreeBound a k s
  have hC : 0 ≤ C := le_trans (Real.exp_nonneg _) (le_max_left _ _)
  have hE₁ : 0 ≤ E₁ := integral_nonneg (fun _ => by positivity)
  have hE₂ : 0 ≤ E₂ := integral_nonneg (fun _ => by positivity)
  have hc : 0 ≤ c := by positivity
  have h₁ : Real.exp (-a * s) ≤ C ^ 2 := by
    rw [← exp_half_sq]
    exact (sq_le_sq₀ (Real.exp_nonneg _) hC).mpr (le_max_left _ _)
  have h₂ : Real.exp ((6 - 2 * a - k) * s) ≤ C ^ 2 := by
    rw [← exp_half_sq]
    exact (sq_le_sq₀ (Real.exp_nonneg _) hC).mpr (le_max_right _ _)
  have hn := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk ψ
  have hn' := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk
    (homogeneousFreeFourier a b s ψ)
  rw [homogeneousFreeFourier_energy, homogeneousFreeFourier_energy] at hn'
  have he : 6 - 2 * a - (6 - a) = -a := by ring
  rw [he] at hn'
  change ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ ^ 2 = c * (E₁ + E₂) at hn
  change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFreeFourier a b s ψ)‖ ^ 2 =
    c * (Real.exp (-a * s) * E₁ + Real.exp ((6 - 2 * a - k) * s) * E₂) at hn'
  have hs : ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFreeFourier a b s ψ)‖ ^ 2 ≤
      (C * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖) ^ 2 := by
    rw [hn', mul_pow, hn]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right h₁ hE₁) (mul_le_mul_of_nonneg_right h₂ hE₂)) hc |>.trans_eq (by ring)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hs

noncomputable def homogeneousFreeOperator (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  ((homogeneousFrequencyEmbedding a k ha ha1 hk).comp
    (homogeneousFreeFourier a b s)).toLinearMap.extendOfNorm
      (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap

theorem homogeneousFreeOperator_on_Schwartz (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    homogeneousFreeOperator a b k s ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
        homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFreeFourier a b s ψ) :=
  LinearMap.extendOfNorm_eq (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨homogeneousFreeBound a k s, homogeneousFreeFourier_norm_bound a b k s ha ha1 hk⟩ ψ

theorem homogeneousFreeOperator_norm_le (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousFreeOperator a b k s ha ha1 hk f‖ ≤ homogeneousFreeBound a k s * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (homogeneousFreeBound a k s) (homogeneousFreeFourier_norm_bound a b k s ha ha1 hk) f

/-- The exact forward decay in the manuscript's homogeneous norm. -/
theorem homogeneousFreeOperator_forward_bound (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hs : 0 ≤ s) (f : HomogeneousY a k) :
    ‖homogeneousFreeOperator a b k s ha ha1 hk f‖ ≤ Real.exp (-a * s / 2) * ‖f‖ := by
  have he : homogeneousFreeBound a k s = Real.exp (-a * s / 2) := by
    apply max_eq_left
    apply Real.exp_le_exp.mpr
    nlinarith
  simpa only [he] using homogeneousFreeOperator_norm_le a b k s ha ha1 hk f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeGroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Group law for the exact whole-space free evolution -/

open scoped SchwartzMap

namespace DefocusingNLS

@[simp] theorem homogeneousFreeOperator_zero (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousFreeOperator a b k 0 ha ha1 hk f = f := by
  have h := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (homogeneousFreeOperator a b k 0 ha ha1 hk).continuous continuous_id (by
      funext ψ
      simp only [Function.comp_apply, homogeneousFreeOperator_on_Schwartz,
        homogeneousFreeFourier_zero, id_eq])
  exact congr_fun h f

theorem homogeneousFreeOperator_add (a b k s t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousFreeOperator a b k (s + t) ha ha1 hk f =
      homogeneousFreeOperator a b k s ha ha1 hk
        (homogeneousFreeOperator a b k t ha ha1 hk f) := by
  have h := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (homogeneousFreeOperator a b k (s + t) ha ha1 hk).continuous
    ((homogeneousFreeOperator a b k s ha ha1 hk).continuous.comp
      (homogeneousFreeOperator a b k t ha ha1 hk).continuous) (by
      funext ψ
      simp only [Function.comp_apply, homogeneousFreeOperator_on_Schwartz,
        homogeneousFreeFourier_add])
  exact congr_fun h f

@[simp] theorem homogeneousFreeOperator_neg_cancel (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousFreeOperator a b k (-s) ha ha1 hk
      (homogeneousFreeOperator a b k s ha ha1 hk f) = f := by
  rw [← homogeneousFreeOperator_add]
  simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply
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

theorem tendsto_free_Schwartz_at_zero (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    Tendsto (fun s : ℝ => homogeneousFreeOperator a b k s ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) (𝓝 0)
      (𝓝 (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) := by
  let μ := homogeneousFourierMeasure a k
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  let N := μ.integrablePower
  obtain ⟨C, hC0, hC⟩ := schwartz_polynomial_bound ψ N
  let D := 3 * 2 ^ N * C
  have hD : 0 ≤ D := by positivity
  have hnear : ∀ᶠ s : ℝ in 𝓝 0,
      ‖homogeneousFreeAmplitude a b s‖ ≤ 2 ∧ 1 / 2 ≤ Real.exp (s / 2) := by
    have hA : Continuous (fun s => ‖homogeneousFreeAmplitude a b s‖) := by
      unfold homogeneousFreeAmplitude
      fun_prop
    have hR : Continuous (fun s : ℝ => Real.exp (s / 2)) := by fun_prop
    have h1 := hA.continuousAt.eventually (eventually_lt_nhds (by simp :
      ‖homogeneousFreeAmplitude a b 0‖ < 2))
    have h2 := hR.continuousAt.eventually (eventually_gt_nhds (by norm_num :
      (1 / 2 : ℝ) < Real.exp (0 / 2)))
    filter_upwards [h1, h2] with s hs ht
    exact ⟨hs.le, ht.le⟩
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun ξ : E => D ^ 2 * (1 + ‖ξ‖) ^ (-(N : ℝ)))
    (F := fun s ξ => ‖homogeneousFreeFourier a b s ψ ξ - ψ ξ‖ ^ 2)
    (f := fun _ => (0 : ℝ))
    (by filter_upwards [] with s; exact
      (((homogeneousFreeFourier a b s ψ).continuous.sub ψ.continuous).norm.pow 2).aestronglyMeasurable)
    (by
      filter_upwards [hnear] with s hs
      exact ae_of_all μ (fun ξ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact polynomial_bound_square N D hD ξ _
          (free_difference_polynomial_bound a b s ψ N C hC hs.1 hs.2 ξ)))
    ((Measure.integrable_pow_neg_integrablePower μ).const_mul (D ^ 2))
    (ae_of_all μ (fun ξ => by
      have h : Continuous (fun s : ℝ =>
          ‖homogeneousFreeFourier a b s ψ ξ - ψ ξ‖ ^ 2) :=
        ((continuous_homogeneousFreeFourier_coordinate a b ψ ξ).sub
          continuous_const).norm.pow 2
      simpa using (h.continuousAt (x := 0)).tendsto))
  have hsq : Tendsto (fun s : ℝ => ‖homogeneousFreeOperator a b k s ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) -
        homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [homogeneousFreeOperator_on_Schwartz, ← map_sub,
      homogeneousFrequencyEmbedding_norm_sq_integral, sub_apply,
      integral_zero] using hlim
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn

/-- Strong continuity at zero follows from the dense Schwartz core and a local uniform bound. -/
theorem tendsto_homogeneousFreeOperator_at_zero (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    Tendsto (fun s : ℝ => homogeneousFreeOperator a b k s ha ha1 hk f) (𝓝 0) (𝓝 f) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ψ, hψ⟩ := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).exists_dist_lt
    f (by positivity : 0 < ε / 9)
  let g := homogeneousFrequencyEmbedding a k ha ha1 hk ψ
  have hfg : ‖f - g‖ < ε / 9 := by simpa only [dist_eq_norm, g] using hψ
  have hB : ∀ᶠ s : ℝ in 𝓝 0, homogeneousFreeBound a k s < 2 :=
    (continuous_homogeneousFreeBound a k).continuousAt.eventually
      (eventually_lt_nhds (by simp [homogeneousFreeBound]))
  have hg : ∀ᶠ s : ℝ in 𝓝 0,
      dist (homogeneousFreeOperator a b k s ha ha1 hk g) g < ε / 3 :=
    (tendsto_free_Schwartz_at_zero a b k ha ha1 hk ψ).eventually
      (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hB, hg] with s hs ht
  have hsmall : ‖homogeneousFreeOperator a b k s ha ha1 hk (f - g)‖ < 2 * (ε / 9) :=
    (homogeneousFreeOperator_norm_le a b k s ha ha1 hk (f - g)).trans_lt
      (by nlinarith [norm_nonneg (f - g)])
  calc
    _ ≤ dist (homogeneousFreeOperator a b k s ha ha1 hk f)
          (homogeneousFreeOperator a b k s ha ha1 hk g) +
        dist (homogeneousFreeOperator a b k s ha ha1 hk g) g + dist g f := by
      exact (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < 2 * (ε / 9) + ε / 3 + ε / 9 := by
      rw [dist_comm g f]
      simp only [dist_eq_norm, ← map_sub] at *
      linarith
    _ < ε := by linarith

/-- The exact whole-space free group is strongly continuous at every real time. -/
theorem continuous_homogeneousFreeOperator (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    Continuous (fun s : ℝ => homogeneousFreeOperator a b k s ha ha1 hk f) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hs : Tendsto (fun s : ℝ => s - s₀) (𝓝 s₀) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s - s₀) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto s₀
  have ht := (tendsto_homogeneousFreeOperator_at_zero a b k ha ha1 hk f).comp hs
  have h := ((homogeneousFreeOperator a b k s₀ ha ha1 hk).continuous.tendsto f).comp ht
  change Tendsto (fun s : ℝ => homogeneousFreeOperator a b k s ha ha1 hk f)
    (𝓝 s₀) (𝓝 (homogeneousFreeOperator a b k s₀ ha ha1 hk f))
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext s
  change homogeneousFreeOperator a b k s ha ha1 hk f =
    homogeneousFreeOperator a b k s₀ ha ha1 hk
      (homogeneousFreeOperator a b k (s - s₀) ha ha1 hk f)
  rw [← homogeneousFreeOperator_add]
  congr 2
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeJointContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of time and data for the whole-space free group -/

open Filter Topology

namespace DefocusingNLS

/-- Strong continuity and the local uniform bound give joint continuity in time and data. -/
theorem continuous_homogeneousFreeOperator_uncurry (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (fun p : ℝ × HomogeneousY a k =>
      homogeneousFreeOperator a b k p.1 ha ha1 hk p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := homogeneousFreeBound a k p.1 + 1
  have hC : 0 < homogeneousFreeBound a k p.1 :=
    lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
  have hM : 0 < M := by dsimp [M] <;> linarith
  have hu : ∀ᶠ q : ℝ × HomogeneousY a k in 𝓝 p, dist q.2 p.2 < ε / (2 * M) :=
    continuous_snd.continuousAt.eventually
      (Metric.ball_mem_nhds _ (by positivity))
  have hs : ∀ᶠ q : ℝ × HomogeneousY a k in 𝓝 p,
      dist (homogeneousFreeOperator a b k q.1 ha ha1 hk p.2)
        (homogeneousFreeOperator a b k p.1 ha ha1 hk p.2) < ε / 2 :=
    (((continuous_homogeneousFreeOperator a b k ha ha1 hk p.2).comp
      continuous_fst).continuousAt).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hB : ∀ᶠ q : ℝ × HomogeneousY a k in 𝓝 p,
      homogeneousFreeBound a k q.1 < M :=
    (((continuous_homogeneousFreeBound a k).comp continuous_fst).continuousAt).eventually
      (eventually_lt_nhds (by dsimp [M] <;> linarith))
  filter_upwards [hu, hs, hB] with q hqu hqs hqB
  have hd : dist (homogeneousFreeOperator a b k q.1 ha ha1 hk q.2)
      (homogeneousFreeOperator a b k q.1 ha ha1 hk p.2) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    apply (homogeneousFreeOperator_norm_le a b k q.1 ha ha1 hk (q.2 - p.2)).trans_lt
    have hm : M * (ε / (2 * M)) = ε / 2 := by field_simp
    rw [dist_eq_norm] at hqu
    have hh := mul_lt_mul_of_pos_left hqu hM
    rw [hm] at hh
    exact (mul_le_mul_of_nonneg_right hqB.le (norm_nonneg _)).trans_lt hh
  exact (dist_triangle _ _ _).trans_lt (by linarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inhomogeneous evolution on the exact whole-space homogeneous space -/

open MeasureTheory Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

noncomputable def homogeneousDuhamel (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (t : ℝ) (r : ℝ → HomogeneousY a k) : HomogeneousY a k :=
  ∫ τ in (0 : ℝ)..t, homogeneousFreeOperator a b k (t - τ) ha ha1 hk (r τ)

theorem continuousOn_homogeneousDuhamelIntegrand (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (t : ℝ) (r : ℝ → HomogeneousY a k) (hr : ContinuousOn r (Icc 0 t)) :
    ContinuousOn (fun τ => homogeneousFreeOperator a b k (t - τ) ha ha1 hk (r τ))
      (Icc 0 t) :=
  (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).continuousOn.comp
    ((continuous_const.sub continuous_id).continuousOn.prodMk hr) (fun _ _ => mem_univ _)

theorem homogeneousDuhamel_sub (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (t : ℝ) (ht : 0 ≤ t) (r q : ℝ → HomogeneousY a k)
    (hr : ContinuousOn r (Icc 0 t)) (hq : ContinuousOn q (Icc 0 t)) :
    homogeneousDuhamel a b k ha ha1 hk t (fun τ => r τ - q τ) =
      homogeneousDuhamel a b k ha ha1 hk t r - homogeneousDuhamel a b k ha ha1 hk t q := by
  have hir := (continuousOn_homogeneousDuhamelIntegrand a b k ha ha1 hk t r hr).intervalIntegrable_of_Icc (μ := volume)
    ht
  have hiq := (continuousOn_homogeneousDuhamelIntegrand a b k ha ha1 hk t q hq).intervalIntegrable_of_Icc (μ := volume)
    ht
  unfold homogeneousDuhamel
  simp only [map_sub]
  exact intervalIntegral.integral_sub hir hiq

/-- Unit-interval rescaling keeps continuity valid for positive and negative time. -/
theorem homogeneousDuhamel_eq_unitIntegral (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (t : ℝ) (r : ℝ → HomogeneousY a k) :
    homogeneousDuhamel a b k ha ha1 hk t r =
      t • ∫ u in Icc (0 : ℝ) 1,
        homogeneousFreeOperator a b k (t - t * u) ha ha1 hk (r (t * u)) := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1)
    (fun τ => homogeneousFreeOperator a b k (t - τ) ha ha1 hk (r τ)) t
  simpa only [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, homogeneousDuhamel] using h.symm

theorem continuous_homogeneousDuhamel (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    Continuous (fun t => homogeneousDuhamel a b k ha ha1 hk t r) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      homogeneousFreeOperator a b k (p.1 - p.1 * p.2) ha ha1 hk (r (p.1 * p.2))) :=
    (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
      ((continuous_fst.sub (continuous_fst.mul continuous_snd)).prodMk
        (hr.comp (continuous_fst.mul continuous_snd)))
  simp only [homogeneousDuhamel_eq_unitIntegral]
  exact continuous_id.smul (continuous_parametric_integral_of_continuous hc isCompact_Icc)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamelRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact whole-space restart and real linearity of the Duhamel operator -/

open MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem continuous_homogeneousKernel (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    Continuous (fun τ => homogeneousFreeOperator a b k (t - τ) ha ha1 hk (r τ)) :=
  (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
    ((continuous_const.sub continuous_id).prodMk hr)

@[simp] theorem homogeneousDuhamel_zero (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    homogeneousDuhamel a b k ha ha1 hk t (fun _ => 0) = 0 := by
  simp [homogeneousDuhamel]

theorem homogeneousDuhamel_add (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r q : ℝ → HomogeneousY a k) (hr : Continuous r) (hq : Continuous q) :
    homogeneousDuhamel a b k ha ha1 hk t (fun τ => r τ + q τ) =
      homogeneousDuhamel a b k ha ha1 hk t r + homogeneousDuhamel a b k ha ha1 hk t q := by
  simp only [homogeneousDuhamel, map_add]
  exact intervalIntegral.integral_add
    ((continuous_homogeneousKernel a b k t ha ha1 hk r hr).intervalIntegrable 0 t)
    ((continuous_homogeneousKernel a b k t ha ha1 hk q hq).intervalIntegrable 0 t)

theorem homogeneousDuhamel_real_smul (a b k t c : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (r : ℝ → HomogeneousY a k) :
    homogeneousDuhamel a b k ha ha1 hk t (fun τ => c • r τ) =
      c • homogeneousDuhamel a b k ha ha1 hk t r := by
  simp only [homogeneousDuhamel, ContinuousLinearMap.map_smul_of_tower,
    intervalIntegral.integral_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The ordinary Schrödinger multiplier in the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ENNReal ZeroAtInfty

namespace DefocusingNLS

theorem memLp_homogeneousSchrodingerPhase_mul (a k t : ℝ) (f : HomogeneousY a k) :
    MemLp (fun ξ => homogeneousSchrodingerPhase t ξ * f ξ) 2 (homogeneousFourierMeasure a k) := by
  apply (Lp.memLp f).of_le_mul (c := 1)
    ((homogeneousSchrodingerPhase_continuous t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact ae_of_all _ (fun ξ => by
    change ‖homogeneousSchrodingerPhase t ξ * f ξ‖ ≤ 1 * ‖f ξ‖
    simp only [norm_mul, homogeneousSchrodingerPhase_norm, one_mul]
    exact le_rfl)

noncomputable def homogeneousSchrodingerVector (a k t : ℝ) (f : HomogeneousY a k) :
    HomogeneousY a k :=
  (memLp_homogeneousSchrodingerPhase_mul a k t f).toLp
    (fun ξ => homogeneousSchrodingerPhase t ξ * f ξ)

theorem homogeneousSchrodingerVector_ae (a k t : ℝ) (f : HomogeneousY a k) :
    homogeneousSchrodingerVector a k t f =ᵐ[homogeneousFourierMeasure a k]
      (fun ξ => homogeneousSchrodingerPhase t ξ * f ξ) :=
  (memLp_homogeneousSchrodingerPhase_mul a k t f).coeFn_toLp

theorem homogeneousSchrodingerVector_norm (a k t : ℝ) (f : HomogeneousY a k) :
    ‖homogeneousSchrodingerVector a k t f‖ = ‖f‖ := by
  rw [homogeneousSchrodingerVector, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact ae_of_all _ (fun ξ => by
    change ‖homogeneousSchrodingerPhase t ξ * f ξ‖ = ‖f ξ‖
    simp only [norm_mul, homogeneousSchrodingerPhase_norm, one_mul])

noncomputable def homogeneousSchrodingerLinearMap (a k t : ℝ) :
    HomogeneousY a k →ₗ[ℂ] HomogeneousY a k where
  toFun := homogeneousSchrodingerVector a k t
  map_add' f g := by
    apply Lp.ext
    filter_upwards [homogeneousSchrodingerVector_ae a k t (f + g),
      homogeneousSchrodingerVector_ae a k t f, homogeneousSchrodingerVector_ae a k t g,
      Lp.coeFn_add f g, Lp.coeFn_add (homogeneousSchrodingerVector a k t f)
        (homogeneousSchrodingerVector a k t g)] with ξ hfg hf hg hsum hout
    rw [hfg, hsum, hout]
    simp only [Pi.add_apply, hf, hg, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [homogeneousSchrodingerVector_ae a k t (c • f),
      homogeneousSchrodingerVector_ae a k t f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (homogeneousSchrodingerVector a k t f)] with ξ hcf hf hin hout
    change homogeneousSchrodingerVector a k t (c • f) ξ =
      (c • homogeneousSchrodingerVector a k t f : HomogeneousY a k) ξ
    rw [hcf, hin, hout]
    simp only [Pi.smul_apply, smul_eq_mul, hf]
    ring

noncomputable def homogeneousSchrodingerOperator (a k t : ℝ) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  (homogeneousSchrodingerLinearMap a k t).mkContinuous 1
    (fun f => by
      change ‖homogeneousSchrodingerVector a k t f‖ ≤ 1 * ‖f‖
      rw [homogeneousSchrodingerVector_norm, one_mul])

@[simp] theorem homogeneousSchrodingerOperator_norm (a k t : ℝ) (f : HomogeneousY a k) :
    ‖homogeneousSchrodingerOperator a k t f‖ = ‖f‖ := homogeneousSchrodingerVector_norm a k t f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreePhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The whole-space free group has the manuscript's physical-space formula -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousPhysicalCLM_rawSchwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) y =
      inverseRadianFourier ψ y := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have he := (SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k)).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  exact congrFun (inverseRadianFourier_congr_ae he) y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionWeights
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem homogeneous_magnitude_le_bessel (s : ℝ) (hs : 0 ≤ s)
    (ψ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousFourierMagnitude s ψ ξ ≤ ‖weightedSchwartzKernel s ψ ξ‖ := by
  have hw : ‖ξ‖ ^ s ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
    calc
      _ = (‖ξ‖ ^ (2 : ℕ)) ^ (s / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  rw [weightedSchwartzKernel_norm]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

theorem homogeneousFourierMagnitude_integrable (s : ℝ) (hs : 0 ≤ s) (ψ : 𝓢(E, ℂ)) :
    Integrable (homogeneousFourierMagnitude s ψ) := by
  apply (weightedSchwartzKernel s ψ).integrable.norm.mono'
    (homogeneousFourierMagnitude_continuous s hs ψ).aestronglyMeasurable
  exact ae_of_all _ (fun ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (homogeneousFourierMagnitude_nonneg s ψ ξ)]
    exact homogeneous_magnitude_le_bessel s hs ψ ξ)

theorem homogeneousFourierMagnitude_bounded (s : ℝ) (hs : 0 ≤ s) (ψ : 𝓢(E, ℂ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ, homogeneousFourierMagnitude s ψ ξ ≤ K := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (weightedSchwartzKernel s ψ), by positivity, fun ξ => ?_⟩
  exact (homogeneous_magnitude_le_bessel s hs ψ ξ).trans
    (SchwartzMap.norm_le_seminorm ℝ (weightedSchwartzKernel s ψ) ξ)

theorem homogeneousFourierMagnitude_sq_integrable (s : ℝ) (hs : 0 ≤ s)
    (ψ : 𝓢(E, ℂ)) : Integrable (fun ξ => homogeneousFourierMagnitude s ψ ξ ^ 2) := by
  obtain ⟨χ, hχ⟩ := radianFourierKernel_surjective ψ
  have h := integrable_localizedFourierPolynomial_energy s 1 hs zero_lt_one χ {0} (fun _ => 1)
  have heq : localizedFourierPolynomial 1 χ {0} (fun _ => 1) = (χ : E → ℂ) := by
    funext y
    simp [localizedFourierPolynomial]
  rw [heq] at h
  have he (ξ : E) : homogeneousFourierMagnitude s ψ ξ ^ 2 =
      ‖ξ‖ ^ (2 * s) * ‖radianFourierIntegral χ ξ‖ ^ 2 := by
    rw [homogeneousFourierMagnitude, mul_pow, ← hχ, radianFourierKernel_apply,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  simpa only [he] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchwartzConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem homogeneousSchwartzConvolution_weighted_pointwise (s : ℝ) (hs : 0 ≤ s)
    (ψ φ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousFourierMagnitude s (homogeneousSchwartzConvolution ψ φ) ξ ≤
      2 ^ s * (positiveFrequencyConvolution (fun η => ‖φ η‖)
        (homogeneousFourierMagnitude s ψ) ξ +
      positiveFrequencyConvolution (fun η => ‖ψ η‖)
        (homogeneousFourierMagnitude s φ) ξ) := by
  obtain ⟨Kφ, _, hKφ⟩ := homogeneousFourierMagnitude_bounded s hs φ
  have hI₁ : Integrable (fun η => homogeneousFourierMagnitude s ψ η * ‖φ (ξ - η)‖) :=
    positive_integrand_integrable _ _ (homogeneousFourierMagnitude_integrable s hs ψ)
      φ.continuous.norm (fun _ => norm_nonneg _) (SchwartzMap.seminorm ℝ 0 0 φ)
      (SchwartzMap.norm_le_seminorm ℝ φ) ξ
  have hI₂ : Integrable (fun η => ‖ψ η‖ * homogeneousFourierMagnitude s φ (ξ - η)) :=
    positive_integrand_integrable _ _ ψ.integrable.norm
      (homogeneousFourierMagnitude_continuous s hs φ)
      (homogeneousFourierMagnitude_nonneg s φ) Kφ hKφ ξ
  have hpoint (η : E) :
      ‖ξ‖ ^ s * (‖ψ η‖ * ‖φ (ξ - η)‖) ≤
      2 ^ s * (homogeneousFourierMagnitude s ψ η * ‖φ (ξ - η)‖ +
        ‖ψ η‖ * homogeneousFourierMagnitude s φ (ξ - η)) := by
    have hw := homogeneousFrequencyWeight_add_le s hs η (ξ - η)
    rw [add_sub_cancel] at hw
    have hm := mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg (ψ η))
      (norm_nonneg (φ (ξ - η))))
    dsimp only [homogeneousFourierMagnitude]
    convert hm using 1 <;> first | rfl | ring
  have hi : (∫ η, ‖ξ‖ ^ s * (‖ψ η‖ * ‖φ (ξ - η)‖)) ≤
      ∫ η, 2 ^ s * (homogeneousFourierMagnitude s ψ η * ‖φ (ξ - η)‖ +
        ‖ψ η‖ * homogeneousFourierMagnitude s φ (ξ - η)) :=
    integral_mono_of_nonneg
      (ae_of_all _ (fun η => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
      ((hI₁.add hI₂).const_mul _) (ae_of_all _ hpoint)
  calc
    _ ≤ ‖ξ‖ ^ s * ∫ η, ‖ψ η‖ * ‖φ (ξ - η)‖ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
      change ‖SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) ψ φ ξ‖ ≤ _
      rw [SchwartzMap.convolution_apply]
      change ‖∫ η, ψ η * φ (ξ - η)‖ ≤ _
      simpa only [norm_mul] using
        (norm_integral_le_integral_norm (fun η => ψ η * φ (ξ - η)))
    _ = (∫ η, ‖ξ‖ ^ s * (‖ψ η‖ * ‖φ (ξ - η)‖)) := (integral_const_mul _ _).symm
    _ ≤ _ := hi
    _ = _ := by
      rw [integral_const_mul, integral_add hI₁ hI₂]
      change 2 ^ s * (positiveFrequencyConvolution (homogeneousFourierMagnitude s ψ)
        (fun η => ‖φ η‖) ξ + _) = _
      rw [positiveFrequencyConvolution_comm]
      rfl

/-- The homogeneous energy is controlled by the L¹ norms and matching energies. -/
theorem homogeneousSchwartzConvolution_energy_le (s : ℝ) (hs : 0 ≤ s)
    (ψ φ : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy s (homogeneousSchwartzConvolution ψ φ) ≤
      2 * (2 ^ s) ^ 2 * ((∫ ξ, ‖φ ξ‖) ^ 2 * homogeneousFrequencyEnergy s ψ +
        (∫ ξ, ‖ψ ξ‖) ^ 2 * homogeneousFrequencyEnergy s φ) := by
  obtain ⟨Kψ, hKψ, hψ⟩ := homogeneousFourierMagnitude_bounded s hs ψ
  obtain ⟨Kφ, hKφ, hφ⟩ := homogeneousFourierMagnitude_bounded s hs φ
  have hY₁ := continuousYoung_nonnegative (fun ξ => ‖φ ξ‖)
    (homogeneousFourierMagnitude s ψ) φ.integrable.norm
    (homogeneousFourierMagnitude_continuous s hs ψ) (fun _ => norm_nonneg _)
    (homogeneousFourierMagnitude_nonneg s ψ)
    (homogeneousFourierMagnitude_sq_integrable s hs ψ) Kψ hKψ hψ
  have hY₂ := continuousYoung_nonnegative (fun ξ => ‖ψ ξ‖)
    (homogeneousFourierMagnitude s φ) ψ.integrable.norm
    (homogeneousFourierMagnitude_continuous s hs φ) (fun _ => norm_nonneg _)
    (homogeneousFourierMagnitude_nonneg s φ)
    (homogeneousFourierMagnitude_sq_integrable s hs φ) Kφ hKφ hφ
  let U := positiveFrequencyConvolution (fun ξ => ‖φ ξ‖) (homogeneousFourierMagnitude s ψ)
  let V := positiveFrequencyConvolution (fun ξ => ‖ψ ξ‖) (homogeneousFourierMagnitude s φ)
  have hpoint (ξ : E) :
      homogeneousFourierMagnitude s (homogeneousSchwartzConvolution ψ φ) ξ ^ 2 ≤
      2 * (2 ^ s) ^ 2 * (U ξ ^ 2 + V ξ ^ 2) := by
    have hU : 0 ≤ U ξ := integral_nonneg (fun η =>
      mul_nonneg (norm_nonneg _) (homogeneousFourierMagnitude_nonneg s ψ _))
    have hV : 0 ≤ V ξ := integral_nonneg (fun η =>
      mul_nonneg (norm_nonneg _) (homogeneousFourierMagnitude_nonneg s φ _))
    have hm := homogeneousSchwartzConvolution_weighted_pointwise s hs ψ φ ξ
    have hsquare := pow_le_pow_left₀
      (homogeneousFourierMagnitude_nonneg s (homogeneousSchwartzConvolution ψ φ) ξ) hm 2
    change _ ≤ (2 ^ s * (U ξ + V ξ)) ^ 2 at hsquare
    exact hsquare.trans (by
      nlinarith [mul_nonneg (sq_nonneg (2 ^ s)) (sq_nonneg (U ξ - V ξ))])
  have hI := integral_mono
    (homogeneousFourierMagnitude_sq_integrable s hs (homogeneousSchwartzConvolution ψ φ))
    ((hY₁.1.add hY₂.1).const_mul (2 * (2 ^ s) ^ 2)) hpoint
  rw [integral_const_mul] at hI
  simp only [Pi.add_apply] at hI
  rw [integral_add hY₁.1 hY₂.1] at hI
  have henergy (χ : 𝓢(E, ℂ)) :
      (∫ ξ, homogeneousFourierMagnitude s χ ξ ^ 2) = homogeneousFrequencyEnergy s χ := by
    change (∫ ξ, homogeneousFourierMagnitude s χ ξ ^ 2) =
      ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖χ ξ‖ ^ 2
    apply integral_congr_ae
    filter_upwards [] with ξ
    rw [homogeneousFourierMagnitude, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  rw [henergy] at hI
  exact hI.trans ((mul_le_mul_of_nonneg_left (add_le_add hY₁.2 hY₂.2)
    (by positivity)).trans_eq (by rw [henergy, henergy]))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous convolution bound in the exact homogeneous norm -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousAlgebraConstant (a k : ℝ) : ℝ :=
  2 * max (2 ^ (6 - a)) (2 ^ k) *
    Real.sqrt (∫ ξ : E, (homogeneousFourierWeight a k ξ)⁻¹)

theorem homogeneousFrequencyEmbedding_L1 (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    (∫ ξ, ‖ψ ξ‖) ≤ Real.sqrt (∫ ξ : E, (homogeneousFourierWeight a k ξ)⁻¹) *
      ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have h := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk
    (ψ.memLp 2 (homogeneousFourierMeasure a k))).2
  rw [← homogeneousFrequencyEmbedding_norm_sq_integral a k ha ha1 hk,
    Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem homogeneousSchwartzConvolution_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ)‖ ≤
      homogeneousAlgebraConstant a k *
        ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ *
        ‖homogeneousFrequencyEmbedding a k ha ha1 hk φ‖ := by
  let c : ℝ := ((2 * Real.pi) ^ (12 : ℕ))⁻¹
  let C : ℝ := max (2 ^ (6 - a)) (2 ^ k)
  let D : ℝ := Real.sqrt (∫ ξ : E, (homogeneousFourierWeight a k ξ)⁻¹)
  let A : ℝ := ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖
  let B : ℝ := ‖homogeneousFrequencyEmbedding a k ha ha1 hk φ‖
  let Lψ : ℝ := ∫ ξ, ‖ψ ξ‖
  let Lφ : ℝ := ∫ ξ, ‖φ ξ‖
  have hc : 0 ≤ c := by dsimp [c] <;> positivity
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hLψ : 0 ≤ Lψ := integral_nonneg (fun _ => norm_nonneg _)
  have hLφ : 0 ≤ Lφ := integral_nonneg (fun _ => norm_nonneg _)
  have hψ := homogeneousFrequencyEmbedding_L1 a k ha ha1 hk ψ
  have hφ := homogeneousFrequencyEmbedding_L1 a k ha ha1 hk φ
  have hψsq : Lψ ^ 2 ≤ D ^ 2 * A ^ 2 := by
    simpa only [mul_pow] using (sq_le_sq₀ hLψ (mul_nonneg hD hA)).mpr hψ
  have hφsq : Lφ ^ 2 ≤ D ^ 2 * B ^ 2 := by
    simpa only [mul_pow] using (sq_le_sq₀ hLφ (mul_nonneg hD hB)).mpr hφ
  have hE (s : ℝ) (hs : 0 ≤ s) (hsC : 2 ^ s ≤ C) :
      homogeneousFrequencyEnergy s (homogeneousSchwartzConvolution ψ φ) ≤
        2 * C ^ 2 * (Lφ ^ 2 * homogeneousFrequencyEnergy s ψ +
          Lψ ^ 2 * homogeneousFrequencyEnergy s φ) := by
    apply (homogeneousSchwartzConvolution_energy_le s hs ψ φ).trans
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) hC).mpr hsC) (by norm_num)
    · exact add_nonneg
        (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => by positivity)))
        (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => by positivity)))
  have hlow := hE (6 - a) (by linarith) (le_max_left _ _)
  have hhigh := hE k (by linarith) (le_max_right _ _)
  have hnψ := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk ψ
  have hnφ := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk φ
  have hsq :
      ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ)‖ ^ 2 ≤
        (2 * C * D * A * B) ^ 2 := by
    calc
      _ = c * (homogeneousFrequencyEnergy (6 - a) (homogeneousSchwartzConvolution ψ φ) +
          homogeneousFrequencyEnergy k (homogeneousSchwartzConvolution ψ φ)) :=
        homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk _
      _ ≤ c * (2 * C ^ 2 * (Lφ ^ 2 * homogeneousFrequencyEnergy (6 - a) ψ +
          Lψ ^ 2 * homogeneousFrequencyEnergy (6 - a) φ) +
          2 * C ^ 2 * (Lφ ^ 2 * homogeneousFrequencyEnergy k ψ +
          Lψ ^ 2 * homogeneousFrequencyEnergy k φ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hlow hhigh) hc
      _ = 2 * C ^ 2 * (Lφ ^ 2 * (c * (homogeneousFrequencyEnergy (6 - a) ψ +
          homogeneousFrequencyEnergy k ψ)) + Lψ ^ 2 *
          (c * (homogeneousFrequencyEnergy (6 - a) φ + homogeneousFrequencyEnergy k φ))) := by ring
      _ = 2 * C ^ 2 * (Lφ ^ 2 * A ^ 2 + Lψ ^ 2 * B ^ 2) := by
        rw [← hnψ, ← hnφ]
      _ ≤ 2 * C ^ 2 * ((D ^ 2 * B ^ 2) * A ^ 2 + (D ^ 2 * A ^ 2) * B ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hφsq (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hψsq (sq_nonneg _))) (by positivity)
      _ = _ := by ring
  change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ)‖ ≤
    2 * C * D * A * B
  have hright : 0 ≤ 2 * C * D * A * B := by positivity
  exact (sq_le_sq₀ (norm_nonneg _) hright).mp hsq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous convolution on the faithful homogeneous completion -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousConvolutionPartial (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  ((homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap.comp
    ((SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)) ψ).toLinearMap).extendOfNorm
      (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap

theorem homogeneousConvolutionPartial_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousConvolutionPartial a k ha ha1 hk ψ
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ) := by
  apply LinearMap.extendOfNorm_eq (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
  exact ⟨homogeneousAlgebraConstant a k * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖,
    homogeneousSchwartzConvolution_norm_le a k ha ha1 hk ψ⟩

theorem homogeneousConvolutionPartial_add (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousConvolutionPartial a k ha ha1 hk (ψ + φ) =
      homogeneousConvolutionPartial a k ha ha1 hk ψ +
        homogeneousConvolutionPartial a k ha ha1 hk φ := by
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (homogeneousConvolutionPartial a k ha ha1 hk (ψ + φ)).continuous
    (homogeneousConvolutionPartial a k ha ha1 hk ψ +
      homogeneousConvolutionPartial a k ha ha1 hk φ).continuous (by
      funext χ
      simp only [Function.comp_apply, add_apply,
        homogeneousConvolutionPartial_on_Schwartz, homogeneousSchwartzConvolution,
        map_add])
  apply ContinuousLinearMap.ext
  intro f
  exact congrFun he f

theorem homogeneousConvolutionPartial_smul (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (c : ℂ) (ψ : 𝓢(E, ℂ)) :
    homogeneousConvolutionPartial a k ha ha1 hk (c • ψ) =
      c • homogeneousConvolutionPartial a k ha ha1 hk ψ := by
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (homogeneousConvolutionPartial a k ha ha1 hk (c • ψ)).continuous
    (c • homogeneousConvolutionPartial a k ha ha1 hk ψ).continuous (by
      funext χ
      simp only [Function.comp_apply, smul_apply,
        homogeneousConvolutionPartial_on_Schwartz, homogeneousSchwartzConvolution,
        map_smul])
  apply ContinuousLinearMap.ext
  intro f
  exact congrFun he f

noncomputable def homogeneousConvolutionPartialLinear (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    𝓢(E, ℂ) →ₗ[ℂ] (HomogeneousY a k →L[ℂ] HomogeneousY a k) where
  toFun := homogeneousConvolutionPartial a k ha ha1 hk
  map_add' := homogeneousConvolutionPartial_add a k ha ha1 hk
  map_smul' := homogeneousConvolutionPartial_smul a k ha ha1 hk

/-- The actual continuous-frequency convolution extends to every vector of Y. -/
noncomputable def homogeneousYConvolution (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  (homogeneousConvolutionPartialLinear a k ha ha1 hk).extendOfNorm
    (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous algebra is the actual pointwise physical product -/

open MeasureTheory
open scoped SchwartzMap Convolution FourierTransform ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousYProduct (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
    homogeneousYConvolution a k ha ha1 hk)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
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

theorem homogeneousSchwartzConjugation_norm (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation ψ)‖ =
      ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  have h₁ := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk
    (homogeneousSchwartzConjugation ψ)
  have h₂ := homogeneousFrequencyEmbedding_norm_sq a k ha ha1 hk ψ
  rw [homogeneousSchwartzConjugation_energy, homogeneousSchwartzConjugation_energy] at h₁
  nlinarith [norm_nonneg (homogeneousFrequencyEmbedding a k ha ha1 hk ψ),
    norm_nonneg (homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation ψ))]

noncomputable def homogeneousConjugation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : HomogeneousY a k →L[ℝ] HomogeneousY a k :=
  (((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).comp
    homogeneousSchwartzConjugation).toLinearMap.extendOfNorm
      ((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).toLinearMap

theorem homogeneousConjugation_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    homogeneousConjugation a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation ψ) := by
  apply LinearMap.extendOfNorm_eq
    (f := (((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).comp
      homogeneousSchwartzConjugation).toLinearMap)
    (e := ((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
  refine ⟨1, fun χ => ?_⟩
  change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation χ)‖ ≤
    1 * ‖homogeneousFrequencyEmbedding a k ha ha1 hk χ‖
  rw [one_mul]
  exact (homogeneousSchwartzConjugation_norm a k ha ha1 hk χ).le

@[simp] theorem homogeneousConjugation_involutive (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousConjugation a k ha ha1 hk (homogeneousConjugation a k ha ha1 hk f) = f := by
  let C := homogeneousConjugation a k ha ha1 hk
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (C.continuous.comp C.continuous) continuous_id (by
      funext ψ
      change homogeneousConjugation a k ha ha1 hk
        (homogeneousConjugation a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) = _
      rw [homogeneousConjugation_on_Schwartz, homogeneousConjugation_on_Schwartz,
        homogeneousSchwartzConjugation_involutive]
      rfl)
  exact congrFun he f

theorem inverseRadianFourier_conjugate_reflect (f : E → ℂ) (y : E) :
    inverseRadianFourier (fun ξ => conj (f (-ξ))) y = conj (inverseRadianFourier f y) := by
  unfold inverseRadianFourier radianFourierIntegral
  rw [map_mul, Complex.conj_ofReal, ← integral_conj]
  have h := integral_neg_eq_self
    (fun ξ : E => Complex.exp ((-inner ℝ ξ (-y) : ℝ) * Complex.I) * conj (f (-ξ))) volume
  rw [← h]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [inner_neg_left, inner_neg_right, neg_neg, map_mul, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofReal]
  congr 2
  push_cast
  ring

/-- The real-linear isometry is ordinary pointwise complex conjugation. -/
theorem homogeneousConjugation_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousConjugation a k ha ha1 hk f) y =
      conj (homogeneousPhysicalCLM a k ha ha1 hk f y) := by
  let P := homogeneousPhysicalCLM a k ha ha1 hk
  have hev : Continuous (fun h : C₀(E, ℂ) => h y) :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    ((hev.comp P.continuous).comp (homogeneousConjugation a k ha ha1 hk).continuous)
    (Complex.continuous_conj.comp (hev.comp P.continuous)) (by
      funext ψ
      change homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousConjugation a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) y =
          conj (homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) y)
      rw [homogeneousConjugation_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
        homogeneousPhysicalCLM_rawSchwartz]
      exact inverseRadianFourier_conjugate_reflect ψ y)
  exact congrFun he f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power nonlinearity on the whole-space homogeneous algebra -/

open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousOddPower (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : ℕ → HomogeneousY a k → HomogeneousY a k
  | 0, f => f
  | m + 1, f => homogeneousYProduct a k ha ha1 hk
      (homogeneousYProduct a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m f)
        (homogeneousConjugation a k ha ha1 hk f)) f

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

attribute [local irreducible] homogeneousFreeOperator

/-- An exponentially bounded forcing gives the Bielecki contraction estimate. -/
theorem homogeneousDuhamel_weighted_norm_le (a b k η t C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hη : 0 < η) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (r : ℝ → HomogeneousY a k) (hbound : ∀ τ ∈ Icc 0 t, ‖r τ‖ ≤ C * Real.exp (η * τ)) :
    Real.exp (-η * t) * ‖homogeneousDuhamel a b k ha ha1 hk t r‖ ≤ C / η := by
  have hg : IntegrableOn (fun τ => C * Real.exp (η * τ)) (Icc 0 t) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hi : ‖homogeneousDuhamel a b k ha ha1 hk t r‖ ≤
      ∫ τ in Icc 0 t, C * Real.exp (η * τ) := by
    rw [homogeneousDuhamel, intervalIntegral.integral_of_le ht,
      ← integral_Icc_eq_integral_Ioc]
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    apply (homogeneousFreeOperator_forward_bound a b k (t - τ) ha ha1 hk
      (sub_nonneg.mpr hτ.2) (r τ)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      nlinarith [hτ.2]))).trans (hbound τ hτ)
  rw [integral_const_mul, homogeneous_integral_exp_Icc η t hη ht] at hi
  have he : Real.exp (-η * t) * Real.exp (η * t) = 1 := by
    rw [← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero]
  calc
    _ ≤ Real.exp (-η * t) * (C * (η⁻¹ * (Real.exp (η * t) - 1))) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ = (C / η) * (Real.exp (-η * t) * Real.exp (η * t) - Real.exp (-η * t)) := by ring
    _ = (C / η) * (1 - Real.exp (-η * t)) := by rw [he]
    _ ≤ C / η := mul_le_of_le_one_right (div_nonneg hC hη.le) (by linarith [Real.exp_pos (-η * t)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPotentialPicard
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Whole-space mild evolution for a bounded real-linear potential

The construction acts on the faithful homogeneous Fourier completion and
takes a bounded real operator as input. Identifying the manuscript profile
potential with such an operator is a separate spatial estimate.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

variable {a k : ℝ}

noncomputable def homogeneousPotentialHistory (T : ℝ) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) : ℝ → HomogeneousY a k :=
  fun t => B (u (projIcc 0 T hT t))

theorem continuous_homogeneousPotentialHistory (T : ℝ) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) :
    Continuous (homogeneousPotentialHistory T hT B u) :=
  B.continuous.comp (u.continuous.comp continuous_projIcc)

noncomputable def homogeneousTimeWeight (T η : ℝ)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) : C(Icc (0 : ℝ) T, HomogeneousY a k) where
  toFun t := Real.exp (η * t) • u t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous

@[simp] theorem homogeneousTimeWeight_cancel (T η : ℝ)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) :
    homogeneousTimeWeight T η (homogeneousTimeWeight T (-η) u) = u := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (η * t) • (Real.exp (-η * t) • u t) = u t
  rw [smul_smul, ← Real.exp_add, show η * (t : ℝ) + -η * t = 0 by ring,
    Real.exp_zero, one_smul]

noncomputable def homogeneousPotentialPicard (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) : C(Icc (0 : ℝ) T, HomogeneousY a k) where
  toFun t := homogeneousFreeOperator a b k t ha ha1 hk u₀ +
    homogeneousDuhamel a b k ha ha1 hk t (homogeneousPotentialHistory T hT B u)
  continuous_toFun :=
    ((continuous_homogeneousFreeOperator a b k ha ha1 hk u₀).comp continuous_subtype_val).add
      ((continuous_homogeneousDuhamel a b k ha ha1 hk _
        (continuous_homogeneousPotentialHistory T hT B u)).comp continuous_subtype_val)

noncomputable def homogeneousPotentialBielecki (a b k T η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) : C(Icc (0 : ℝ) T, HomogeneousY a k) :=
  homogeneousTimeWeight T (-η)
    (homogeneousPotentialPicard a b k T ha ha1 hk hT B u₀ (homogeneousTimeWeight T η u))

/-- The contraction constant is independent of the finite slab length. -/
theorem homogeneousPotentialBielecki_dist_le (a b k T η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T) (hη : 0 < η)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k)
    (u v : C(Icc (0 : ℝ) T, HomogeneousY a k)) :
    dist (homogeneousPotentialBielecki a b k T η ha ha1 hk hT B u₀ u)
      (homogeneousPotentialBielecki a b k T η ha ha1 hk hT B u₀ v) ≤ ‖B‖ / η * dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (div_nonneg (norm_nonneg _) hη.le) dist_nonneg)).2
  intro t
  let ru := homogeneousPotentialHistory T hT B (homogeneousTimeWeight T η u)
  let rv := homogeneousPotentialHistory T hT B (homogeneousTimeWeight T η v)
  have hru : Continuous ru := continuous_homogeneousPotentialHistory T hT B _
  have hrv : Continuous rv := continuous_homogeneousPotentialHistory T hT B _
  have hbound : ∀ τ ∈ Icc (0 : ℝ) t, ‖ru τ - rv τ‖ ≤ (‖B‖ * dist u v) * Real.exp (η * τ) := by
    intro τ hτ
    let τ' : Icc (0 : ℝ) T := ⟨τ, hτ.1, hτ.2.trans t.2.2⟩
    have hτT : τ ∈ Icc 0 T := τ'.2
    change ‖B (homogeneousTimeWeight T η u (projIcc 0 T hT τ)) -
      B (homogeneousTimeWeight T η v (projIcc 0 T hT τ))‖ ≤ _
    rw [← map_sub, projIcc_of_mem _ hτT]
    apply (B.le_opNorm _).trans
    change ‖B‖ * ‖Real.exp (η * τ) • u τ' - Real.exp (η * τ) • v τ'‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hdist : ‖u τ' - v τ'‖ ≤ dist u v := by
      simpa only [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) τ')
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist
      (Real.exp_pos _).le) (norm_nonneg B)).trans_eq (by ring)
  have hb := homogeneousDuhamel_weighted_norm_le a b k η t (‖B‖ * dist u v)
    ha ha1 hk hη t.2.1 (mul_nonneg (norm_nonneg _) dist_nonneg) (fun τ => ru τ - rv τ) hbound
  change dist
    (Real.exp (-η * t) • (homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t ru))
    (Real.exp (-η * t) • (homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t rv)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← homogeneousDuhamel_sub a b k ha ha1 hk t t.2.1
      ru rv hru.continuousOn hrv.continuousOn]
  exact hb.trans_eq (by ring)

/-- A bounded real-linear perturbation has one mild trajectory on every finite forward slab. -/
theorem existsUnique_homogeneousPotential_finiteSlab (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k) :
    ∃! u : C(Icc (0 : ℝ) T, HomogeneousY a k), ∀ t : Icc (0 : ℝ) T,
      u t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk t (homogeneousPotentialHistory T hT B u) := by
  let η := ‖B‖ + 1
  have hη : 0 < η := by dsimp [η] <;> positivity
  have hKl : 0 ≤ ‖B‖ / η := div_nonneg (norm_nonneg _) hη.le
  have hKl' : ‖B‖ / η < 1 := (div_lt_one hη).2 (by dsimp [η] <;> linarith)
  let P := homogeneousPotentialBielecki a b k T η ha ha1 hk hT B u₀
  have hP : ContractingWith ⟨‖B‖ / η, hKl⟩ P :=
    ⟨hKl', LipschitzWith.of_dist_le_mul
      (homogeneousPotentialBielecki_dist_le a b k T η ha ha1 hk hT hη B u₀)⟩
  let v := hP.fixedPoint P
  have hv : P v = v := hP.fixedPoint_isFixedPt
  let u := homogeneousTimeWeight T η v
  refine ⟨u, ?_, ?_⟩
  · intro t
    have he := congrArg (fun f : C(Icc (0 : ℝ) T, HomogeneousY a k) =>
      homogeneousTimeWeight T η f t) hv
    change u t = homogeneousPotentialPicard a b k T ha ha1 hk hT B u₀ u t
    simpa only [P, homogeneousPotentialBielecki, homogeneousTimeWeight_cancel, u] using he.symm
  · intro w hw
    let z := homogeneousTimeWeight T (-η) w
    have hz : Function.IsFixedPt P z := by
      apply ContinuousMap.ext
      intro t
      change Real.exp (-η * t) •
        (homogeneousFreeOperator a b k t ha ha1 hk u₀ +
          homogeneousDuhamel a b k ha ha1 hk t
            (homogeneousPotentialHistory T hT B (homogeneousTimeWeight T η z))) = z t
      rw [show homogeneousTimeWeight T η z = w from homogeneousTimeWeight_cancel T η w]
      rw [← hw t]
      rfl
    have he : z = v := hP.fixedPoint_unique hz
    have h := congrArg (homogeneousTimeWeight T η) he
    simpa only [z, homogeneousTimeWeight_cancel, u] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual pointwise linearized potential on the homogeneous space -/

open Set
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousPointEvaluation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (y : E) : HomogeneousY a k →L[ℂ] ℂ where
  toFun f := homogeneousPhysicalCLM a k ha ha1 hk f y
  map_add' f g := by simp only [map_add, ZeroAtInftyContinuousMap.add_apply]
  map_smul' c f := by simp only [map_smul, ZeroAtInftyContinuousMap.smul_apply, RingHom.id_apply]
  cont := ((BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
    ZeroAtInftyContinuousMap.isometry_toBCF.continuous).comp
      (homogeneousPhysicalCLM a k ha ha1 hk).continuous

/-- The Schrödinger linearization is a bounded real operator on the actual Y space. -/
noncomputable def homogeneousLinearizedPotential (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k) :
    HomogeneousY a k →L[ℝ] HomogeneousY a k :=
  (-Complex.I : ℂ) • fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q

/-- The previously constructed finite-slab flow applies to the actual profile linearization. -/
theorem existsUnique_homogeneousLinearized_finiteSlab (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T) (m : ℕ)
    (q u₀ : HomogeneousY a k) :
    ∃! u : C(Icc (0 : ℝ) T, HomogeneousY a k), ∀ t : Icc (0 : ℝ) T,
      u t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk t
          (homogeneousPotentialHistory T hT (homogeneousLinearizedPotential a k ha ha1 hk m q) u) :=
  existsUnique_homogeneousPotential_finiteSlab a b k T ha ha1 hk hT
    (homogeneousLinearizedPotential a k ha ha1 hk m q) u₀

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Quantitative bounds for the true whole-space linearized evolution

The Bielecki argument already constructs the mild trajectories. Its fixed
point estimate gives a data bound on every finite slab, for the actual
bounded real-linear derivative of the odd-power potential.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem homogeneousPotentialBielecki_zero_norm_le
    (a b k T η : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hT : 0 ≤ T) (hη : 0 ≤ η)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k) :
    ‖homogeneousPotentialBielecki a b k T η ha ha1 hk hT B u₀ 0‖ ≤ ‖u₀‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg u₀)).2
  intro t
  have hz : homogeneousPotentialHistory T hT B
      (homogeneousTimeWeight T η (0 : C(Icc (0 : ℝ) T, HomogeneousY a k))) = fun _ => 0 := by
    funext s
    change B (Real.exp (η * (projIcc 0 T hT s : ℝ)) • (0 : HomogeneousY a k)) = 0
    rw [smul_zero, map_zero]
  change ‖Real.exp (-η * (t : ℝ)) •
    (homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t
        (homogeneousPotentialHistory T hT B (homogeneousTimeWeight T η 0)))‖ ≤ ‖u₀‖
  rw [hz, homogeneousDuhamel_zero, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hf : ‖homogeneousFreeOperator a b k t ha ha1 hk u₀‖ ≤ ‖u₀‖ :=
    (homogeneousFreeOperator_forward_bound a b k t ha ha1 hk t.2.1 u₀).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
        nlinarith [t.2.1])))
  exact (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      nlinarith [mul_nonneg hη t.2.1])))

theorem homogeneousPotential_mild_bound
    (a b k T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (B : HomogeneousY a k →L[ℝ] HomogeneousY a k) (u₀ : HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k))
    (hu : ∀ t : Icc (0 : ℝ) T, u t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t (homogeneousPotentialHistory T hT B u))
    (t : Icc (0 : ℝ) T) :
    ‖u t‖ ≤ 2 * Real.exp ((2 * (‖B‖ + 1)) * (t : ℝ)) * ‖u₀‖ := by
  let η := 2 * (‖B‖ + 1)
  have hη : 0 < η := by dsimp [η] <;> positivity
  let v := homogeneousTimeWeight T (-η) u
  let P := homogeneousPotentialBielecki a b k T η ha ha1 hk hT B u₀
  have hp : homogeneousPotentialPicard a b k T ha ha1 hk hT B u₀ u = u := by
    apply ContinuousMap.ext
    intro s
    exact (hu s).symm
  have hv : P v = v := by
    dsimp only [P, v, homogeneousPotentialBielecki]
    rw [homogeneousTimeWeight_cancel, hp]
  have hz : ‖P 0‖ ≤ ‖u₀‖ :=
    homogeneousPotentialBielecki_zero_norm_le a b k T η ha ha1 hk hT hη.le B u₀
  have hdist := homogeneousPotentialBielecki_dist_le a b k T η ha ha1 hk hT hη B u₀ v 0
  change dist (P v) (P 0) ≤ _ at hdist
  rw [hv, dist_eq_norm, dist_zero_right] at hdist
  have hratio : ‖B‖ / η ≤ 1 / 2 := (div_le_iff₀ hη).mpr (by dsimp [η] <;> nlinarith)
  have htri : ‖v‖ ≤ ‖v - P 0‖ + ‖P 0‖ := by
    calc
      ‖v‖ = ‖(v - P 0) + P 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hdist' : ‖v - P 0‖ ≤ (1 / 2 : ℝ) * ‖v‖ :=
    hdist.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg v))
  have hvbound : ‖v‖ ≤ 2 * ‖u₀‖ := by linarith
  have heq : Real.exp (η * (t : ℝ)) • v t = u t := by
    exact congrArg (fun w : C(Icc (0 : ℝ) T, HomogeneousY a k) => w t)
      (homogeneousTimeWeight_cancel T η u)
  rw [← heq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (η * (t : ℝ)) * (2 * ‖u₀‖) :=
      mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm v t).trans hvbound)
        (Real.exp_pos _).le
    _ = _ := by dsimp [η] <;> ring

theorem homogeneousLinearized_mild_bound
    (a b k T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (q u₀ : HomogeneousY a k) (u : C(Icc (0 : ℝ) T, HomogeneousY a k))
    (hu : ∀ t : Icc (0 : ℝ) T, u t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t
        (homogeneousPotentialHistory T hT (homogeneousLinearizedPotential a k ha ha1 hk m q) u))
    (t : Icc (0 : ℝ) T) :
    ‖u t‖ ≤ 2 * Real.exp
      ((2 * (‖homogeneousLinearizedPotential a k ha ha1 hk m q‖ + 1)) * (t : ℝ)) * ‖u₀‖ :=
  homogeneousPotential_mild_bound a b k T ha ha1 hk hT _ u₀ u hu t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedFlow
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded real-linear propagators for the actual profile potential

The potential is the Fréchet derivative of the actual odd-power map at q.
Its finite-slab trajectory is linear in the data, quantitatively bounded,
and jointly continuous in the elapsed time and the initial vector.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (hT : 0 ≤ T) (m : ℕ) (q : HomogeneousY a k)

local notation "B" => homogeneousLinearizedPotential a k ha ha1 hk m q

noncomputable def homogeneousLinearizedTrajectory (u₀ : HomogeneousY a k) :
    C(Icc (0 : ℝ) T, HomogeneousY a k) :=
  Classical.choose (existsUnique_homogeneousLinearized_finiteSlab
    a b k T ha ha1 hk hT m q u₀).exists

local notation "S" => homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q

theorem homogeneousLinearizedTrajectory_eq (u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) T) :
    S u₀ t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t (homogeneousPotentialHistory T hT B (S u₀)) :=
  Classical.choose_spec (existsUnique_homogeneousLinearized_finiteSlab
    a b k T ha ha1 hk hT m q u₀).exists t

theorem homogeneousLinearizedTrajectory_unique (u₀ : HomogeneousY a k)
    (u : C(Icc (0 : ℝ) T, HomogeneousY a k))
    (hu : ∀ t : Icc (0 : ℝ) T, u t = homogeneousFreeOperator a b k t ha ha1 hk u₀ +
      homogeneousDuhamel a b k ha ha1 hk t (homogeneousPotentialHistory T hT B u)) :
    u = S u₀ :=
  (existsUnique_homogeneousLinearized_finiteSlab a b k T ha ha1 hk hT m q u₀).unique
    hu (homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk hT m q u₀)

theorem linearized_history_add (u v : C(Icc (0 : ℝ) T, HomogeneousY a k)) :
    homogeneousPotentialHistory T hT B (u + v) = fun t =>
      homogeneousPotentialHistory T hT B u t + homogeneousPotentialHistory T hT B v t := by
  funext t
  exact map_add B _ _

theorem linearized_history_smul (c : ℝ) (u : C(Icc (0 : ℝ) T, HomogeneousY a k)) :
    homogeneousPotentialHistory T hT B (c • u) = fun t =>
      c • homogeneousPotentialHistory T hT B u t := by
  funext t
  exact map_smul B c _

theorem homogeneousLinearizedTrajectory_add (u₀ v₀ : HomogeneousY a k) :
    S (u₀ + v₀) = S u₀ + S v₀ := by
  symm
  apply homogeneousLinearizedTrajectory_unique a b k T ha ha1 hk hT m q
  intro t
  rw [linearized_history_add a k T ha ha1 hk hT m q,
    homogeneousDuhamel_add a b k t ha ha1 hk _ _
      (continuous_homogeneousPotentialHistory T hT B (S u₀))
      (continuous_homogeneousPotentialHistory T hT B (S v₀)), map_add]
  change S u₀ t + S v₀ t = _
  rw [homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk hT m q u₀,
    homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk hT m q v₀]
  abel

theorem homogeneousLinearizedTrajectory_smul (c : ℝ) (u₀ : HomogeneousY a k) :
    S (c • u₀) = c • S u₀ := by
  symm
  apply homogeneousLinearizedTrajectory_unique a b k T ha ha1 hk hT m q
  intro t
  rw [linearized_history_smul a k T ha ha1 hk hT m q,
    homogeneousDuhamel_real_smul, ContinuousLinearMap.map_smul_of_tower]
  change c • S u₀ t = _
  rw [homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk hT m q u₀, smul_add]

theorem homogeneousLinearizedTrajectory_norm_le (u₀ : HomogeneousY a k) :
    ‖S u₀‖ ≤ 2 * Real.exp ((2 * (‖B‖ + 1)) * T) * ‖u₀‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  apply (homogeneousLinearized_mild_bound a b k T ha ha1 hk hT m q u₀
    (S u₀) (homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk hT m q u₀) t).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 (by positivity))) (by norm_num))
      (norm_nonneg u₀)

noncomputable def homogeneousLinearizedPropagator :
    HomogeneousY a k →L[ℝ] C(Icc (0 : ℝ) T, HomogeneousY a k) :=
  let L : HomogeneousY a k →ₗ[ℝ] C(Icc (0 : ℝ) T, HomogeneousY a k) :=
    { toFun := S
      map_add' := homogeneousLinearizedTrajectory_add a b k T ha ha1 hk hT m q
      map_smul' := homogeneousLinearizedTrajectory_smul a b k T ha ha1 hk hT m q }
  L.mkContinuous (2 * Real.exp ((2 * (‖B‖ + 1)) * T))
    (homogeneousLinearizedTrajectory_norm_le a b k T ha ha1 hk hT m q)

@[simp] theorem homogeneousLinearizedPropagator_apply (u₀ : HomogeneousY a k) :
    homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q u₀ = S u₀ := rfl

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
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

theorem memLp_homogeneousTranslation (a k : ℝ) (y : E) (f : HomogeneousY a k) :
    MemLp (fun ξ => homogeneousTranslationPhase y ξ * f ξ) 2 (homogeneousFourierMeasure a k) := by
  apply (Lp.memLp f).of_le_mul (c := 1)
    ((homogeneousTranslationPhase_continuous y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact ae_of_all _ (fun ξ => by
    change ‖homogeneousTranslationPhase y ξ * f ξ‖ ≤ 1 * ‖f ξ‖
    rw [norm_mul, homogeneousTranslationPhase_norm])

noncomputable def homogeneousTranslationVector (a k : ℝ) (y : E) (f : HomogeneousY a k) :
    HomogeneousY a k :=
  (memLp_homogeneousTranslation a k y f).toLp (fun ξ => homogeneousTranslationPhase y ξ * f ξ)

theorem homogeneousTranslationVector_ae (a k : ℝ) (y : E) (f : HomogeneousY a k) :
    homogeneousTranslationVector a k y f =ᵐ[homogeneousFourierMeasure a k]
      (fun ξ => homogeneousTranslationPhase y ξ * f ξ) :=
  (memLp_homogeneousTranslation a k y f).coeFn_toLp

@[simp] theorem homogeneousTranslationVector_norm (a k : ℝ) (y : E) (f : HomogeneousY a k) :
    ‖homogeneousTranslationVector a k y f‖ = ‖f‖ := by
  rw [homogeneousTranslationVector, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact ae_of_all _ (fun ξ => by
    change ‖homogeneousTranslationPhase y ξ * f ξ‖ = ‖f ξ‖
    rw [norm_mul, homogeneousTranslationPhase_norm, one_mul])

theorem inverseRadianFourier_translation (f : E → ℂ) (x y : E) :
    inverseRadianFourier (fun ξ => homogeneousTranslationPhase y ξ * f ξ) x =
      inverseRadianFourier f (x + y) := by
  unfold inverseRadianFourier radianFourierIntegral
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun ξ => by
    simp only [homogeneousTranslationPhase, inner_neg_right, neg_neg, inner_add_right,
      Complex.ofReal_add, add_mul, Complex.exp_add]
    ring)

theorem homogeneousTranslationVector_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (x y : E) (f : HomogeneousY a k) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousTranslationVector a k y f) x =
      homogeneousPhysicalCLM a k ha ha1 hk f (x + y) := by
  have he := (homogeneousTranslationVector_ae a k y f).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  change inverseRadianFourier (homogeneousTranslationVector a k y f) x = inverseRadianFourier f (x + y)
  rw [inverseRadianFourier_congr_ae he, inverseRadianFourier_translation]

theorem homogeneousPointEvaluation_norm_const (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (y : E) :
    ‖homogeneousPointEvaluation a k ha ha1 hk y‖ =
      ‖homogeneousPointEvaluation a k ha ha1 hk 0‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have he := homogeneousTranslationVector_physical a k ha ha1 hk 0 y f
    simp only [zero_add] at he
    change ‖homogeneousPhysicalCLM a k ha ha1 hk f y‖ ≤ _
    rw [← he]
    exact ((homogeneousPointEvaluation a k ha ha1 hk 0).le_opNorm
      (homogeneousTranslationVector a k y f)).trans_eq (by rw [homogeneousTranslationVector_norm])
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have he := homogeneousTranslationVector_physical a k ha ha1 hk y (-y) f
    simp only [add_neg_cancel] at he
    change ‖homogeneousPhysicalCLM a k ha ha1 hk f 0‖ ≤ _
    rw [← he]
    exact ((homogeneousPointEvaluation a k ha ha1 hk y).le_opNorm
      (homogeneousTranslationVector a k (-y) f)).trans_eq (by rw [homogeneousTranslationVector_norm])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCompactObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact local observation of the faithful homogeneous space

Restricting the actual inverse Fourier function to a compact spatial set is
a compact linear operator. Norm-continuity of the point evaluations provides
the equicontinuity required by Arzelà–Ascoli.
-/

open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousLocalObservation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (S : Set E) :
    HomogeneousY a k →L[ℂ] (S →ᵇ ℂ) :=
  ({ toFun := fun f => (homogeneousPhysicalCLM a k ha ha1 hk f).toBCF.compContinuous
        ⟨Subtype.val, continuous_subtype_val⟩
     map_add' := by
       intro f g
       apply BoundedContinuousFunction.ext
       intro x
       change homogeneousPhysicalCLM a k ha ha1 hk (f + g) x =
         homogeneousPhysicalCLM a k ha ha1 hk f x + homogeneousPhysicalCLM a k ha ha1 hk g x
       simp only [map_add, ZeroAtInftyContinuousMap.add_apply]
     map_smul' := by
       intro c f
       apply BoundedContinuousFunction.ext
       intro x
       change homogeneousPhysicalCLM a k ha ha1 hk (c • f) x =
         c • homogeneousPhysicalCLM a k ha ha1 hk f x
       simp only [map_smul, ZeroAtInftyContinuousMap.smul_apply] } :
    HomogeneousY a k →ₗ[ℂ] (S →ᵇ ℂ)).mkContinuous
      ‖homogeneousPhysicalCLM a k ha ha1 hk‖ (by
        intro f
        exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans
          ((homogeneousPhysicalCLM a k ha ha1 hk).le_opNorm f))

@[simp] theorem homogeneousLocalObservation_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (S : Set E)
    (f : HomogeneousY a k) (x : S) :
    homogeneousLocalObservation a k ha ha1 hk S f x =
      homogeneousPhysicalCLM a k ha ha1 hk f x := rfl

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

theorem ae_eq_zero_of_inverseRadian_zero {f : E → ℂ} (hf : Integrable f)
    (hF : ∀ y, inverseRadianFourier f y = 0) : f =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_fourier_zero hf
  intro ξ
  have h := hF (-((2 * Real.pi) • ξ))
  simp only [inverseRadianFourier, neg_neg, radianFourierIntegral_eq_fourier,
    smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast inv_ne_zero (pow_ne_zero 12
    (by positivity : 2 * Real.pi ≠ 0)))

/-- Distinct Y vectors represent distinct continuous functions. -/
theorem homogeneousPhysicalCLM_injective (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Function.Injective (homogeneousPhysicalCLM a k ha ha1 hk) := by
  apply (injective_iff_map_eq_zero (homogeneousPhysicalCLM a k ha ha1 hk)).mpr
  intro f hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hzero : (f : E → ℂ) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_inverseRadian_zero
      (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).1
    intro y
    exact DFunLike.congr_fun hf y
  exact hzero.filter_mono (withDensity_absolutelyContinuous volume _).ae_le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_SampledSchwartzFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniformly bounded torus frames from finitely many Schwartz functions -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

noncomputable def sampledSchwartzFrame (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (B : F →ₗ[ℝ] 𝓢(E, ℂ)) (L : Radius) : F →L[ℝ] FourierL2 :=
  ((Module.finBasis ℝ F).constr ℝ (fun i =>
    schwartzTorusSample a k L.1 ha1 hk L.2
      (radianFourierKernel (B ((Module.finBasis ℝ F) i))))).toContinuousLinearMap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical transfer between expanding-torus norms

The transfer keeps the physical Fourier coefficients in normalized coordinates
and has the exact growth bound `(M / L)^a` when `1 ≤ L ≤ M`.
-/

open scoped ENNReal

namespace DefocusingNLS

/-- Transfer represents the same function in normalized torus coordinates. -/
theorem expandingScaleTransfer_function (a k L M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M)
    (f : FourierL2) :
    expandingTorusFunction a k M (expandingScaleTransfer a k L M ha hk hL hLM f) =
      expandingTorusFunction a k L f := by
  ext x
  simp only [expandingTorusFunction_apply a k M ha ha1 hk (hL.trans hLM),
    expandingTorusFunction_apply a k L ha ha1 hk hL, expandingScaleTransfer_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFiniteSlab
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite-slab bounds for the actual moving potential

The Bielecki construction applies on every finite interval.  Its initial-data
bound depends only on the slab length and the uniform bound on the profile,
not on the initial radius of the expanding torus.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingTimeWeight_dist_le (T η : ℝ) (hη : 0 ≤ η)
    (u v : C(Icc (0 : ℝ) T, FourierL2)) :
    dist (expandingTimeWeight T η u) (expandingTimeWeight T η v) ≤
      Real.exp (η * T) * dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (Real.exp_pos _).le dist_nonneg)).2
  intro t
  change dist (Real.exp (η * t) • u t) (Real.exp (η * t) • v t) ≤ _
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hη))
    (by simpa only [dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f := u) (g := v) t))
    (norm_nonneg _) (Real.exp_pos _).le

/-- Every mild trajectory becomes a fixed point of the weighted Picard map. -/
theorem expandingBielecki_isFixedPt (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ t : Icc (0 : ℝ) T, u t =
      expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u)) :
    Function.IsFixedPt (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀)
      (expandingTimeWeight T (-η) u) := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (-η * t) •
    (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t
        (expandingReactionHistory T hT F
          (expandingTimeWeight T η (expandingTimeWeight T (-η) u)))) = _
  rw [expandingTimeWeight_cancel, ← hu t]
  rfl

/-- Dependence on the initial datum, uniformly in `L`, on an arbitrary finite slab. -/
theorem expandingMildSolution_finiteSlab_initialData_bound (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u₀ v₀ : FourierL2) (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ t x y, ‖F (t, x) - F (t, y)‖ ≤ K * ‖x - y‖)
    (u v : C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ t : Icc (0 : ℝ) T, u t =
      expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u))
    (hv : ∀ t : Icc (0 : ℝ) T, v t =
      expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
        expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F v)) :
    dist u v ≤ (K + 1) * Real.exp ((K + 1) * T) * dist u₀ v₀ := by
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let P := expandingBieleckiPicard a b k L T η ha hk hL hT F u₀
  let Q := expandingBieleckiPicard a b k L T η ha hk hL hT F v₀
  let u' := expandingTimeWeight T (-η) u
  let v' := expandingTimeWeight T (-η) v
  have hP : ContractingWith ⟨K / η, div_nonneg hK hη.le⟩ P :=
    ⟨(div_lt_one hη).2 (by dsimp [η] <;> linarith), LipschitzWith.of_dist_le_mul
      (expandingBieleckiPicard_dist_le a b k L T η ha hk hL hT hη F u₀ K hK hF)⟩
  have huP : Function.IsFixedPt P u' :=
    expandingBielecki_isFixedPt a b k L T η ha hk hL hT F u₀ u hu
  have hvQ : Function.IsFixedPt Q v' :=
    expandingBielecki_isFixedPt a b k L T η ha hk hL hT F v₀ v hv
  have hd : dist u' v' ≤ dist u₀ v₀ / (1 - K / η) := by
    apply hP.dist_fixedPoint_fixedPoint_of_dist_le' Q huP hvQ
    intro z
    apply (ContinuousMap.dist_le dist_nonneg).2
    intro t
    change dist
      (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT F (expandingTimeWeight T η z))))
      (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT F (expandingTimeWeight T η z)))) ≤ _
    rw [dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, ← map_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hfree : ‖expandingFreeStep a b k L t ha hk hL t.2.1 (u₀ - v₀)‖ ≤ dist u₀ v₀ := by
      apply (expandingFreeStep_norm_bound a b k L t ha hk hL t.2.1 _).trans
      rw [dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [t.2.1]))
    exact (mul_le_mul_of_nonneg_left hfree (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left dist_nonneg (Real.exp_le_one_iff.mpr (by
        nlinarith [t.2.1])))
  have hden : 1 - K / η = 1 / η := by
    apply (eq_div_iff hη.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul]
    dsimp [η]
    ring
  rw [hden, div_div_eq_mul_div, div_one] at hd
  have hout := expandingTimeWeight_dist_le T η hη.le u' v'
  have heq : dist u v ≤ Real.exp (η * T) * dist u' v' := by
    simpa only [u', v', expandingTimeWeight_cancel] using hout
  calc
    dist u v ≤ Real.exp (η * T) * dist u' v' := heq
    _ ≤ Real.exp (η * T) * (dist u₀ v₀ * η) :=
      mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    _ = _ := by dsimp [η] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfilePropagator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-slab propagator for the actual linearized profile

The solution operator is real-linear and bounded in the exact expanding
Sobolev coordinates. Its bound depends on the profile bound and elapsed
time, and is independent of the starting radius.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

section Trajectory

variable (a b k L T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ) (R : ℝ) (hR : 0 ≤ R)
  (q : C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ t, ‖q t‖ ≤ R)

local notation "F" => expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0

local notation "S" => expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq

theorem profile_history_zero : expandingReactionHistory T hT F 0 = fun _ => 0 := by
  funext τ
  let τ' := projIcc 0 T hT τ
  let l := expandingRadiusCurve L T hL
  let D : FourierL2 →L[ℝ] FourierL2 :=
    fderiv ℝ (expandingOddPower a k (l τ').1 ha ha1 hk (l τ').2 m) (q τ')
  change -Complex.I • D 0 + 0 = 0
  simp only [map_zero, smul_zero, add_zero]

theorem profile_history_add (u v : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingReactionHistory T hT F (u + v) = fun τ =>
      expandingReactionHistory T hT F u τ + expandingReactionHistory T hT F v τ := by
  funext τ
  let τ' := projIcc 0 T hT τ
  let l := expandingRadiusCurve L T hL
  let D : FourierL2 →L[ℝ] FourierL2 :=
    fderiv ℝ (expandingOddPower a k (l τ').1 ha ha1 hk (l τ').2 m) (q τ')
  change -Complex.I • D (u τ' + v τ') + 0 =
    (-Complex.I • D (u τ') + 0) + (-Complex.I • D (v τ') + 0)
  simp only [map_add, smul_add, add_zero]

theorem profile_history_smul (c : ℝ) (u : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingReactionHistory T hT F (c • u) = fun τ =>
      c • expandingReactionHistory T hT F u τ := by
  funext τ
  let τ' := projIcc 0 T hT τ
  let l := expandingRadiusCurve L T hL
  let D : FourierL2 →L[ℝ] FourierL2 :=
    fderiv ℝ (expandingOddPower a k (l τ').1 ha ha1 hk (l τ').2 m) (q τ')
  change -Complex.I • D (c • u τ') + 0 =
    c • (-Complex.I • D (u τ') + 0)
  simp only [map_smul, add_zero]
  exact smul_comm _ _ _

@[simp] theorem expandingProfileTrajectory_zero : S 0 = 0 := by
  symm
  apply expandingProfileTrajectory_unique a b k L T ha ha1 hk hL hT m R hR q hq
  intro t
  rw [profile_history_zero a k L T ha ha1 hk hL hT m q,
    expandingDuhamel_zero, map_zero, add_zero]
  rfl

theorem expandingProfileTrajectory_add (u₀ v₀ : FourierL2) : S (u₀ + v₀) = S u₀ + S v₀ := by
  symm
  apply expandingProfileTrajectory_unique a b k L T ha ha1 hk hL hT m R hR q hq
  intro t
  rw [profile_history_add a k L T ha ha1 hk hL hT m q,
    expandingDuhamel_add a b k L ha hk hL t _ _
      (continuous_expandingReactionHistory T hT F (S u₀)).continuousOn
      (continuous_expandingReactionHistory T hT F (S v₀)).continuousOn, map_add]
  change S u₀ t + S v₀ t = _
  rw [expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq u₀,
    expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq v₀]
  abel

theorem expandingProfileTrajectory_smul (c : ℝ) (u₀ : FourierL2) : S (c • u₀) = c • S u₀ := by
  symm
  apply expandingProfileTrajectory_unique a b k L T ha ha1 hk hL hT m R hR q hq
  intro t
  rw [profile_history_smul a k L T ha ha1 hk hL hT m q,
    expandingDuhamel_real_smul, ContinuousLinearMap.map_smul_of_tower]
  change c • S u₀ t = _
  rw [expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq u₀, smul_add]

end Trajectory

/-- One uniform growth rate yields bounded real-linear finite-slab propagators
for every permitted radius and bounded continuous profile. -/
theorem exists_expandingProfile_propagator (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
      (q : C(Icc (0 : ℝ) T, FourierL2)) (_hq : ∀ t, ‖q t‖ ≤ R),
      ∃ U : FourierL2 →L[ℝ] C(Icc (0 : ℝ) T, FourierL2),
        (∀ u₀ t, U u₀ t = expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
          expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0) (U u₀))) ∧
        ‖U‖ ≤ (K + 1) * Real.exp ((K + 1) * T) := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingProfileReaction_lipschitz a k ha ha1 hk m R hR
  refine ⟨K, hK, ?_⟩
  intro L T hL hT q hq
  let S := expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq
  let F := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0
  let A : FourierL2 →ₗ[ℝ] C(Icc (0 : ℝ) T, FourierL2) :=
    { toFun := S
      map_add' := expandingProfileTrajectory_add a b k L T ha ha1 hk hL hT m R hR q hq
      map_smul' := expandingProfileTrajectory_smul a b k L T ha ha1 hk hL hT m R hR q hq }
  have hC : 0 ≤ (K + 1) * Real.exp ((K + 1) * T) := by positivity
  have hA : ∀ u₀, ‖A u₀‖ ≤ (K + 1) * Real.exp ((K + 1) * T) * ‖u₀‖ := by
    intro u₀
    have h := expandingMildSolution_finiteSlab_initialData_bound a b k L T ha hk hL hT F
      u₀ 0 K hK (hbound T (expandingRadiusCurve L T hL) q 0 hq) (S u₀) (S 0)
      (expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq u₀)
      (expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq 0)
    simpa only [A, LinearMap.coe_mk, AddHom.coe_mk, S, expandingProfileTrajectory_zero, dist_zero_right] using h
  let U := A.mkContinuous ((K + 1) * Real.exp ((K + 1) * T)) hA
  refine ⟨U, ?_, LinearMap.mkContinuous_norm_le _ hC hA⟩
  exact expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileUniformBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The constructed propagator has one norm bound for every starting radius -/

namespace DefocusingNLS

theorem exists_expandingProfileTrajectory_bound (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
      (q : C(Set.Icc (0 : ℝ) T, FourierL2)) (hq : ∀ t, ‖q t‖ ≤ Q) (f : FourierL2),
      ‖expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f‖ ≤
        (K + 1) * Real.exp ((K + 1) * T) * ‖f‖ := by
  obtain ⟨K, hK, hb⟩ := exists_expandingProfile_propagator a b k ha ha1 hk m Q hQ
  refine ⟨K, hK, fun L T hL hT q hq f => ?_⟩
  obtain ⟨U, hU, hUb⟩ := hb L T hL hT q hq
  have he := expandingProfileTrajectory_unique a b k L T ha ha1 hk hL hT m Q hQ q hq f (U f) (hU f)
  rw [← he]
  exact (U.le_opNorm f).trans (mul_le_mul_of_nonneg_right hUb (norm_nonneg f))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileOperator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual finite-slab solution as a bounded real-linear operator -/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingProfileTrajectory

noncomputable def expandingProfileOperator (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) : FourierL2 →L[ℝ] C(Icc (0 : ℝ) T, FourierL2) :=
  let S := expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq
  let K := Classical.choose (exists_expandingProfileTrajectory_bound a b k ha ha1 hk m Q hQ)
  let A : FourierL2 →ₗ[ℝ] C(Icc (0 : ℝ) T, FourierL2) :=
    { toFun := S
      map_add' := expandingProfileTrajectory_add a b k L T ha ha1 hk hL hT m Q hQ q hq
      map_smul' := expandingProfileTrajectory_smul a b k L T ha ha1 hk hL hT m Q hQ q hq }
  A.mkContinuous ((K + 1) * Real.exp ((K + 1) * T))
    ((Classical.choose_spec (exists_expandingProfileTrajectory_bound a b k ha ha1 hk m Q hQ)).2
      L T hL hT q hq)

@[simp] theorem expandingProfileOperator_apply (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) (f : FourierL2) :
    expandingProfileOperator a b k L T ha ha1 hk hL hT m Q hQ q hq f =
      expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f := rfl

noncomputable def expandingProfileEndpoint (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) : FourierL2 →L[ℝ] FourierL2 :=
  (ContinuousMap.evalCLM (R := ℝ) ⟨T, hT, le_rfl⟩).comp
    (expandingProfileOperator a b k L T ha ha1 hk hL hT m Q hQ q hq)

@[simp] theorem expandingProfileEndpoint_apply (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) (f : FourierL2) :
    expandingProfileEndpoint a b k L T ha ha1 hk hL hT m Q hQ q hq f =
      expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f ⟨T, hT, le_rfl⟩ := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusStableBlocks
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Corrected finite frames and the stable torus endpoint blocks -/

open scoped SchwartzMap NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def torusEndpointRadius (T : ℝ≥0) (L : Radius) : Radius :=
  expandingRadiusCurve L.1 T L.2 ⟨T, T.2, le_rfl⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevPhase
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Unit-phase covariance of the Sobolev Schrödinger equation -/

open scoped ComplexConjugate

namespace DefocusingNLS

/-- Multiplication by a constant unit complex phase is an isometry. -/
noncomputable def sobolevPhase (c : Circle) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toFun f := (c : ℂ) • f
  map_add' f g := smul_add _ _ _
  map_smul' d f := by
    change (c : ℂ) • (d • f) = d • ((c : ℂ) • f)
    exact smul_comm _ _ _
  norm_map' f := by simp [norm_smul, Circle.norm_coe]

@[simp] theorem sobolevPhase_apply (c : Circle) (f : FourierL2) :
    sobolevPhase c f = (c : ℂ) • f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevComparison
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fixed expanding norm is equivalent to the usual Sobolev norm

The weight comparison at radius one identifies the expanding-space
solution with the standard Sobolev flow.
-/

namespace DefocusingNLS

theorem expandingSobolevWeightSq_one_le_standard (a k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (n : frequencyLattice) :
    expandingSobolevWeightSq a k 1 n ≤ 2 * (1 + ‖n‖ ^ 2) ^ k := by
  have hpow : ‖n‖ ^ (2 * k) = (‖n‖ ^ 2) ^ k := by
    simpa using Real.rpow_natCast_mul (norm_nonneg n) 2 k
  have hlo : (1 + ‖n‖ ^ 2) ^ (6 - a) ≤ (1 + ‖n‖ ^ 2) ^ k :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖n‖]) (by linarith)
  have hhi : (‖n‖ ^ 2) ^ k ≤ (1 + ‖n‖ ^ 2) ^ k :=
    Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
  simp only [expandingSobolevWeightSq, Real.one_rpow, one_mul, hpow]
  linarith

theorem standard_le_expandingSobolevWeightSq_one (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (n : frequencyLattice) :
    (1 + ‖n‖ ^ 2) ^ k ≤ 2 ^ k * expandingSobolevWeightSq a k 1 n := by
  have hpow : ‖n‖ ^ (2 * k) = (‖n‖ ^ 2) ^ k := by
    simpa using Real.rpow_natCast_mul (norm_nonneg n) 2 k
  have hnonneg : 0 ≤ (1 + ‖n‖ ^ 2) ^ (6 - a) := by positivity
  simp only [expandingSobolevWeightSq, Real.one_rpow, one_mul, hpow]
  by_cases hn : ‖n‖ ≤ 1
  · have hn2 : ‖n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg n]
    have hstd : (1 + ‖n‖ ^ 2) ^ k ≤ (2 : ℝ) ^ k :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hlo : 1 ≤ (1 + ‖n‖ ^ 2) ^ (6 - a) :=
      Real.one_le_rpow (by nlinarith [sq_nonneg ‖n‖]) (by linarith)
    exact hstd.trans (le_mul_of_one_le_right (by positivity)
      (hlo.trans (le_add_of_nonneg_right (by positivity))))
  · have hn2 : 1 ≤ ‖n‖ ^ 2 := by nlinarith [norm_nonneg n]
    calc
      (1 + ‖n‖ ^ 2) ^ k ≤ (2 * ‖n‖ ^ 2) ^ k :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = 2 ^ k * (‖n‖ ^ 2) ^ k := Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ ≤ 2 ^ k * ((1 + ‖n‖ ^ 2) ^ (6 - a) + (‖n‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnonneg) (by positivity)

theorem sqrt_standard_power (k : ℝ) (n : frequencyLattice) :
    Real.sqrt ((1 + ‖n‖ ^ 2) ^ k) = (1 + ‖n‖ ^ 2) ^ (k / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

theorem expandingSobolevWeight_one_le_standard (a k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (n : frequencyLattice) :
    expandingSobolevWeight a k 1 n ≤
      ((2 * Real.pi) ^ 6 * Real.sqrt 2) * (1 + ‖n‖ ^ 2) ^ (k / 2) := by
  have h := Real.sqrt_le_sqrt (expandingSobolevWeightSq_one_le_standard a k ha hk n)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), sqrt_standard_power] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by
    ring)

theorem standard_le_expandingSobolevWeight_one (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (n : frequencyLattice) :
    (1 + ‖n‖ ^ 2) ^ (k / 2) ≤
      ((2 * Real.pi) ^ 6)⁻¹ * Real.sqrt (2 ^ k) * expandingSobolevWeight a k 1 n := by
  have h := Real.sqrt_le_sqrt (standard_le_expandingSobolevWeightSq_one a k ha1 hk n)
  rw [sqrt_standard_power, Real.sqrt_mul (by positivity)] at h
  calc
    _ ≤ Real.sqrt (2 ^ k) * Real.sqrt (expandingSobolevWeightSq a k 1 n) := h
    _ = _ := by
      unfold expandingSobolevWeight
      have hp : (2 * Real.pi) ^ 6 ≠ 0 := by positivity
      field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevEquiv
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Coefficient-preserving identification of fixed expanding and Sobolev norms -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def boundedRealDiagonalVector (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ c) (f : FourierL2) : FourierL2 :=
  ⟨fun n => (w n : ℂ) * f n, by
    apply (lp.memℓp (c • f)).mono'
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, abs_of_nonneg (hw n).1, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hw n).2 (norm_nonneg _)⟩

theorem boundedRealDiagonalVector_norm_le (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ c) (f : FourierL2) :
    ‖boundedRealDiagonalVector c hc w hw f‖ ≤ c * ‖f‖ := by
  calc
    _ ≤ ‖c • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(w n : ℂ) * f n‖ ≤ ‖c • f n‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw n).1,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hw n).2 (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

noncomputable def boundedRealDiagonal (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ c) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := boundedRealDiagonalVector c hc w hw
      map_add' := by
        intro f g
        ext n
        change (w n : ℂ) * (f n + g n) = (w n : ℂ) * f n + (w n : ℂ) * g n
        ring
      map_smul' := by
        intro z f
        ext n
        change (w n : ℂ) * (z * f n) = z * ((w n : ℂ) * f n)
        ring }
    c (boundedRealDiagonalVector_norm_le c hc w hw)

theorem standardSobolevWeight_pos (k : ℝ) (n : frequencyLattice) :
    0 < standardSobolevWeight k n := Real.rpow_pos_of_pos (by positivity) _

noncomputable def expandingToSobolevRatio (a k : ℝ) (n : frequencyLattice) : ℝ :=
  standardSobolevWeight k n / expandingSobolevWeight a k 1 n

noncomputable def sobolevToExpandingRatio (a k : ℝ) (n : frequencyLattice) : ℝ :=
  expandingSobolevWeight a k 1 n / standardSobolevWeight k n

theorem expandingToSobolevRatio_bounds (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (n : frequencyLattice) :
    0 ≤ expandingToSobolevRatio a k n ∧
      expandingToSobolevRatio a k n ≤ ((2 * Real.pi) ^ 6)⁻¹ * Real.sqrt (2 ^ k) := by
  constructor
  · exact (div_pos (standardSobolevWeight_pos k n)
      (expandingSobolevWeight_pos a k 1 le_rfl n)).le
  · apply (div_le_iff₀ (expandingSobolevWeight_pos a k 1 le_rfl n)).mpr
    exact standard_le_expandingSobolevWeight_one a k ha1 hk n

theorem sobolevToExpandingRatio_bounds (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (n : frequencyLattice) :
    0 ≤ sobolevToExpandingRatio a k n ∧
      sobolevToExpandingRatio a k n ≤ (2 * Real.pi) ^ 6 * Real.sqrt 2 := by
  constructor
  · exact (div_pos (expandingSobolevWeight_pos a k 1 le_rfl n)
      (standardSobolevWeight_pos k n)).le
  · apply (div_le_iff₀ (standardSobolevWeight_pos k n)).mpr
    exact expandingSobolevWeight_one_le_standard a k ha hk n

/-- The physical Fourier coefficients are unchanged; only their weights change. -/
noncomputable def expandingToSobolev (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    FourierL2 →L[ℂ] FourierL2 :=
  boundedRealDiagonal (((2 * Real.pi) ^ 6)⁻¹ * Real.sqrt (2 ^ k)) (by positivity)
    (expandingToSobolevRatio a k) (expandingToSobolevRatio_bounds a k ha1 hk)

noncomputable def sobolevToExpanding (a k : ℝ) (ha : 0 < a) (hk : 8 < k) :
    FourierL2 →L[ℂ] FourierL2 :=
  boundedRealDiagonal ((2 * Real.pi) ^ 6 * Real.sqrt 2) (by positivity)
    (sobolevToExpandingRatio a k) (sobolevToExpandingRatio_bounds a k ha hk)

@[simp] theorem expandingToSobolev_apply (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : FourierL2) (n : frequencyLattice) :
    expandingToSobolev a k ha1 hk f n = (expandingToSobolevRatio a k n : ℂ) * f n := rfl

@[simp] theorem sobolevToExpanding_apply (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (f : FourierL2) (n : frequencyLattice) :
    sobolevToExpanding a k ha hk f n = (sobolevToExpandingRatio a k n : ℂ) * f n := rfl

theorem sobolevToExpanding_expandingToSobolev (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : FourierL2) :
    sobolevToExpanding a k ha hk (expandingToSobolev a k ha1 hk f) = f := by
  ext n
  simp only [sobolevToExpanding_apply, expandingToSobolev_apply,
    sobolevToExpandingRatio, expandingToSobolevRatio, Complex.ofReal_div]
  have hs : (standardSobolevWeight k n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (standardSobolevWeight_pos k n).ne'
  have he : (expandingSobolevWeight a k 1 n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne'
  field_simp

theorem expandingToSobolev_sobolevToExpanding (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : FourierL2) :
    expandingToSobolev a k ha1 hk (sobolevToExpanding a k ha hk f) = f := by
  ext n
  simp only [sobolevToExpanding_apply, expandingToSobolev_apply,
    sobolevToExpandingRatio, expandingToSobolevRatio, Complex.ofReal_div]
  have hs : (standardSobolevWeight k n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (standardSobolevWeight_pos k n).ne'
  have he : (expandingSobolevWeight a k 1 n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne'
  field_simp

noncomputable def expandingSobolevEquiv (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : FourierL2 ≃L[ℂ] FourierL2 where
  toLinearEquiv :=
    { toLinearMap := (expandingToSobolev a k ha1 hk).toLinearMap
      invFun := sobolevToExpanding a k ha hk
      left_inv := sobolevToExpanding_expandingToSobolev a k ha ha1 hk
      right_inv := expandingToSobolev_sobolevToExpanding a k ha ha1 hk }
  continuous_toFun := (expandingToSobolev a k ha1 hk).continuous
  continuous_invFun := (sobolevToExpanding a k ha hk).continuous

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact homogeneous scaling for the dyadic profile-membership estimate -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousDilation (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  ((homogeneousFrequencyEmbedding a k ha ha1 hk).comp
    (homogeneousFourierDilation a R (by linarith))).toLinearMap.extendOfNorm
      (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Quantitative Schwartz sampling bounds

The constant is independent of both the expanding scale and the Schwartz
kernel.  Dependence on the kernel is isolated in two weighted decay bounds.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartz_scaledLattice_l2_bound_of_decay (K : 𝓢(E, ℂ))
    (D : ℝ) (_hD : 0 ≤ D)
    (hb : ∀ x : E, (1 + ‖x‖) ^ (12 : ℕ) * ‖K x‖ ≤ D)
    (L : ℝ) (hL : 1 ≤ L) :
    Summable (fun n : frequencyLattice => ‖K (L⁻¹ • (n : E))‖ ^ 2) ∧
      (∑' n : frequencyLattice, ‖K (L⁻¹ • (n : E))‖ ^ 2) ≤
        D ^ 2 * (1 + 2 * Real.pi) ^ (12 : ℕ) * L ^ (12 : ℕ) := by
  have hdecay (x : E) :
      ‖K x‖ ^ 2 ≤ D ^ 2 * ((1 + ‖x‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
    have hw : (1 + ‖x‖ ^ 2) ^ 6 ≤ (1 + ‖x‖) ^ 12 := by
      calc
        _ ≤ ((1 + ‖x‖) ^ 2) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) _
        _ = _ := by ring
    have he := (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (hb x)
    have hs := pow_le_pow_left₀
      (by positivity : 0 ≤ (1 + ‖x‖ ^ 2) ^ 6 * ‖K x‖) he 2
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ (12 : ℕ))).mpr
    nlinarith [show ((1 + ‖x‖ ^ 2) ^ 6 * ‖K x‖) ^ 2 =
      ‖K x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (12 : ℕ) by ring]
  obtain ⟨hs, hsum⟩ := scaledRadialKernel_sum L hL
  have hmajor := hs.mul_left (D ^ 2)
  have hS : Summable (fun n : frequencyLattice => ‖K (L⁻¹ • (n : E))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => hdecay _) hmajor
  refine ⟨hS, ?_⟩
  calc
    _ ≤ ∑' n : frequencyLattice,
        D ^ 2 * ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ :=
      hS.tsum_le_tsum (fun n => hdecay _) hmajor
    _ = D ^ 2 * ∑' n : frequencyLattice,
        ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ := tsum_mul_left
    _ ≤ D ^ 2 * (((1 + 2 * Real.pi) * L) ^ (12 : ℕ)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg D)
    _ = _ := by rw [mul_pow]; ring

theorem weightedSchwartz_scaledLattice_bound_of_decay (s : ℝ) (K : 𝓢(E, ℂ))
    (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ x : E, (1 + ‖x‖) ^ (12 : ℕ) * ‖weightedSchwartzKernel s K x‖ ≤ D)
    (L : ℝ) (hL : 1 ≤ L) :
    Summable (fun n : frequencyLattice =>
      (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ s * ‖K (L⁻¹ • (n : E))‖ ^ 2) ∧
      (∑' n : frequencyLattice,
        (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ s * ‖K (L⁻¹ • (n : E))‖ ^ 2) ≤
        D ^ 2 * (1 + 2 * Real.pi) ^ (12 : ℕ) * L ^ (12 : ℕ) := by
  have he (x : E) : ‖weightedSchwartzKernel s K x‖ ^ 2 =
      (1 + ‖x‖ ^ 2) ^ s * ‖K x‖ ^ 2 := by
    rw [weightedSchwartzKernel_norm, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  simpa only [he] using
    schwartz_scaledLattice_l2_bound_of_decay (weightedSchwartzKernel s K) D hD hb L hL

theorem schwartzTorusSample_norm_le_of_weighted_decay (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (K : 𝓢(E, ℂ)) (D : ℝ) (hD : 0 ≤ D)
    (hb : ∀ s ∈ ({6 - a, k} : Set ℝ), ∀ x : E,
      (1 + ‖x‖) ^ (12 : ℕ) * ‖weightedSchwartzKernel s K x‖ ≤ D)
    (L : ℝ) (hL : 1 ≤ L) :
    ‖schwartzTorusSample a k L ha1 hk hL K‖ ≤
      Real.sqrt (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (1 + 2 * Real.pi) ^ (12 : ℕ)) * D := by
  have hLp : 0 < L := by linarith
  obtain ⟨hs₀, hb₀⟩ := weightedSchwartz_scaledLattice_bound_of_decay
    (6 - a) K D hD (hb _ (by simp)) L hL
  obtain ⟨hs₁, hb₁⟩ := weightedSchwartz_scaledLattice_bound_of_decay
    k K D hD (hb _ (by simp)) L hL
  let g : frequencyLattice → ℝ := fun n =>
    (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ (6 - a) * ‖K (L⁻¹ • (n : E))‖ ^ 2 +
      (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ k * ‖K (L⁻¹ • (n : E))‖ ^ 2
  have hgs : Summable g := hs₀.add hs₁
  have hgb : (∑' n, g n) ≤
      2 * D ^ 2 * (1 + 2 * Real.pi) ^ (12 : ℕ) * L ^ (12 : ℕ) := by
    dsimp only [g]
    rw [hs₀.tsum_add hs₁]
    linarith
  have hdensity (n : frequencyLattice) :
      (L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * k) ≤
        (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ (6 - a) +
          (1 + ‖L⁻¹ • (n : E)‖ ^ 2) ^ k := by
    have hn : ‖(L⁻¹ : ℝ) • (n : E)‖ = ‖n‖ / L := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLp, div_eq_inv_mul,
        Submodule.norm_coe]
    rw [hn]
    apply add_le_add
    · exact Real.rpow_le_rpow (by positivity)
        (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos (z := -2) hL (by norm_num))
          le_rfl) (by linarith)
    · calc
        _ = ((‖n‖ / L) ^ (2 : ℕ)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        _ ≤ (1 + (‖n‖ / L) ^ (2 : ℕ)) ^ k :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hmajor (n : frequencyLattice) :
      ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2 ≤
        ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * g n := by
    rw [weightedSchwartzLatticeCoefficient_norm_sq a k L hL]
    have h := mul_le_mul_of_nonneg_right (hdensity n)
      (sq_nonneg ‖K ((L⁻¹ : ℝ) • (n : E))‖)
    simpa only [g, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmajor
    (hgs.mul_left (((2 * Real.pi * L) ^ (12 : ℕ))⁻¹))
  have hsum : (∑' n, ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2) ≤
      (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * (1 + 2 * Real.pi) ^ (12 : ℕ)) * D ^ 2 := by
    calc
      _ ≤ ∑' n, ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * g n :=
        hs.tsum_le_tsum hmajor (hgs.mul_left _)
      _ = ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * ∑' n, g n := tsum_mul_left
      _ ≤ ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ *
          (2 * D ^ 2 * (1 + 2 * Real.pi) ^ (12 : ℕ) * L ^ (12 : ℕ)) :=
        mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = _ := by rw [mul_pow]; field_simp
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (schwartzTorusSample a k L ha1 hk hL K)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  change ‖schwartzTorusSample a k L ha1 hk hL K‖ ^ 2 =
    (∑' n, ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2) at hn
  have hc : 0 ≤ 2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
      (1 + 2 * Real.pi) ^ (12 : ℕ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hD)).mp
  rw [mul_pow, Real.sq_sqrt hc, hn]
  exact hsum

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingJetBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem exists_schwartzTorusSample_physicalJet_bound (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ∀ (L : ℝ) (hL : 1 ≤ L),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ)‖ ≤ C * D := by
  let W (s : ℝ) : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x : E => (1 + ‖x‖ ^ 2) ^ (s / 2))
  let T₀ := (W (6 - a)).comp (radianFourierCLM.restrictScalars ℝ)
  let T₁ := (W k).comp (radianFourierCLM.restrictScalars ℝ)
  let q : Seminorm ℝ 𝓢(E, ℂ) :=
    samplingDecaySeminorm.comp T₀.toLinearMap + samplingDecaySeminorm.comp T₁.toLinearMap
  have hq : Continuous q :=
    (samplingDecaySeminorm_continuous.comp T₀.continuous).add
      (samplingDecaySeminorm_continuous.comp T₁.continuous)
  obtain ⟨S, C, _, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E ℂ) q hq
  let N := S.sup (fun p : ℕ × ℕ => max p.1 p.2)
  let B := Real.sqrt (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
    (1 + 2 * Real.pi) ^ (12 : ℕ))
  refine ⟨N, B * 2 ^ (12 : ℕ) * C, by dsimp [B] <;> positivity, ?_⟩
  intro ψ D hD hjet L hL
  have hsemi : ∀ p ∈ S, schwartzSeminormFamily ℝ E ℂ p ψ ≤ D := by
    intro p hp
    have hpN : max p.1 p.2 ≤ N :=
      Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hp
    have hi : p.1 ≤ N := (le_max_left _ _).trans hpN
    have hn : p.2 ≤ N := (le_max_right _ _).trans hpN
    apply SchwartzMap.seminorm_le_bound ℝ p.1 p.2 ψ hD
    intro x
    have hweight : ‖x‖ ^ p.1 ≤ (1 + ‖x‖) ^ N := by
      calc
        _ ≤ (1 + ‖x‖) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hi
    exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (hjet p.2 hn x)
  have hsup : S.sup (schwartzSeminormFamily ℝ E ℂ) ψ ≤ D :=
    Seminorm.finset_sup_apply_le hD hsemi
  have hqD : q ψ ≤ C * D :=
    (hC ψ).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
  have hb : ∀ s ∈ ({6 - a, k} : Set ℝ), ∀ x : E,
      (1 + ‖x‖) ^ (12 : ℕ) *
        ‖weightedSchwartzKernel s (radianFourierKernel ψ) x‖ ≤
          2 ^ (12 : ℕ) * ((C : ℝ) * D) := by
    intro s hs x
    have hsbound : samplingDecaySeminorm
        (weightedSchwartzKernel s (radianFourierKernel ψ)) ≤ q ψ := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · change samplingDecaySeminorm (T₀ ψ) ≤
          samplingDecaySeminorm (T₀ ψ) + samplingDecaySeminorm (T₁ ψ)
        exact le_add_of_nonneg_right (apply_nonneg _ _)
      · change samplingDecaySeminorm (T₁ ψ) ≤
          samplingDecaySeminorm (T₀ ψ) + samplingDecaySeminorm (T₁ ψ)
        exact le_add_of_nonneg_left (apply_nonneg _ _)
    exact (decay_le_samplingDecaySeminorm _ x).trans
      (mul_le_mul_of_nonneg_left (hsbound.trans hqD) (by positivity))
  have h := schwartzTorusSample_norm_le_of_weighted_decay a k ha1 hk
    (radianFourierKernel ψ) (2 ^ (12 : ℕ) * ((C : ℝ) * D)) (by positivity) hb L hL
  dsimp only [B] at ⊢
  convert h using 1 <;> first | rfl | ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingDilation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact dilation of the sampled expanding-torus vector

An annulus of physical radius R is sampled at effective period L/R.  The
canonical scale transfer gives exactly the decay factor R^(-a) for 1 ≤ R ≤ L.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzLatticeCoefficient_homogeneousDilation (a R L : ℝ)
    (hR : 0 < R) (hL : 0 < L) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    schwartzLatticeCoefficient L (homogeneousFourierDilation a R hR K) n =
      (R ^ (-2 * a) : ℝ) * schwartzLatticeCoefficient (L / R) K n := by
  have harg : R • (L⁻¹ • (n : E)) = (L / R)⁻¹ • (n : E) := by
    rw [smul_smul]
    congr 1
    field_simp
  have hp : R ^ (12 - 2 * a) = R ^ (12 : ℕ) * R ^ (-2 * a) := by
    calc
      _ = R ^ (12 : ℝ) * R ^ (-2 * a) := by
        rw [← Real.rpow_add hR]
        congr 1
        ring
      _ = _ := by norm_num
  have hc : ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * R ^ (12 - 2 * a) =
      R ^ (-2 * a) * ((2 * Real.pi * (L / R)) ^ (12 : ℕ))⁻¹ := by
    rw [hp]
    field_simp
  simp only [schwartzLatticeCoefficient, homogeneousFourierDilation_apply, harg]
  calc
    _ = (((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * R ^ (12 - 2 * a) : ℝ) *
        K ((L / R)⁻¹ • (n : E)) := by push_cast <;> ring
    _ = _ := by rw [hc]; push_cast <;> ring

theorem schwartzTorusSample_homogeneousDilation (a k R L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hR : 1 ≤ R) (hRL : R ≤ L) (K : 𝓢(E, ℂ)) :
    schwartzTorusSample a k L ha1 hk (hR.trans hRL)
        (homogeneousFourierDilation a R (by linarith) K) =
      (R ^ (-2 * a) : ℝ) •
        expandingScaleTransfer a k (L / R) L ha hk
          ((le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hRL))
          (div_le_self (by linarith : 0 ≤ L) hR)
          (schwartzTorusSample a k (L / R) ha1 hk
            ((le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hRL)) K) := by
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  ext n
  change (expandingSobolevWeight a k L n : ℂ) *
      schwartzLatticeCoefficient L (homogeneousFourierDilation a R hRp K) n =
    (R ^ (-2 * a) : ℝ) •
      ((expandingScaleRatio a k (L / R) L n : ℂ) *
        ((expandingSobolevWeight a k (L / R) n : ℂ) *
          schwartzLatticeCoefficient (L / R) K n))
  rw [schwartzLatticeCoefficient_homogeneousDilation a R L hRp hLp]
  simp only [Complex.real_smul, expandingScaleRatio, Complex.ofReal_div]
  have hw : (expandingSobolevWeight a k (L / R) n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k (L / R) hLR n).ne'
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply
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

theorem radianFourierKernel_schwartzPhysicalDilation (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) :
    radianFourierKernel (schwartzPhysicalDilation a R hR ψ) =
      homogeneousFourierDilation a R hR (radianFourierKernel ψ) := by
  ext ξ
  rw [radianFourierKernel_apply, homogeneousFourierDilation_apply,
    radianFourierKernel_apply]
  have hf : (schwartzPhysicalDilation a R hR ψ : E → ℂ) =
      ((R ^ (-2 * a) : ℝ) : ℂ) • (fun y => ψ (R⁻¹ • y)) := by
    funext y
    exact schwartzPhysicalDilation_apply a R hR ψ y
  rw [hf, radianFourierIntegral_smul, Pi.smul_apply, radianFourier_dilation R hR]
  have hp : R ^ (-2 * a) * R ^ (12 : ℕ) = R ^ (12 - 2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    norm_num
    ring
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← mul_assoc, ← Complex.ofReal_mul, hp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete smooth dyadic partition in twelve dimensions -/

open Filter
open scoped SchwartzMap Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousCoreCutoff : 𝓢(E, ℂ) :=
  (homogeneousCoreBump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp homogeneousCoreBump.contDiff)

@[simp] theorem homogeneousCoreCutoff_apply (x : E) :
    homogeneousCoreCutoff x = (homogeneousCoreBump x : ℂ) := rfl

noncomputable def homogeneousHalfScale : E ≃L[ℝ] E :=
  (Units.mk0 (1 / 2 : ℝ) (by norm_num)) • ContinuousLinearEquiv.refl ℝ E

@[simp] theorem homogeneousHalfScale_apply (x : E) :
    homogeneousHalfScale x = (1 / 2 : ℝ) • x := rfl

noncomputable def homogeneousAnnulusCutoff : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ homogeneousHalfScale homogeneousCoreCutoff -
    homogeneousCoreCutoff

@[simp] theorem homogeneousAnnulusCutoff_apply (x : E) :
    homogeneousAnnulusCutoff x = homogeneousCoreCutoff ((1 / 2 : ℝ) • x) -
      homogeneousCoreCutoff x := by
  simp [homogeneousAnnulusCutoff]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous sampling at a fixed period

The finite-jet estimate gives a continuous linear sampling map.  Combining it
with the exact dilation identity handles families at a changing physical scale.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem physicalSampling_seminorm_bound (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) :
    ∃ (S : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ (L : ℝ) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)),
        ‖physicalSchwartzTorusSamplingLinear a k L ha1 hk hL ψ‖ ≤
          C * S.sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨Finset.Iic (N, N), C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro L hL ψ
  have hj (n : ℕ) (hn : n ≤ N) (x : E) :
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤
        2 ^ N * (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ E ℂ) ψ := by
    exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
      (m := (N, N)) (k := N) (n := n) le_rfl hn ψ x
  have h := hb ψ
    (2 ^ N * (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ E ℂ) ψ)
    (by positivity) hj L hL
  simpa only [physicalSchwartzTorusSamplingLinear_apply, mul_assoc] using h

noncomputable def physicalSchwartzTorusSamplingCLM (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) : 𝓢(E, ℂ) →L[ℂ] FourierL2 :=
  SchwartzMap.mkCLMtoNormedSpace
    (physicalSchwartzTorusSamplingLinear a k L ha1 hk hL)
    (fun ψ φ => map_add (physicalSchwartzTorusSamplingLinear a k L ha1 hk hL) ψ φ)
    (fun c ψ => by
      exact map_smul (physicalSchwartzTorusSamplingLinear a k L ha1 hk hL) c ψ) (by
      obtain ⟨S, C, hC, hb⟩ := physicalSampling_seminorm_bound a k ha1 hk
      exact ⟨S, C, hC, hb L hL⟩)

@[simp] theorem physicalSchwartzTorusSamplingCLM_apply (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) :
    physicalSchwartzTorusSamplingCLM a k L ha1 hk hL ψ =
      schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ) := rfl

/-- Changing period is reduced to period one after the physical dilation. -/
theorem continuous_dilatedPhysicalSampling {P : Type*} [TopologicalSpace P]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (ψ : P → 𝓢(E, ℂ)) (hψ : Continuous ψ) :
    Continuous (fun t => schwartzTorusSample a k (L t).1 ha1 hk (L t).2
      (radianFourierKernel
        (schwartzPhysicalDilation a (L t).1
          (lt_of_lt_of_le zero_lt_one (L t).2) (ψ t)))) := by
  have he (t : P) :
      schwartzTorusSample a k (L t).1 ha1 hk (L t).2
        (radianFourierKernel (schwartzPhysicalDilation a (L t).1
          (lt_of_lt_of_le zero_lt_one (L t).2) (ψ t))) =
      ((L t).1 ^ (-2 * a) : ℝ) •
        (expandingScaleTransfer a k 1 (L t).1 ha hk le_rfl (L t).2
          (physicalSchwartzTorusSamplingCLM a k 1 ha1 hk le_rfl (ψ t))) := by
    rw [radianFourierKernel_schwartzPhysicalDilation,
      schwartzTorusSample_homogeneousDilation a k (L t).1 (L t).1 ha ha1 hk
        (L t).2 le_rfl]
    simp only [div_self (ne_of_gt (lt_of_lt_of_le zero_lt_one (L t).2)),
      physicalSchwartzTorusSamplingCLM_apply]
  simp_rw [he]
  have hc : Continuous (fun t => (L t).1 ^ (-2 * a)) :=
    (continuous_subtype_val.comp hL).rpow_const
      (fun t => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (L t).2)))
  exact hc.smul (((continuous_expandingScaleTransfer_from_one a k ha hk).comp hL).clm_apply
    ((physicalSchwartzTorusSamplingCLM a k 1 ha1 hk le_rfl).continuous.comp hψ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFamilyContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

/-- The actual cutoff-profile sample varies continuously with the physical radius. -/
theorem continuous_cutoffProfile_sample (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (hχ : HasCompactSupport (χ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : Scale => schwartzTorusSample a k L.1 ha1 hk L.2
      (radianFourierKernel
        (cutoffProfileSchwartz L.1 (lt_of_lt_of_le zero_lt_one L.2) χ hχ Q hQ))) := by
  have he (L : Scale) :
      cutoffProfileSchwartz L.1 (lt_of_lt_of_le zero_lt_one L.2) χ hχ Q hQ =
      schwartzPhysicalDilation a L.1 (lt_of_lt_of_le zero_lt_one L.2)
        (normalizedCompactProfile a χ hχ Q hQ L) := by
    ext x
    rw [cutoffProfileSchwartz_apply, schwartzPhysicalDilation_apply,
      normalizedCompactProfile_apply, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one L.2)), one_smul]
    have hp : L.1 ^ (-2 * a) * L.1 ^ (2 * a) = 1 := by
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one L.2)]
      simp
    symm
    calc
      _ = (L.1 ^ (-2 * a) * L.1 ^ (2 * a) : ℝ) *
          (χ (L.1⁻¹ • x) * Q x) := by push_cast <;> ring
      _ = _ := by rw [hp]; simp
  simp_rw [he]
  exact continuous_dilatedPhysicalSampling a k ha ha1 hk id continuous_id
    (normalizedCompactProfile a χ hχ Q hQ)
    (continuous_normalizedCompactProfile a χ hχ Q hQ)

/-- The exact PDE residual is a continuous forcing path in the sampled Hilbert model. -/
theorem continuous_cutoffResidual_sample (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : Scale => schwartzTorusSample a k L.1 ha1 hk L.2
      (radianFourierKernel (cutoffResidualSchwartz χ hχ hχone hχzero a L.1
        (lt_of_lt_of_le zero_lt_one L.2) m Q hQ))) := by
  have he (L : Scale) :
      schwartzTorusSample a k L.1 ha1 hk L.2
        (radianFourierKernel (cutoffResidualSchwartz χ hχ hχone hχzero a L.1
          (lt_of_lt_of_le zero_lt_one L.2) m Q hQ)) =
      ((L.1 ^ (-2 : ℝ) : ℝ) : ℂ) • schwartzTorusSample a k L.1 ha1 hk L.2
        (radianFourierKernel (schwartzPhysicalDilation a L.1
          (lt_of_lt_of_le zero_lt_one L.2)
          (normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L.1 m Q hQ))) := by
    exact map_smul (physicalSchwartzTorusSamplingLinear a k L.1 ha1 hk L.2)
      ((L.1 ^ (-2 : ℝ) : ℝ) : ℂ) _
  simp_rw [he]
  exact (Complex.continuous_ofReal.comp (continuous_scale_rpow (-2))).smul
    (continuous_dilatedPhysicalSampling a k ha ha1 hk id continuous_id _
      (continuous_normalizedCutoffResidualSchwartz χ hχ hχone hχzero a m Q hQ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffMovingPath
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual cutoff profiles and residuals along the expanding radius

The sampled profile and its exact PDE residual are continuous histories on
any finite time slab.  The residual decay retains the starting-scale factor.
-/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def sampledCutoffProfilePath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : C(Icc (0 : ℝ) T, FourierL2) :=
  (⟨fun R : {R : ℝ // 1 ≤ R} => schwartzTorusSample a k R.1 ha1 hk R.2
      (radianFourierKernel (cutoffProfileSchwartz R.1
        (lt_of_lt_of_le zero_lt_one R.2) χ hχ Q hQ)),
    continuous_cutoffProfile_sample a k ha ha1 hk χ hχ Q hQ⟩ :
      C({R : ℝ // 1 ≤ R}, FourierL2)).comp (expandingRadiusCurve L T hL)

noncomputable def sampledCutoffResidualPath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : C(Icc (0 : ℝ) T, FourierL2) :=
  (⟨fun R : {R : ℝ // 1 ≤ R} => schwartzTorusSample a k R.1 ha1 hk R.2
      (radianFourierKernel (cutoffResidualSchwartz χ hχ hχone hχzero a R.1
        (lt_of_lt_of_le zero_lt_one R.2) m Q hQ)),
    continuous_cutoffResidual_sample a k ha ha1 hk χ hχ hχone hχzero m Q hQ⟩ :
      C({R : ℝ // 1 ≤ R}, FourierL2)).comp (expandingRadiusCurve L T hL)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Derivative symbols for the manuscript's radian Fourier transform -/

open scoped SchwartzMap FourierTransform RealInnerProductSpace Laplacian LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_lineDeriv (ψ : 𝓢(E, ℂ)) (v ξ : E) :
    radianFourierKernel (∂_{v} ψ) ξ =
      (inner ℝ ξ v : ℂ) * Complex.I * radianFourierKernel ψ ξ := by
  have hi : (fun x : E => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  change (𝓕 (∂_{v} ψ) : 𝓢(E, ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
    (inner ℝ ξ v : ℂ) * Complex.I * (𝓕 ψ : 𝓢(E, ℂ)) ((2 * Real.pi)⁻¹ • ξ)
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hi,
    Complex.real_smul, real_inner_smul_left, smul_eq_mul]
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFourierDefect
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier transform of the normalized cutoff defect -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def physicalSchwartzCoefficient (L : ℝ) (n : frequencyLattice) :
    𝓢(E, ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := schwartzLatticeCoefficient L (radianFourierKernel ψ) n
  map_add' ψ φ := by
    change (((2 * Real.pi * L) ^ 12)⁻¹ : ℝ) *
      (radianFourierCLM (ψ + φ)) (L⁻¹ • (n : E)) =
        (((2 * Real.pi * L) ^ 12)⁻¹ : ℝ) * (radianFourierCLM ψ) (L⁻¹ • (n : E)) +
        (((2 * Real.pi * L) ^ 12)⁻¹ : ℝ) * (radianFourierCLM φ) (L⁻¹ • (n : E))
    rw [map_add]
    simp only [add_apply, mul_add]
  map_smul' c ψ := by
    change (((2 * Real.pi * L) ^ 12)⁻¹ : ℝ) *
      (radianFourierCLM (c • ψ)) (L⁻¹ • (n : E)) =
        c * ((((2 * Real.pi * L) ^ 12)⁻¹ : ℝ) * (radianFourierCLM ψ) (L⁻¹ • (n : E)))
    rw [map_smul radianFourierCLM]
    simp only [smul_apply, smul_eq_mul]
    ring

@[simp] theorem physicalSchwartzCoefficient_apply (L : ℝ) (n : frequencyLattice)
    (ψ : 𝓢(E, ℂ)) :
    physicalSchwartzCoefficient L n ψ =
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBlowupObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Point observations of the actual similarity perturbation

The center of the sampled cutoff profile equals `Q 0` exactly.  The uniform
expanding-space evaluation bound therefore transfers norm decay to the
pointwise convergence required by the manuscript's final blowup statement.
-/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

theorem expandingInverseTransfer_function (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (f : FourierL2) :
    expandingTorusFunction a k 1 (expandingInverseTransfer a k R ha hk hR f) =
      expandingTorusFunction a k R f := by
  have he : expandingScaleTransfer a k 1 R ha hk le_rfl hR
      (expandingInverseTransfer a k R ha hk hR f) = f :=
    congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A f)
      (expandingWeightUnit a k R ha hk hR).val_inv
  have h := expandingScaleTransfer_function a k 1 R ha ha1 hk le_rfl hR
    (expandingInverseTransfer a k R ha hk hR f)
  rw [he] at h
  exact h.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusCoordinateData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous linear data retaining the original torus coordinate map -/

open scoped NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def HasContinuousTorusCoordinateData (T : ℝ≥0) (A : Radius → FourierL2 →L[ℝ] FourierL2)
    (κ : Radius → FourierL2 →L[ℝ] F) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ,
    ∃ ζ : Radius → F →L[ℝ] FourierL2,
    let π := fun L => K • κ L
    ∃ D R : F →L[ℝ] F, (∀ v, D (R v) = v) ∧ ‖R‖ ≤ 1 ∧
      (∀ L : Radius, L₀ ≤ L.1 → ∀ v, π L (ζ L v) = v) ∧
      (∀ L : Radius, L₀ ≤ L.1 →
        ‖ζ L‖ ≤ 1 ∧ ‖π L‖ ≤ C ∧ ‖stableFrameProjection (ζ L) (π L)‖ ≤ C ∧
        ‖stableProjectedBlock (ζ L) (ζ (torusEndpointRadius T L))
          (π L) (π (torusEndpointRadius T L)) (A L)‖ ≤ 1 / 8 ∧
        ‖stableMixedBlock (ζ L) (ζ (torusEndpointRadius T L))
          (π (torusEndpointRadius T L)) (A L)‖ ≤ 1 / 16) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℝ, L₀ ≤ Lε ∧ ∀ L : Radius, Lε ≤ L.1 →
        ‖(π (torusEndpointRadius T L)).comp (A L) - D.comp (π L)‖ ≤ ε) ∧
      ContinuousOn ζ {L : Radius | L₀ ≤ L.1} ∧
      Continuous (fun p : Radius × FourierL2 => π p.1 p.2)


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightedLocal
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local estimates for the exponentially weighted Picard map

The Lipschitz estimate is needed only along the two paths being compared.
This permits the polynomial nonlinearity to be used on a bounded path ball
without replacing it by a globally Lipschitz map.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

@[simp] theorem expandingTimeWeight_zero (T η : ℝ) :
    expandingTimeWeight T η (0 : C(Icc (0 : ℝ) T, FourierL2)) = 0 := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (η * t) • (0 : FourierL2) = 0
  exact smul_zero _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationReaction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact nonlinear perturbation and quadratic forcing

The perturbation of the actual odd-power equation splits into its profile
linearization and its Taylor remainder.  The estimates are uniform in the
expanding torus radius and are the nonlinear ingredients of `nl:step`.
-/

open Set

namespace DefocusingNLS

noncomputable def expandingPerturbationReaction (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q g : C(Icc (0 : ℝ) T, FourierL2)) :
    C((Icc (0 : ℝ) T) × FourierL2, FourierL2) where
  toFun p := (-Complex.I) •
    (expandingOddPower a k (expandingRadiusCurve L T hL p.1).1 ha ha1 hk
        (expandingRadiusCurve L T hL p.1).2 m (q p.1 + p.2) -
      expandingOddPower a k (expandingRadiusCurve L T hL p.1).1 ha ha1 hk
        (expandingRadiusCurve L T hL p.1).2 m (q p.1)) - g p.1
  continuous_toFun := by
    have hl := (expandingRadiusCurve L T hL).continuous.comp
      (continuous_fst : Continuous (Prod.fst : (Icc (0 : ℝ) T) × FourierL2 → _))
    have hq := q.continuous.comp
      (continuous_fst : Continuous (Prod.fst : (Icc (0 : ℝ) T) × FourierL2 → _))
    exact (((continuous_expandingOddPower_scale a k ha ha1 hk m).comp
      (hl.prodMk (hq.add continuous_snd))).sub
      ((continuous_expandingOddPower_scale a k ha ha1 hk m).comp (hl.prodMk hq))).const_smul
        (-Complex.I) |>.sub (g.continuous.comp continuous_fst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationExistence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Small nonlinear perturbations on an arbitrary fixed step

The nonlinear reaction is the actual odd-power increment around a bounded
profile.  Its local Lipschitz constant and its admissible forcing size are
uniform in the starting torus radius.
-/

open Set

namespace DefocusingNLS

@[simp] theorem expandingPerturbationReaction_zero (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q g : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, 0) = -g t := by
  change (-Complex.I) • (_ - _) - g t = -g t
  simp only [add_zero, sub_self, smul_zero, zero_sub]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepForcing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual sampled cutoff supplies the nonlinear step data

The profile is a forced nonlinear mild solution.  Its forcing is exactly
minus `i` times the sampled cutoff residual, with the required uniform
`L^(-2-a)` bound.
-/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def sampledCutoffDefectPath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : C(Icc (0 : ℝ) T, FourierL2) :=
  (-Complex.I) • sampledCutoffResidualPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The low homogeneous energy is controlled by L² and the high energy

This is the elementary frequency splitting used for the compact interior
potential term. The indices are exactly 6-a and k from the manuscript.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- Plancherel with the manuscript's radian Fourier normalization. -/
theorem radianFourier_energy_zero (f : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy 0 (radianFourierKernel f) =
      (2 * Real.pi) ^ (12 : ℕ) * homogeneousFrequencyEnergy 0 f := by
  have hp : 0 < 2 * Real.pi := by positivity
  change homogeneousFrequencyEnergy 0 (fun ξ => (𝓕 f : 𝓢(E, ℂ)) ((2 * Real.pi)⁻¹ • ξ)) = _
  rw [homogeneousFrequencyEnergy_dilation 0 _ (inv_pos.mpr hp)]
  have hF : homogeneousFrequencyEnergy 0 (𝓕 f : 𝓢(E, ℂ)) = homogeneousFrequencyEnergy 0 f := by
    simpa only [homogeneousFrequencyEnergy, mul_zero, Real.rpow_zero, one_mul] using
      SchwartzMap.integral_norm_sq_fourier f
  rw [hF]
  congr 1
  simp only [mul_zero, sub_zero]
  rw [Real.rpow_neg (inv_nonneg.mpr hp.le)]
  rw [Real.rpow_ofNat, inv_pow, inv_inv]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousOrderedDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply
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

theorem radianFourierKernel_iteratedLineDeriv (N : ℕ) (v : Fin N → E)
    (f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (∂^{v} f) ξ =
      (∏ i, ((inner ℝ ξ (v i) : ℂ) * Complex.I)) * radianFourierKernel f ξ := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [iteratedLineDerivOp_succ_left, radianFourierKernel_lineDeriv, ih,
        Fin.prod_univ_succ]
      simp only [Fin.tail_def]
      ring

theorem homogeneousOrderedDerivative_fourier (N : ℕ) (j : Fin N → Fin 12)
    (f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (homogeneousOrderedDerivative N j f) ξ =
      (∏ i, ((ξ (j i) : ℂ) * Complex.I)) * radianFourierKernel f ξ := by
  simpa only [homogeneousOrderedDerivative, EuclideanSpace.inner_basisFun_real] using
    radianFourierKernel_iteratedLineDeriv N
      (fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i)) f ξ

theorem homogeneousOrderedDerivative_fourier_sum (N : ℕ) (f : 𝓢(E, ℂ)) (ξ : E) :
    (∑ j : Fin N → Fin 12, ‖radianFourierKernel (homogeneousOrderedDerivative N j f) ξ‖ ^ 2) =
      ‖ξ‖ ^ (2 * N) * ‖radianFourierKernel f ξ‖ ^ 2 := by
  have hterm (j : Fin N → Fin 12) :
      ‖radianFourierKernel (homogeneousOrderedDerivative N j f) ξ‖ ^ 2 =
        (∏ i, (ξ (j i)) ^ 2) * ‖radianFourierKernel f ξ‖ ^ 2 := by
    rw [homogeneousOrderedDerivative_fourier, norm_mul, mul_pow]
    rw [norm_prod, ← Finset.prod_pow]
    congr 1
    apply Finset.prod_congr rfl
    intro i _hi
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  congr 1
  rw [← Fintype.sum_pow (fun i : Fin 12 => (ξ i) ^ 2) N]
  rw [← EuclideanSpace.real_norm_sq_eq, pow_mul]

theorem homogeneousOrderedDerivative_energy (N : ℕ) (f : 𝓢(E, ℂ)) :
    (∑ j : Fin N → Fin 12, ∫ x : E, ‖homogeneousOrderedDerivative N j f x‖ ^ 2) =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        homogeneousFrequencyEnergy (N : ℝ) (radianFourierKernel f) := by
  have hzero (j : Fin N → Fin 12) :
      (∫ x : E, ‖homogeneousOrderedDerivative N j f x‖ ^ 2) =
        ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
          homogeneousFrequencyEnergy 0 (radianFourierKernel (homogeneousOrderedDerivative N j f)) := by
    rw [radianFourier_energy_zero]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    simp only [homogeneousFrequencyEnergy, mul_zero, Real.rpow_zero, one_mul]
  simp_rw [hzero]
  rw [← Finset.mul_sum]
  congr 1
  simp only [homogeneousFrequencyEnergy, mul_zero, Real.rpow_zero, one_mul]
  rw [← integral_finsetSum _ (fun j _ =>
    integrable_schwartz_norm_sq (radianFourierKernel (homogeneousOrderedDerivative N j f)))]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [homogeneousOrderedDerivative_fourier_sum]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyComponents
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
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

theorem homogeneousFourierMeasure_eq_components (a k : ℝ) (ha1 : a < 1) (_hk : 8 < k) :
    homogeneousFourierMeasure a k =
      homogeneousSobolevMeasure (6 - a) + homogeneousSobolevMeasure k := by
  unfold homogeneousFourierMeasure homogeneousSobolevMeasure
  have hw : (fun ξ => ENNReal.ofReal (homogeneousFourierWeight a k ξ)) =
      (fun ξ => ENNReal.ofReal (homogeneousSobolevWeight (6 - a) ξ)) +
        (fun ξ => ENNReal.ofReal (homogeneousSobolevWeight k ξ)) := by
    funext ξ
    rw [Pi.add_apply, ← ENNReal.ofReal_add (homogeneousSobolevWeight_nonneg _ _)
      (homogeneousSobolevWeight_nonneg _ _)]
    congr 1
    unfold homogeneousFourierWeight homogeneousSobolevWeight
    ring
  rw [hw]
  exact withDensity_add_left
    (continuous_homogeneousSobolevWeight (6 - a) (by linarith)).measurable.ennreal_ofReal _

theorem homogeneousLowMeasure_le (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    homogeneousSobolevMeasure (6 - a) ≤ homogeneousFourierMeasure a k := by
  rw [homogeneousFourierMeasure_eq_components a k ha1 hk]
  exact Measure.le_add_right le_rfl

theorem homogeneousHighMeasure_le (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    homogeneousSobolevMeasure k ≤ homogeneousFourierMeasure a k := by
  rw [homogeneousFourierMeasure_eq_components a k ha1 hk]
  exact Measure.le_add_left le_rfl

noncomputable def homogeneousLowEnergy (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℝ] Lp ℂ 2 (homogeneousSobolevMeasure (6 - a)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using homogeneousLowMeasure_le a k ha1 hk)

noncomputable def homogeneousHighEnergy (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℝ] Lp ℂ 2 (homogeneousSobolevMeasure k) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa only [one_smul] using homogeneousHighMeasure_le a k ha1 hk)

theorem homogeneousHighEnergy_ae (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) :
    homogeneousHighEnergy a k ha1 hk f =ᵐ[homogeneousSobolevMeasure k] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem homogeneousHighEnergy_norm_le (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) : ‖homogeneousHighEnergy a k ha1 hk f‖ ≤ ‖f‖ := by
  have h : ‖homogeneousHighEnergy a k ha1 hk‖ ≤ 1 := by
    apply (Lp.norm_LpToLpOfMeasureLeSMul_le (c := (1 : ℝ≥0∞)) (by simp)
      (show homogeneousSobolevMeasure k ≤ 1 • homogeneousFourierMeasure a k by
        simpa only [one_smul] using homogeneousHighMeasure_le a k ha1 hk)).trans
    simp
  calc
    _ ≤ ‖homogeneousHighEnergy a k ha1 hk‖ * ‖f‖ :=
      (homogeneousHighEnergy a k ha1 hk).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul _

attribute [local irreducible] homogeneousLowEnergy homogeneousHighEnergy

theorem sobolevEnergy_norm_sq_of_ae (s : ℝ) (hs : 0 ≤ s)
    (ψ : 𝓢(E, ℂ)) (g : Lp ℂ 2 (homogeneousSobolevMeasure s))
    (hg : g =ᵐ[homogeneousSobolevMeasure s] ψ) :
    ‖g‖ ^ 2 = ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * homogeneousFrequencyEnergy s ψ := by
  have he : (fun ξ => ‖g ξ‖ ^ 2) =ᵐ[homogeneousSobolevMeasure s]
      (fun ξ => ‖ψ ξ‖ ^ 2) := by
    filter_upwards [hg] with ξ hξ
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hξ
  rw [l2_norm_sq_integral, integral_congr_ae he]
  unfold homogeneousSobolevMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_homogeneousSobolevWeight s hs).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (homogeneousSobolevWeight_nonneg s _), smul_eq_mul]
  simp only [homogeneousSobolevWeight, mul_assoc, integral_const_mul, homogeneousFrequencyEnergy]

theorem homogeneousHighEnergy_Schwartz_norm_sq (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousHighEnergy a k ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * homogeneousFrequencyEnergy k ψ := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  apply sobolevEnergy_norm_sq_of_ae k (by linarith)
  exact (homogeneousHighEnergy_ae a k ha1 hk _).trans
    ((SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k)).filter_mono
      (Measure.absolutelyContinuous_of_le (homogeneousHighMeasure_le a k ha1 hk)).ae_le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeightedObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical L² observation with an actual square-integrable coefficient

Multiplication by a fixed L² coefficient sends bounded weakly null data in
the faithful homogeneous space to zero in physical L². In particular this
applies to every smooth compactly supported part of a potential coefficient.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousPhysical_point_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (x : E) :
    ‖homogeneousPhysicalCLM a k ha ha1 hk f x‖ ≤
      ‖homogeneousPointEvaluation a k ha ha1 hk 0‖ * ‖f‖ := by
  calc
    _ ≤ ‖homogeneousPointEvaluation a k ha ha1 hk x‖ * ‖f‖ :=
      (homogeneousPointEvaluation a k ha ha1 hk x).le_opNorm f
    _ = _ := by rw [homogeneousPointEvaluation_norm_const]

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

theorem homogeneousOrderedDerivativeL2_norm_le (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (j : Fin N → Fin 12) (f : 𝓢(E, ℂ)) :
    ‖homogeneousOrderedDerivativeL2 N j f‖ ≤
      ‖homogeneousSchwartzEmbedding a N ha ha1 hk f‖ := by
  have hterm : (∫ x : E, ‖homogeneousOrderedDerivative N j f x‖ ^ 2) ≤
      ∑ l : Fin N → Fin 12, ∫ x : E, ‖homogeneousOrderedDerivative N l f x‖ ^ 2 :=
    Finset.single_le_sum (f := fun l : Fin N → Fin 12 =>
      ∫ x : E, ‖homogeneousOrderedDerivative N l f x‖ ^ 2)
      (fun l _ => integral_nonneg (fun x => sq_nonneg _)) (Finset.mem_univ j)
  rw [homogeneousOrderedDerivative_energy] at hterm
  rw [← homogeneousHighEnergy_Schwartz_norm_sq a N ha ha1 hk (radianFourierKernel f)] at hterm
  have hhigh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (homogeneousHighEnergy_norm_le a N ha1 hk
      (homogeneousSchwartzEmbedding a N ha ha1 hk f))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [homogeneousOrderedDerivativeL2_norm_sq]
  exact hterm.trans hhigh

noncomputable def homogeneousPhysicalDerivative (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12) :
    HomogeneousY a N →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  (homogeneousOrderedDerivativeL2 N j).extendOfNorm
    (homogeneousSchwartzEmbedding a N ha ha1 hk).toLinearMap

theorem homogeneousPhysicalDerivative_norm_le (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (u : HomogeneousY a N) : ‖homogeneousPhysicalDerivative a N ha ha1 hk j u‖ ≤ ‖u‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le
    (f := homogeneousOrderedDerivativeL2 N j)
    (e := (homogeneousSchwartzEmbedding a N ha ha1 hk).toLinearMap)
    (homogeneousSchwartzEmbedding_dense a N ha ha1 hk) 1
    (fun f => by simpa only [one_mul] using! homogeneousOrderedDerivativeL2_norm_le a N ha ha1 hk j f) u
  simpa only [homogeneousPhysicalDerivative, one_mul] using! h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousL2Product
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual multiplication of physical L² data by a Y coefficient

The coefficient is the bounded continuous physical representative. This
bilinear map supplies the principal part of each top-order derivative.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure E)

theorem physicalL2Product_memLp (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V : HomogeneousY a k) (u : H) :
    MemLp (fun x => homogeneousPhysicalCLM a k ha ha1 hk V x * u x) 2 volume := by
  apply (Lp.memLp u).of_le_mul
    ((homogeneousPhysicalCLM a k ha ha1 hk V).continuous.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u))
  filter_upwards [] with x
  exact (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right
      (homogeneousPhysical_point_bound a k ha ha1 hk V x) (norm_nonneg _))

noncomputable def homogeneousPhysicalL2ProductValue (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V : HomogeneousY a k) (u : H) : H :=
  (physicalL2Product_memLp a k ha ha1 hk V u).toLp
    (fun x => homogeneousPhysicalCLM a k ha ha1 hk V x * u x)

theorem homogeneousPhysicalL2ProductValue_ae (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V : HomogeneousY a k) (u : H) :
    homogeneousPhysicalL2ProductValue a k ha ha1 hk V u =ᵐ[volume]
      (fun x => homogeneousPhysicalCLM a k ha ha1 hk V x * u x) :=
  MemLp.coeFn_toLp _

theorem homogeneousPhysicalL2ProductValue_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V : HomogeneousY a k) (u : H) :
    ‖homogeneousPhysicalL2ProductValue a k ha ha1 hk V u‖ ≤
      ‖homogeneousPointEvaluation a k ha ha1 hk 0‖ * ‖V‖ * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V u] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (homogeneousPhysical_point_bound a k ha ha1 hk V x) (norm_nonneg _)

noncomputable def homogeneousPhysicalL2Product (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℂ] H →L[ℂ] H :=
  let A := homogeneousPhysicalL2ProductValue a k ha ha1 hk
  let B : HomogeneousY a k →ₗ[ℂ] H →ₗ[ℂ] H := LinearMap.mk₂ ℂ A
    (fun V W u => by
      apply Lp.ext
      filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk (V + W) u,
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V u,
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk W u,
        Lp.coeFn_add (A V u) (A W u)] with x hsum hV hW hout
      change A (V + W) u x = (A V u + A W u : H) x
      rw [hsum, hout, Pi.add_apply, hV, hW, map_add,
        ZeroAtInftyContinuousMap.add_apply, add_mul])
    (fun c V u => by
      apply Lp.ext
      filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk (c • V) u,
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V u,
        Lp.coeFn_smul c (A V u)] with x hcv hV hout
      change A (c • V) u x = (c • A V u : H) x
      rw [hcv, hout, Pi.smul_apply, hV, map_smul,
        ZeroAtInftyContinuousMap.smul_apply]
      simp only [smul_eq_mul]
      ring)
    (fun V u v => by
      apply Lp.ext
      filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V (u + v),
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V u,
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V v,
        Lp.coeFn_add u v, Lp.coeFn_add (A V u) (A V v)] with x hsum hu hv hin hout
      change A V (u + v) x = (A V u + A V v : H) x
      rw [hsum, hout, hin, Pi.add_apply, Pi.add_apply, hu, hv, mul_add])
    (fun c V u => by
      apply Lp.ext
      filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V (c • u),
        homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk V u,
        Lp.coeFn_smul c u, Lp.coeFn_smul c (A V u)] with x hcu hu hin hout
      change A V (c • u) x = (c • A V u : H) x
      rw [hcu, hout, hin, Pi.smul_apply, Pi.smul_apply, hu]
      simp only [smul_eq_mul]
      ring)
  B.mkContinuous₂ ‖homogeneousPointEvaluation a k ha ha1 hk 0‖
    (homogeneousPhysicalL2ProductValue_norm_le a k ha ha1 hk)

@[simp] theorem homogeneousPhysicalL2Product_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V : HomogeneousY a k) (u : H) :
    homogeneousPhysicalL2Product a k ha ha1 hk V u =
      homogeneousPhysicalL2ProductValue a k ha ha1 hk V u := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousTopCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual top-order commutator on the faithful homogeneous space

This is the difference between differentiating the physical product and
multiplying the physical derivative. Its coefficient dependence is bounded
in the Y norm, allowing approximation of the actual profile coefficients.
-/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure E)

noncomputable def homogeneousTopCommutatorValue (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (V u : HomogeneousY a N) : H :=
  homogeneousPhysicalDerivative a N ha ha1 hk j (homogeneousYProduct a N ha ha1 hk V u) -
    homogeneousPhysicalL2Product a N ha ha1 hk V (homogeneousPhysicalDerivative a N ha ha1 hk j u)

theorem homogeneousTopCommutatorValue_norm_le (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (V u : HomogeneousY a N) :
    ‖homogeneousTopCommutatorValue a N ha ha1 hk j V u‖ ≤
      (‖homogeneousYProduct a N ha ha1 hk‖ + ‖homogeneousPointEvaluation a N ha ha1 hk 0‖) *
        ‖V‖ * ‖u‖ := by
  let B := homogeneousYProduct a N ha ha1 hk
  let D := homogeneousPhysicalDerivative a N ha ha1 hk j
  let P := homogeneousPhysicalL2Product a N ha ha1 hk
  have hD : ‖D (B V u)‖ ≤ ‖B‖ * ‖V‖ * ‖u‖ :=
    (homogeneousPhysicalDerivative_norm_le a N ha ha1 hk j _).trans (B.le_opNorm₂ V u)
  have hP : ‖P V (D u)‖ ≤ ‖homogeneousPointEvaluation a N ha ha1 hk 0‖ * ‖V‖ * ‖u‖ := by
    exact (homogeneousPhysicalL2ProductValue_norm_le a N ha ha1 hk V (D u)).trans
      (mul_le_mul_of_nonneg_left (homogeneousPhysicalDerivative_norm_le a N ha ha1 hk j u)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  change ‖D (B V u) - P V (D u)‖ ≤ _
  calc
    _ ≤ ‖D (B V u)‖ + ‖P V (D u)‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖V‖ * ‖u‖ + ‖homogeneousPointEvaluation a N ha ha1 hk 0‖ * ‖V‖ * ‖u‖ := add_le_add hD hP
    _ = _ := by ring

noncomputable def homogeneousTopCommutator (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12) :
    HomogeneousY a N →L[ℂ] HomogeneousY a N →L[ℂ] H :=
  (LinearMap.mk₂ ℂ (homogeneousTopCommutatorValue a N ha ha1 hk j)
    (fun V W u => by
      simp only [homogeneousTopCommutatorValue, map_add, add_apply]
      abel)
    (fun c V u => by
      simp only [homogeneousTopCommutatorValue, map_smul, smul_apply, smul_sub])
    (fun V u v => by
      simp only [homogeneousTopCommutatorValue, map_add]
      abel)
    (fun c V u => by
      simp only [homogeneousTopCommutatorValue, map_smul, smul_sub])).mkContinuous₂
    (‖homogeneousYProduct a N ha ha1 hk‖ + ‖homogeneousPointEvaluation a N ha ha1 hk 0‖)
    (homogeneousTopCommutatorValue_norm_le a N ha ha1 hk j)

@[simp] theorem homogeneousTopCommutator_apply (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (V u : HomogeneousY a N) :
    homogeneousTopCommutator a N ha ha1 hk j V u =
      homogeneousTopCommutatorValue a N ha ha1 hk j V u := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFourierConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Convolution of a periodic Fourier series by a Schwartz function -/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_norm_le_integral (K : 𝓢(E, ℂ)) (ξ : E) :
    ‖radianFourierKernel K ξ‖ ≤ ∫ z : E, ‖K z‖ := by
  rw [radianFourierKernel_apply, radianFourierIntegral]
  calc
    _ ≤ ∫ z : E, ‖Complex.exp ((-⟪z, ξ⟫ : ℝ) * Complex.I) * K z‖ := norm_integral_le_integral_norm _
    _ = _ := by simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothFilter
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz convolution is the exact smooth Fourier filter on expanding tori -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def expandingSchwartzFilter (L : ℝ) (K : 𝓢(E, ℂ)) : FourierL2 →L[ℂ] FourierL2 :=
  fourierBoundedMultiplier (∫ z : E, ‖K z‖) (integral_nonneg (fun _ => norm_nonneg _))
    (fun n : frequencyLattice => radianFourierKernel K (L⁻¹ • (n : E)))
    (fun _ => radianFourierKernel_norm_le_integral K _)

@[simp] theorem expandingSchwartzFilter_apply (L : ℝ) (K : 𝓢(E, ℂ))
    (f : FourierL2) (n : frequencyLattice) :
    expandingSchwartzFilter L K f n = radianFourierKernel K (L⁻¹ • (n : E)) * f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFrequencyCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A smooth frequency cutoff and its exact radian inverse Fourier kernel -/

open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def smoothFrequencyCutoff (R : ℝ) (hR : 0 < R) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 ((2 * R)⁻¹) (by positivity)) • ContinuousLinearEquiv.refl ℝ E)
    homogeneousCoreCutoff

@[simp] theorem smoothFrequencyCutoff_apply (R : ℝ) (hR : 0 < R) (ξ : E) :
    smoothFrequencyCutoff R hR ξ = homogeneousCoreCutoff ((2 * R)⁻¹ • ξ) := rfl

theorem smoothFrequencyCutoff_norm_le (R : ℝ) (hR : 0 < R) (ξ : E) :
    ‖smoothFrequencyCutoff R hR ξ‖ ≤ 1 := by
  rw [smoothFrequencyCutoff_apply, homogeneousCoreCutoff_apply, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg homogeneousCoreBump.nonneg]
  exact homogeneousCoreBump.le_one

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth frequency splitting with the actual commutator remainder bound -/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def expandingSmoothLow (L R : ℝ) (hR : 0 < R) : FourierL2 →L[ℂ] FourierL2 :=
  fourierBoundedMultiplier 1 (by norm_num)
    (fun n : frequencyLattice => smoothFrequencyCutoff R hR (L⁻¹ • (n : E)))
    (fun _ => smoothFrequencyCutoff_norm_le R hR _)

@[simp] theorem expandingSmoothLow_apply (L R : ℝ) (hR : 0 < R)
    (f : FourierL2) (n : frequencyLattice) :
    expandingSmoothLow L R hR f n = smoothFrequencyCutoff R hR (L⁻¹ • (n : E)) * f n := rfl

noncomputable def expandingSmoothHigh (L R : ℝ) (hR : 0 < R) : FourierL2 →L[ℂ] FourierL2 :=
  ContinuousLinearMap.id ℂ FourierL2 - expandingSmoothLow L R hR

@[simp] theorem expandingSmoothHigh_apply (L R : ℝ) (hR : 0 < R)
    (f : FourierL2) (n : frequencyLattice) :
    expandingSmoothHigh L R hR f n =
      (1 - smoothFrequencyCutoff R hR (L⁻¹ • (n : E))) * f n := by
  change f n - smoothFrequencyCutoff R hR (L⁻¹ • (n : E)) * f n = _
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCoefficientCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact action for coefficients approximated by fixed compact profiles -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- Uniform eventual approximation in the actual expanding norm by sampled compact functions. -/
def ExpandingCompactApproximation (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (q : ℕ → FourierL2) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (R : ℝ) (K : 𝓢(E, ℂ)),
    (∀ y : E, R < ‖y‖ → K y = 0) ∧ ∀ᶠ n in atTop,
      ‖q n - schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)‖ < δ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingContinuousRealization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the actual physical ball observation -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def expandingTorusRealization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    FourierL2 →L[ℂ] C(SchrodingerTorus, ℂ) :=
  LinearMap.mkContinuous
    { toFun := expandingTorusFunction a k L
      map_add' := by
        intro f g
        ext x
        simp only [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_add,
          ContinuousMap.add_apply]
      map_smul' := by
        intro c f
        ext x
        simp only [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_smul,
          ContinuousMap.smul_apply, RingHom.id_apply] }
    (expandingEmbeddingBound a k) (expandingTorusFunction_norm_le a k L ha ha1 hk hL)

theorem continuous_expandingPhysical_observation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (fun p : (Radius × FourierL2) × E =>
      expandingTorusFunction a k p.1.1.1 p.1.2
        (euclideanToTorus (p.1.1.1⁻¹ • p.2))) := by
  have hi : Continuous (fun p : (Radius × FourierL2) × E =>
      expandingInverseTransfer a k p.1.1.1 ha hk p.1.1.2 p.1.2) :=
    ((continuous_expandingInverseTransfer a k ha hk).comp
      (continuous_fst.comp continuous_fst)).clm_apply (continuous_snd.comp continuous_fst)
  have hf : Continuous (fun p : (Radius × FourierL2) × E =>
      expandingTorusFunction a k 1
        (expandingInverseTransfer a k p.1.1.1 ha hk p.1.1.2 p.1.2)) :=
    (expandingTorusRealization a k 1 ha ha1 hk le_rfl).continuous.comp hi
  have hy : Continuous (fun p : (Radius × FourierL2) × E =>
      euclideanToTorus (p.1.1.1⁻¹ • p.2)) := by
    unfold euclideanToTorus
    apply continuous_pi
    intro j
    have hR : Continuous (fun p : (Radius × FourierL2) × E => p.1.1.1⁻¹) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).inv₀
        (fun p => by change p.1.1.1 ≠ 0; linarith [p.1.1.2])
    have hY : Continuous (fun p : (Radius × FourierL2) × E => p.2 j) := by fun_prop
    exact (AddCircle.continuous_mk' (2 * Real.pi)).comp (hR.mul hY)
  have he := continuous_eval.comp (hf.prodMk hy)
  simpa only [Function.comp_def, expandingInverseTransfer_function a k _ ha ha1 hk] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSpacetimeObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical space-time realization of a moving Fourier path -/

open Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingTorusFunction

noncomputable def expandingSpacetimePath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T × E, ℂ) :=
  let obs : C(({R : ℝ // 1 ≤ R} × FourierL2) × E, ℂ) :=
    ⟨_, continuous_expandingPhysical_observation a k ha ha1 hk⟩
  let l := expandingRadiusCurve L T hL
  let input : C(Icc (0 : ℝ) T × E, ({R : ℝ // 1 ≤ R} × FourierL2) × E) :=
    ⟨fun p => ((l p.1, u p.1), p.2),
      ((l.continuous.comp continuous_fst).prodMk
        (u.continuous.comp continuous_fst)).prodMk continuous_snd⟩
  obs.comp input

@[simp] theorem expandingSpacetimePath_apply (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (p : Icc (0 : ℝ) T × E) :
    expandingSpacetimePath a k L T ha ha1 hk hL u p =
      expandingTorusFunction a k (expandingRadius L p.1) (u p.1)
        (euclideanToTorus ((expandingRadius L p.1)⁻¹ • p.2)) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierPairing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Fourier test functionals on the actual homogeneous space

The inverse weight makes every Y vector an integrable Fourier function.
Consequently Schwartz tests act continuously on Y, with their ordinary
Lebesgue pairing, rather than an unspecified distributional realization.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

include ha ha1 hk

theorem homogeneousFourier_integral_norm_le (f : HomogeneousY a k) :
    (∫ ξ : E, ‖f ξ‖) ≤
      Real.sqrt (∫ ξ : E, (homogeneousFourierWeight a k ξ)⁻¹) * ‖f‖ := by
  have hn : Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂homogeneousFourierMeasure a k) = ‖f‖ := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  simpa only [hn] using
    (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).2

theorem integrable_homogeneousFourier_test (f : HomogeneousY a k) (φ : 𝓢(E, ℂ)) :
    Integrable (fun ξ : E => f ξ * φ ξ) :=
  (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).1.mul_bdd
    φ.continuous.aestronglyMeasurable (ae_of_all _ (φ.norm_le_seminorm ℂ))

noncomputable def homogeneousFourierPairing (φ : 𝓢(E, ℂ)) : HomogeneousY a k →L[ℂ] ℂ := by
  let L : HomogeneousY a k →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ ξ : E, f ξ * φ ξ
      map_add' := by
        intro f g
        calc
          (∫ ξ : E, (f + g) ξ * φ ξ) =
              ∫ ξ : E, (f ξ * φ ξ + g ξ * φ ξ) := by
            apply integral_congr_ae
            filter_upwards [(Lp.coeFn_add f g).filter_mono
              (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le]
              with ξ hξ
            rw [hξ, Pi.add_apply, add_mul]
          _ = _ := integral_add
            (integrable_homogeneousFourier_test a k ha ha1 hk f φ)
            (integrable_homogeneousFourier_test a k ha ha1 hk g φ)
      map_smul' := by
        intro c f
        calc
          (∫ ξ : E, (c • f) ξ * φ ξ) = ∫ ξ : E, c * (f ξ * φ ξ) := by
            apply integral_congr_ae
            filter_upwards [(Lp.coeFn_smul c f).filter_mono
              (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le]
              with ξ hξ
            rw [hξ, Pi.smul_apply, smul_eq_mul, mul_assoc]
          _ = c • ∫ ξ : E, f ξ * φ ξ := by rw [integral_const_mul, smul_eq_mul] }
  refine L.mkContinuous
    ((SchwartzMap.seminorm ℂ 0 0 φ) *
      Real.sqrt (∫ ξ : E, (homogeneousFourierWeight a k ξ)⁻¹)) ?_
  intro f
  have hnorm := norm_integral_le_integral_norm (μ := volume) (fun ξ : E => f ξ * φ ξ)
  have hpoint : (∫ ξ : E, ‖f ξ * φ ξ‖) ≤
      (SchwartzMap.seminorm ℂ 0 0 φ) * ∫ ξ : E, ‖f ξ‖ := by
    rw [← integral_const_mul]
    apply integral_mono
      (integrable_homogeneousFourier_test a k ha ha1 hk f φ).norm
      ((integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp f)).1.norm.const_mul _)
    intro ξ
    dsimp only
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℂ ξ) (norm_nonneg _)).trans_eq
      (mul_comm _ _)
  exact hnorm.trans (hpoint.trans ((mul_le_mul_of_nonneg_left
    (homogeneousFourier_integral_norm_le a k ha ha1 hk f) (apply_nonneg _ _)).trans_eq
      (mul_assoc _ _ _).symm))

@[simp] theorem homogeneousFourierPairing_apply (φ : 𝓢(E, ℂ)) (f : HomogeneousY a k) :
    homogeneousFourierPairing a k ha ha1 hk φ f = ∫ ξ : E, f ξ * φ ξ := rfl

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStableTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform large-radius contraction for the actual sampled cutoff evolution -/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def cutoffProfileCoefficient (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (L : Radius) : FourierL2 :=
  schwartzTorusSample a k L.1 ha1 hk L.2 (radianFourierKernel
    (cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ Q hQ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileEndpoint
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Endpoint operators for the actual sampled cutoff profile -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def cutoffProfileEndpoint (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) (L : Radius) : FourierL2 →L[ℝ] FourierL2 :=
  expandingProfileEndpoint a b k L.1 T ha ha1 hk L.2 T.2 m Q hQ
    (sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
    (fun t => hqb (expandingRadiusCurve L.1 T L.2 t))

@[simp] theorem cutoffProfileEndpoint_apply (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) (L : Radius) (f : FourierL2) :
    cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T L f =
      expandingProfileTrajectory a b k L.1 T ha ha1 hk L.2 T.2 m Q hQ
        (sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
        (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f ⟨T, T.2, le_rfl⟩ := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffContinuousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous nonlinear cutoff steps with the exact linear endpoint -/

open Set
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

def HasContinuousCutoffNonlinearSteps (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) : Prop :=
  ∃ δ L₀ C : ℝ, 0 < δ ∧ 1 ≤ L₀ ∧ 0 < C ∧
    ∃ V : {L : ℝ // 1 ≤ L ∧ L₀ ≤ L} × {f : FourierL2 // ‖f‖ ≤ δ} →
      C(Icc (0 : ℝ) T, FourierL2),
    ∃ h : {L : ℝ // 1 ≤ L ∧ L₀ ≤ L} × {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2,
      Continuous V ∧ Continuous h ∧
      (∀ z, let q := sampledCutoffProfilePath a k z.1.1 T ha ha1 hk z.1.2.1 χ hχ Qp hQp
        q + V z = expandingPicard a b k z.1.1 T ha hk z.1.2.1 T.2
          (expandingNonlinearReaction a k z.1.1 T ha ha1 hk z.1.2.1 m)
          (q ⟨0, le_rfl, T.2⟩ + z.2.1) (q + V z)) ∧
      (∀ z, ‖V z‖ ≤ C * (‖z.2.1‖ + z.1.1 ^ (-2 - a))) ∧
      (∀ z, V z ⟨T, T.2, le_rfl⟩ =
        cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T
          ⟨z.1.1, z.1.2.1⟩ z.2.1 + h z) ∧
      (∀ z, z.2.1 = 0 → ‖h z‖ ≤ C * z.1.1 ^ (-2 - a)) ∧
      (∀ d : ℝ, 0 < d → d ≤ δ → ∀ L f j, ‖f.1‖ ≤ d → ‖j.1‖ ≤ d →
        ‖h (L, f) - h (L, j)‖ ≤ C * (d + L.1 ^ (-2 - a)) * ‖f.1 - j.1‖)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingInitialData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical initial data as a continuous linear equivalence

For a fixed starting scale this map restores the physical amplitude and
changes the exact expanding Fourier norm to the standard Sobolev norm.
-/

open Set

namespace DefocusingNLS

noncomputable def expandingPhysicalInitialEquiv (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    FourierL2 ≃L[ℂ] FourierL2 :=
  (Units.mk0 (((L ^ (2 * a) : ℝ) : ℂ))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by linarith : 0 < L) _).ne')) •
      ((ContinuousLinearEquiv.ofUnit (expandingWeightUnit a k L ha hk hL)).symm.trans
        (expandingSobolevEquiv a k ha ha1 hk))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingGlobalTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A global similarity solution identifies the actual maximal physical flow

A path satisfying the nonlinear mild equation on every finite similarity
slab determines the maximal Sobolev flow, including its point observation
and endpoint.
-/

open Set Filter Topology

namespace DefocusingNLS

noncomputable def expandingSlabRestriction (u : ℝ → FourierL2)
    (hu : ContinuousOn u (Ici 0)) (S : ℝ) : C(Icc (0 : ℝ) S, FourierL2) :=
  ⟨fun s => u s, (hu.mono (fun _ hs => hs.1)).domRestrict⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffGlobalOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A global cutoff orbit from compatible nonlinear steps

The profile is the actual sampled cutoff of the smooth stationary function.
Compatible step solutions with geometric perturbation bounds give a global
nonlinear trajectory, with vanishing error relative to that same profile.
The stable graph supplies these endpoint data in the subsequent application.
-/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def sampledCutoffProfileAtRadius (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (R : {R : ℝ // 1 ≤ R}) : FourierL2 :=
  schwartzTorusSample a k R.1 ha1 hk R.2
    (radianFourierKernel (cutoffProfileSchwartz R.1
      (lt_of_lt_of_le zero_lt_one R.2) χ hχ Q hQ))

noncomputable def sampledCutoffProfileOrbit (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (s : ℝ) : FourierL2 :=
  sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ
    ⟨expandingRadius L (max 0 s),
      hL.trans (expandingRadius_ge L _ hL (le_max_left _ _))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousCutoffStableOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A continuous stable graph of actual global cutoff trajectories -/

open Set Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "Radius" => {L : ℝ // 1 ≤ L}

abbrev CutoffStableParameter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ρ L₀ : ℝ) (π : Radius → FourierL2 →L[ℝ] F) :=
  {p : Radius × FourierL2 // L₀ ≤ p.1.1 ∧ ‖p.2‖ ≤ ρ / 4 ∧ π p.1 p.2 = 0}

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousCoordinateStableOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The global stable graph retains its localized physical coordinates -/

open Set Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

def HasContinuousCoordinateStableOrbits {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp)
    (κ : Radius → FourierL2 →L[ℝ] F) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∃ ρ : ℝ, 0 < ρ ∧ ∃ C : ℝ, 0 < C ∧ ∃ K : ℝ, 0 < K ∧
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℝ,
    ∃ ζ : Radius → F →L[ℝ] FourierL2,
      let π := fun L => K • κ L
      ContinuousOn ζ {L : Radius | L₀ ≤ L.1} ∧
      Continuous (fun q : Radius × FourierL2 => π q.1 q.2) ∧
      (∀ L : Radius, L₀ ≤ L.1 → (∀ v, π L (ζ L v) = v) ∧ ‖ζ L‖ ≤ 1 ∧ ‖π L‖ ≤ C) ∧
      ∃ G : CutoffStableParameter ρ L₀ π → FourierL2, Continuous G ∧
        ∀ p, ‖G p‖ ≤ 2 * ρ ∧ ‖G p‖ ≤ 4 * (‖p.1.2‖ + 2 * η) ∧ stableFrameProjection (ζ p.1.1) (π p.1.1) (G p) = p.1.2 ∧
          ‖π p.1.1 (G p)‖ ≤ ν * (‖p.1.2‖ + 2 * η) + 2 * η ∧
          ∃ u : ℝ → FourierL2, ∃ hu : ContinuousOn u (Ici 0),
            u 0 = sampledCutoffProfileOrbit a k p.1.1.1 ha1 hk p.1.1.2 χ hχ Qp hQp 0 + G p ∧
            (∀ (S : ℝ) (hS : 0 < S), expandingSlabRestriction u hu S =
              expandingPicard a b k p.1.1.1 S ha hk p.1.1.2 hS.le
                (expandingNonlinearReaction a k p.1.1.1 S ha ha1 hk p.1.1.2 m) (u 0)
                (expandingSlabRestriction u hu S)) ∧
            Tendsto (fun s => ‖u s - sampledCutoffProfileOrbit a k p.1.1.1 ha1 hk p.1.1.2 χ hχ Qp hQp s‖)
              atTop (𝓝 0)

attribute [local irreducible] HasContinuousCoordinateStableOrbits
  HasContinuousTorusCoordinateData cutoffProfileEndpoint expandingPicard
  sampledCutoffProfileOrbit expandingNonlinearReaction

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorCertificateRecipe
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The depth-five exterior certificate with a free real spatial variable. -/

namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure
open BoundaryCertificate (EnclosurePolynomial coefficient constant Row State)

def step (z₀ : ℤ) (n : ℕ) (xy : State) : State :=
  let M := constant 500000000
  let t := [coefficient (100000000*(n : ℤ)) (-33477607) 2]
  let s := [coefficient 0 z₀ 0, coefficient 0 100000000 0]
  let d := subPolynomial t M
  let x₀ := addPolynomial (mulPolynomial t xy.1.1) (mulPolynomial s xy.2.1)
  let x₁ := addPolynomial (mulPolynomial t xy.1.2) (mulPolynomial s xy.2.2)
  ((x₀,x₁), (subPolynomial (mulPolynomial d xy.2.1) x₀,
    subPolynomial (mulPolynomial d xy.2.2) x₁))

def state (z₀ : ℤ) : ℕ → State
  | 0 => ((constant 1,constant 0),(constant 0,constant 1))
  | n+1 => step z₀ n (state z₀ n)

def hermitian (z₀ : ℤ) (x y z w : EnclosurePolynomial) : EnclosurePolynomial :=
  addPolynomial
    (mulPolynomial (mulPolynomial (constant 500000000) (conjPolynomial x)) z)
    (mulPolynomial [coefficient 0 z₀ 0, coefficient 0 100000000 0]
      (subPolynomial (mulPolynomial (conjPolynomial x) w)
        (mulPolynomial (conjPolynomial y) z)))

def diagonal (z₀ : ℤ) : EnclosurePolynomial :=
  let xy := state z₀ 5
  hermitian z₀ xy.1.2 xy.2.2 xy.1.2 xy.2.2

def lowerOffDiagonal (z₀ : ℤ) : EnclosurePolynomial :=
  let xy := state z₀ 5
  hermitian z₀ xy.1.2 xy.2.2 xy.1.1 xy.2.1

def realCoefficients (as : EnclosurePolynomial) (N : ℕ) : EnclosurePolynomial :=
  (List.range N).map fun n : ℕ =>
    let a := (as[n]?).getD zero
    coefficient a.center.re 0 a.error

def negImagCoefficients (as : EnclosurePolynomial) (N : ℕ) : EnclosurePolynomial :=
  (List.range N).map fun n : ℕ =>
    let a := (as[n]?).getD zero
    coefficient (-a.center.im) 0 a.error

def determinantMargin (z₀ : ℤ) : EnclosurePolynomial :=
  [coefficient (1130*100000000^10*z₀) 0 0,
    coefficient (1130*100000000^11) 0 0]

def realBound : EnclosurePolynomial :=
  addPolynomial (mulPolynomial (constant 43) (realCoefficients (diagonal 270400000) 11))
    (mulPolynomial (constant 1000)
      (subPolynomial (realCoefficients (lowerOffDiagonal 270400000) 11)
        (determinantMargin 270400000)))

def imaginaryBound : EnclosurePolynomial :=
  subPolynomial (negImagCoefficients (lowerOffDiagonal 300000000) 9)
    (determinantMargin 300000000)

def positiveCoefficients (as : EnclosurePolynomial) : Bool :=
  as.all (fun a => decide (a.error < a.center.re))

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorCertificatePositivity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact positivity checks for the three finite exterior polynomials. -/

namespace DefocusingNLS.ExteriorCertificate

theorem diagonal_coefficients_positive :
    positiveCoefficients (realCoefficients (diagonal 270400000) 11) = true := by
  decide +kernel

theorem real_bound_coefficients_positive : positiveCoefficients realBound = true := by
  decide +kernel

theorem imaginary_bound_coefficients_positive : positiveCoefficients imaginaryBound = true := by
  decide +kernel

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coherent spatial polynomial enclosed by the K=5 exterior computation. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure
open BoundaryCertificate (PolynomialState EnclosesState polynomialStep stateMatrix
  polynomialStep_matrix constant_sound)

noncomputable def polynomialState (z₀ : ℤ) (b : ℝ) : ℕ → PolynomialState
  | 0 => ((1,0),(0,1))
  | n+1 => polynomialStep (C (500000000 : ℂ)) (inputS z₀) (inputT n b)
      (polynomialState z₀ b n)

theorem inputS_sound (z₀ : ℤ) :
    EnclosesPolynomial [BoundaryCertificate.coefficient 0 z₀ 0,
      BoundaryCertificate.coefficient 0 100000000 0] (inputS z₀) := by
  refine ⟨Complex.I*(z₀ : ℂ), C (Complex.I*(100000000 : ℂ)), ?_, ?_, rfl⟩
  · simp [Encloses, BoundaryCertificate.coefficient, GaussianInt.toComplex_def', mul_comm]
  · refine ⟨Complex.I*(100000000 : ℂ),0,?_,rfl,by simp⟩
    norm_num [Encloses, BoundaryCertificate.coefficient, GaussianInt.toComplex_def', mul_comm]

theorem inputT_sound (n : ℕ) (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    EnclosesPolynomial [BoundaryCertificate.coefficient (100000000*(n : ℤ)) (-33477607) 2]
      (inputT n b) := by
  refine ⟨(((100000000*(n : ℤ) : ℤ) : ℂ)-Complex.I*(100000000*b : ℝ)),
    0,?_,rfl,by simp only [inputT,mul_zero,add_zero]⟩
  change ‖(((100000000*(n : ℤ) : ℤ) : ℂ)-Complex.I*(100000000*b : ℝ))-
    ((⟨100000000*(n : ℤ),-33477607⟩ : GaussianInt) : ℂ)‖ ≤ 2
  have he : (((100000000*(n : ℤ) : ℤ) : ℂ)-Complex.I*(100000000*b : ℝ))-
      ((⟨100000000*(n : ℤ),-33477607⟩ : GaussianInt) : ℂ) =
        ((100000000*b-33477607 : ℝ) : ℂ)*(-Complex.I) := by
    rw [GaussianInt.toComplex_def']
    push_cast
    ring
  rw [he, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hb

theorem step_sound (z₀ : ℤ) (n : ℕ) (b : ℝ)
    (hb : |100000000*b-33477607| ≤ 2)
    {xy : BoundaryCertificate.State} {pq : PolynomialState} (h : EnclosesState xy pq) :
    EnclosesState (step z₀ n xy)
      (polynomialStep (C (500000000 : ℂ)) (inputS z₀) (inputT n b) pq) := by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := h
  have ht := inputT_sound n b hb
  have hs := inputS_sound z₀
  have hM := constant_sound 500000000
  have hd := subPolynomial_sound ht hM
  have hx₀' := addPolynomial_sound (mulPolynomial_sound ht hx₀) (mulPolynomial_sound hs hy₀)
  have hx₁' := addPolynomial_sound (mulPolynomial_sound ht hx₁) (mulPolynomial_sound hs hy₁)
  exact ⟨hx₀',hx₁',subPolynomial_sound (mulPolynomial_sound hd hy₀) hx₀',
    subPolynomial_sound (mulPolynomial_sound hd hy₁) hx₁'⟩

theorem state_sound (z₀ : ℤ) (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) (n : ℕ) :
    EnclosesState (state z₀ n) (polynomialState z₀ b n) := by
  induction n with
  | zero =>
    exact ⟨by simpa [state,polynomialState] using constant_sound 1,
      by simpa [state,polynomialState] using constant_sound 0,
      by simpa [state,polynomialState] using constant_sound 0,
      by simpa [state,polynomialState] using constant_sound 1⟩
  | succ n ih => exact step_sound z₀ n b hb ih

attribute [local irreducible] polynomialState

/-- Evaluation gives the actual forward matrix, with its exact integer scale. -/
theorem polynomialState_eval_scaled (z₀ : ℤ) (b v : ℝ) (N : ℕ) (i j : Fin 2) :
    (stateMatrix (polynomialState z₀ b N) i j).eval (v : ℂ) =
      (100000000 : ℂ)^N*
        forwardProduct 5 (Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ))
          (-Complex.I*(b : ℂ)) N i j := by
  induction N generalizing i j with
  | zero => fin_cases i <;> fin_cases j <;> simp [polynomialState,stateMatrix,forwardProduct]
  | succ N ih =>
    rw [polynomialState, polynomialStep_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, eval_add, eval_mul, ih]
    have ht := inputT_eval_scaled N b v
    have hs := inputS_eval_scaled z₀ v
    fin_cases i <;> fin_cases j <;>
      simp [forwardProduct, forwardMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        eval_sub, eval_neg, eval_C, ht, hs, pow_succ] <;> ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorFormPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified K=5 polynomials are the actual transported exterior form. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure
open BoundaryCertificate (EnclosurePolynomial EnclosesState stateMatrix constant_sound)

attribute [local irreducible] state polynomialState

noncomputable def formPolynomial (z₀ : ℤ) (b : ℝ) (i j : Fin 2) : Polynomial ℂ :=
  let T := stateMatrix (polynomialState z₀ b 5)
  C (500000000 : ℂ)*conjugatePolynomial (T 0 i)*T 0 j+
    inputS z₀*(conjugatePolynomial (T 0 i)*T 1 j-conjugatePolynomial (T 1 i)*T 0 j)

theorem hermitian_sound (z₀ : ℤ)
    {x y z w : EnclosurePolynomial} {p q r t : Polynomial ℂ}
    (hx : EnclosesPolynomial x p) (hy : EnclosesPolynomial y q)
    (hz : EnclosesPolynomial z r) (hw : EnclosesPolynomial w t) :
    EnclosesPolynomial (hermitian z₀ x y z w)
      (C (500000000 : ℂ)*conjugatePolynomial p*r+
        inputS z₀*(conjugatePolynomial p*t-conjugatePolynomial q*r)) := by
  exact addPolynomial_sound
    (mulPolynomial_sound (mulPolynomial_sound (constant_sound 500000000)
      (conjPolynomial_sound hx)) hz)
    (mulPolynomial_sound (inputS_sound z₀)
      (subPolynomial_sound (mulPolynomial_sound (conjPolynomial_sound hx) hw)
        (mulPolynomial_sound (conjPolynomial_sound hy) hz)))

theorem diagonal_sound (z₀ : ℤ) (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    EnclosesPolynomial (diagonal z₀) (formPolynomial z₀ b 1 1) := by
  obtain ⟨_,hx,_,hy⟩ := state_sound z₀ b hb 5
  exact hermitian_sound z₀ hx hy hx hy

theorem lowerOffDiagonal_sound (z₀ : ℤ) (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    EnclosesPolynomial (lowerOffDiagonal z₀) (formPolynomial z₀ b 1 0) := by
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := state_sound z₀ b hb 5
  exact hermitian_sound z₀ hx₁ hy₁ hx₀ hy₀

/-- The degree-truncated checks must be applied to this same coherent form. -/
theorem formPolynomial_eval (z₀ : ℤ) (b v : ℝ) (i j : Fin 2) :
    (formPolynomial z₀ b i j).eval (v : ℂ) =
      (100000000 : ℂ)^11*
        forwardFormEntry 5 (Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ))
          (forwardProduct 5 (Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ))
            (-Complex.I*(b : ℂ)) 5) i j := by
  let T := forwardProduct 5 (Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ))
    (-Complex.I*(b : ℂ)) 5
  have he : (fun i j => (stateMatrix (polynomialState z₀ b 5) i j).eval (v : ℂ)) =
      (100000000 : ℂ)^5 • T := by
    ext i j
    exact polynomialState_eval_scaled z₀ b v 5 i j
  unfold formPolynomial
  simp only [eval_add,eval_mul,eval_sub,eval_C,conjugatePolynomial_eval_real]
  rw [inputS_eval_scaled]
  change forwardFormEntry 500000000
    ((100000000 : ℂ)*(Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ)))
    (fun i j => (stateMatrix (polynomialState z₀ b 5) i j).eval (v : ℂ)) i j = _
  rw [show (500000000 : ℝ) = 100000000*5 by norm_num, he]
  have hscale := forwardFormEntry_real_scaling (100000000 : ℝ)
    ((100000000 : ℝ)^5) 5 (Complex.I*(((z₀ : ℝ)/100000000+v : ℝ) : ℂ)) T i j
  push_cast at hscale ⊢
  rw [hscale]
  dsimp only [T]
  push_cast
  congr 1
  ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomialDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The K=5 spatial form has the coherent degrees used by its certificate. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate
open BoundaryCertificate (stateMatrix polynomialStep)

theorem state_entry_succ_zero (z₀ : ℤ) (b : ℝ) (n : ℕ) (j : Fin 2) :
    stateMatrix (polynomialState z₀ b (n+1)) 0 j =
      inputT n b*stateMatrix (polynomialState z₀ b n) 0 j+
        inputS z₀*stateMatrix (polynomialState z₀ b n) 1 j := by
  fin_cases j <;> rfl

theorem state_entry_succ_one (z₀ : ℤ) (b : ℝ) (n : ℕ) (j : Fin 2) :
    stateMatrix (polynomialState z₀ b (n+1)) 1 j =
      (inputT n b-C (500000000 : ℂ))*stateMatrix (polynomialState z₀ b n) 1 j-
        stateMatrix (polynomialState z₀ b (n+1)) 0 j := by
  fin_cases j <;> rfl

theorem state_column_degree (z₀ : ℤ) (b : ℝ) (n : ℕ) (i j : Fin 2) :
    (stateMatrix (polynomialState z₀ b (n+1)) i j).natDegree ≤ n+j.val := by
  induction n generalizing i j with
  | zero =>
    have ht := inputT_degree 0 b
    have hs := inputS_degree z₀
    have hd : (inputT 0 b-C (500000000 : ℂ)-inputS z₀).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le (ht.trans (by omega)) (by rw [natDegree_C]; omega))) hs)
    fin_cases i <;> fin_cases j
    · simpa [polynomialState,polynomialStep,stateMatrix] using ht
    · simpa [polynomialState,polynomialStep,stateMatrix] using hs
    · simpa [polynomialState,polynomialStep,stateMatrix] using ht
    · simpa [polynomialState,polynomialStep,stateMatrix] using hd
  | succ n ih =>
    let P := stateMatrix (polynomialState z₀ b (n+1))
    have ht := inputT_degree (n+1) b
    have hD : (inputT (n+1) b-C (500000000 : ℂ)).natDegree ≤ 0 :=
      (natDegree_sub_le _ _).trans (max_le ht (by rw [natDegree_C]))
    have hx : (inputT (n+1) b*P 0 j+inputS z₀*P 1 j).natDegree ≤ (n+1)+j.val := by
      apply natDegree_add_le_of_degree_le
      · exact natDegree_mul_le.trans ((add_le_add ht (ih 0 j)).trans (by omega))
      · exact natDegree_mul_le.trans ((add_le_add (inputS_degree z₀) (ih 1 j)).trans (by omega))
    have hy : ((inputT (n+1) b-C (500000000 : ℂ))*P 1 j-
        (inputT (n+1) b*P 0 j+inputS z₀*P 1 j)).natDegree ≤ (n+1)+j.val := by
      apply (natDegree_sub_le _ _).trans
      apply max_le _ hx
      exact natDegree_mul_le.trans ((add_le_add hD (ih 1 j)).trans (by omega))
    fin_cases i
    · convert! (congrArg Polynomial.natDegree
        (state_entry_succ_zero z₀ b (n+1) j)).le.trans hx using 1
    · have he := state_entry_succ_one z₀ b (n+1) j
      have he' := state_entry_succ_zero z₀ b (n+1) j
      have he'' := he.trans (congrArg (fun v =>
        (inputT (n+1) b-C (500000000 : ℂ))*P 1 j-v) he')
      convert! (congrArg Polynomial.natDegree he'').le.trans hy using 1
      all_goals try with_reducible_and_instances rfl

attribute [local irreducible] polynomialState

theorem form_last_row (z₀ : ℤ) (b : ℝ) (i j : Fin 2) :
    let T := stateMatrix (polynomialState z₀ b 5)
    let P := stateMatrix (polynomialState z₀ b 4)
    let d := inputT 4 b-C (500000000 : ℂ)
    formPolynomial z₀ b i j = C (500000000 : ℂ)*conjugatePolynomial (T 0 i)*T 0 j+
      inputS z₀*(d*conjugatePolynomial (T 0 i)*P 1 j-
        conjugatePolynomial d*conjugatePolynomial (P 1 i)*T 0 j) := by
  dsimp only
  have hy (k : Fin 2) : stateMatrix (polynomialState z₀ b 5) 1 k =
      (inputT 4 b-C (500000000 : ℂ))*stateMatrix (polynomialState z₀ b 4) 1 k-
        stateMatrix (polynomialState z₀ b 5) 0 k := by
    exact state_entry_succ_one z₀ b 4 k
  unfold formPolynomial
  dsimp only
  rw [hy i, hy j]
  simp only [conjugatePolynomial, Polynomial.map_sub, Polynomial.map_mul]
  ring

/-- In particular d has degree ≤10, and the lower off-diagonal entry degree ≤9. -/
theorem form_degree (z₀ : ℤ) (b : ℝ) (j : Fin 2) :
    (formPolynomial z₀ b 1 j).natDegree ≤ 9+j.val := by
  rw [form_last_row]
  have hT (i j : Fin 2) := state_column_degree z₀ b 4 i j
  have hP (i j : Fin 2) := state_column_degree z₀ b 3 i j
  have hd : (inputT 4 b-C (500000000 : ℂ)).natDegree ≤ 0 :=
    natDegree_sub_le_of_le (inputT_degree 4 b) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hc (p : Polynomial ℂ) := conjugatePolynomial_degree p
  have hfirst : (C (500000000 : ℂ)*conjugatePolynomial
      (stateMatrix (polynomialState z₀ b 5) 0 1)*
      stateMatrix (polynomialState z₀ b 5) 0 j).natDegree ≤ 9+j.val := by
    exact natDegree_mul_le.trans
      ((add_le_add ((natDegree_C_mul_le _ _).trans ((hc _).trans (hT 0 1)))
        (hT 0 j)).trans (by omega))
  have ha : ((inputT 4 b-C (500000000 : ℂ))*
      conjugatePolynomial (stateMatrix (polynomialState z₀ b 5) 0 1)*
      stateMatrix (polynomialState z₀ b 4) 1 j).natDegree ≤ 8+j.val := by
    exact natDegree_mul_le.trans
      ((add_le_add (natDegree_mul_le.trans (add_le_add hd ((hc _).trans (hT 0 1))))
        (hP 1 j)).trans (by omega))
  have hb : (conjugatePolynomial (inputT 4 b-C (500000000 : ℂ))*
      conjugatePolynomial (stateMatrix (polynomialState z₀ b 4) 1 1)*
      stateMatrix (polynomialState z₀ b 5) 0 j).natDegree ≤ 8+j.val := by
    exact natDegree_mul_le.trans
      ((add_le_add (natDegree_mul_le.trans (add_le_add ((hc _).trans hd)
        ((hc _).trans (hP 1 1)))) (hT 0 j)).trans (by omega))
  apply natDegree_add_le_of_degree_le hfirst
  exact natDegree_mul_le.trans
    ((add_le_add (inputS_degree z₀) ((natDegree_sub_le _ _).trans (max_le ha hb))).trans
      (by omega))

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorLeadingCoefficient
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two leading column coefficients needed for the imaginary-part cancellation. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate
open BoundaryCertificate (stateMatrix polynomialStep)

theorem state_leading (z₀ : ℤ) (b : ℝ) (n : ℕ) (j : Fin 2) :
    (stateMatrix (polynomialState z₀ b (n+1)) 0 j).coeff (n+j.val) =
        (-Complex.I*(100000000 : ℂ))^n*firstLeading b j ∧
    (stateMatrix (polynomialState z₀ b (n+1)) 1 j).coeff (n+j.val) =
        -((-Complex.I*(100000000 : ℂ))^n*firstLeading b j) := by
  induction n with
  | zero =>
    fin_cases j <;>
      simp [polynomialState,polynomialStep,stateMatrix,inputT,inputS,firstLeading]
    ring
  | succ n ih =>
    have hz (i : Fin 2) :
        (stateMatrix (polynomialState z₀ b (n+1)) i j).coeff ((n+j.val)+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((state_column_degree z₀ b n i j).trans_lt
        (Nat.lt_succ_self _))
    have hx : (stateMatrix (polynomialState z₀ b ((n+1)+1)) 0 j).coeff ((n+j.val)+1) =
        (Complex.I*(100000000 : ℂ))*
          (stateMatrix (polynomialState z₀ b (n+1)) 1 j).coeff (n+j.val) := by
      rw [state_entry_succ_zero,coeff_add,coeff_inputS_mul]
      simp only [inputT,coeff_C_mul,hz,mul_zero,zero_add]
    have he : (n+1)+j.val = (n+j.val)+1 := by omega
    constructor
    · rw [he,hx,ih.2,pow_succ]
      ring
    · rw [he,state_entry_succ_one,sub_mul,coeff_sub,coeff_sub]
      simp only [inputT,coeff_C_mul,hz,mul_zero,sub_self,zero_sub]
      rw [hx,ih.2,pow_succ]
      ring

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorRealProjection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real and negative-imaginary coefficient projection for the exterior checks. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure

noncomputable def realProjection (p : Polynomial ℂ) : Polynomial ℂ :=
  C (1/2 : ℂ)*(p+conjugatePolynomial p)

noncomputable def negImagProjection (p : Polynomial ℂ) : Polynomial ℂ :=
  C (Complex.I/2)*(p-conjugatePolynomial p)

theorem coeff_realProjection (p : Polynomial ℂ) (n : ℕ) :
    (realProjection p).coeff n = ((p.coeff n).re : ℂ) := by
  simp only [realProjection,coeff_C_mul,coeff_add,coeff_conjugatePolynomial]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem coeff_negImagProjection (p : Polynomial ℂ) (n : ℕ) :
    (negImagProjection p).coeff n = (-((p.coeff n).im) : ℂ) := by
  simp only [negImagProjection,coeff_C_mul,coeff_sub,coeff_conjugatePolynomial]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem realProjection_degree (p : Polynomial ℂ) :
    (realProjection p).natDegree ≤ p.natDegree :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_add_le_of_degree_le le_rfl (conjugatePolynomial_degree p))

theorem realProjection_eval (p : Polynomial ℂ) (v : ℝ) :
    (realProjection p).eval (v : ℂ) = ((p.eval (v : ℂ)).re : ℂ) := by
  simp only [realProjection,eval_mul,eval_C,eval_add,conjugatePolynomial_eval_real]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem negImagProjection_eval (p : Polynomial ℂ) (v : ℝ) :
    (negImagProjection p).eval (v : ℂ) = (-((p.eval (v : ℂ)).im) : ℂ) := by
  simp only [negImagProjection,eval_mul,eval_C,eval_sub,conjugatePolynomial_eval_real]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

theorem realCoefficients_sound {as : BoundaryCertificate.EnclosurePolynomial}
    {p : Polynomial ℂ} (hp : EnclosesPolynomial as p) (N : ℕ)
    (hdeg : p.natDegree < N) :
    EnclosesPolynomial (realCoefficients as N) (realProjection p) := by
  apply enclosesPolynomial_of_coefficients
  intro n
  rw [coeff_realProjection]
  by_cases hn : n < N
  · simpa [realCoefficients, List.getElem?_map, hn, BoundaryCertificate.coefficient] using
      realPart_sound (coefficient_sound hp n)
  · have hz := coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_lt hn))
    simpa [realCoefficients, List.getElem?_map, hn, hz] using zero_sound

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorImaginaryDegree
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The highest off-diagonal coefficient is real for the entire parameter family. -/

open Polynomial Matrix
namespace DefocusingNLS.ExteriorCertificate
open BoundaryCertificate (stateMatrix)

attribute [local irreducible] polynomialState

theorem form_top_imaginary_zero (z₀ : ℤ) (b : ℝ) :
    ((formPolynomial z₀ b 1 0).coeff 9).im = 0 := by
  let T := stateMatrix (polynomialState z₀ b 5)
  let P := stateMatrix (polynomialState z₀ b 4)
  let d : ℂ := (((100000000*4 : ℤ) : ℂ)-Complex.I*(100000000*b : ℝ))-500000000
  let E : Polynomial ℂ := C d*conjugatePolynomial (T 0 1)*P 1 0-
    C (star d)*conjugatePolynomial (P 1 1)*T 0 0
  have hd : inputT 4 b-C (500000000 : ℂ) = C d := by
    simp only [inputT,d,map_sub]
    norm_num
  have hform : formPolynomial z₀ b 1 0 =
      C (500000000 : ℂ)*(conjugatePolynomial (T 0 1)*T 0 0)+inputS z₀*E := by
    rw [form_last_row]
    rw [hd]
    simp only [conjugatePolynomial,Polynomial.map_C,starRingEnd_apply]
    dsimp only [E,T,P]
    simp only [conjugatePolynomial]
    ring
  have hT (i j : Fin 2) : (T i j).natDegree ≤ 4+j.val := state_column_degree z₀ b 4 i j
  have hP (i j : Fin 2) : (P i j).natDegree ≤ 3+j.val := state_column_degree z₀ b 3 i j
  have hA : (conjugatePolynomial (T 0 1)*P 1 0).natDegree ≤ 8 :=
    natDegree_mul_le.trans (add_le_add ((conjugatePolynomial_degree _).trans (hT 0 1)) (hP 1 0))
  have hB : (conjugatePolynomial (P 1 1)*T 0 0).natDegree ≤ 8 :=
    natDegree_mul_le.trans (add_le_add ((conjugatePolynomial_degree _).trans (hP 1 1)) (hT 0 0))
  have hE : E.natDegree ≤ 8 := by
    dsimp only [E]
    rw [mul_assoc,mul_assoc]
    exact (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le d _).trans hA)
      ((natDegree_C_mul_le (star d) _).trans hB))
  have hE9 : E.coeff 9 = 0 := coeff_eq_zero_of_natDegree_lt (hE.trans_lt (by decide))
  have hF9 : (conjugatePolynomial (T 0 1)*T 0 0).coeff 9 =
      star ((T 0 1).coeff 5)*(T 0 0).coeff 4 := by
    simpa only [coeff_conjugatePolynomial] using
      (coeff_mul_add_eq_of_natDegree_le
        (show (conjugatePolynomial (T 0 1)).natDegree ≤ 5 from
          (conjugatePolynomial_degree _).trans (hT 0 1))
        (show (T 0 0).natDegree ≤ 4 from hT 0 0))
  have hA8 : (conjugatePolynomial (T 0 1)*P 1 0).coeff 8 =
      star ((T 0 1).coeff 5)*(P 1 0).coeff 3 := by
    simpa only [coeff_conjugatePolynomial] using
      (coeff_mul_add_eq_of_natDegree_le
        (show (conjugatePolynomial (T 0 1)).natDegree ≤ 5 from
          (conjugatePolynomial_degree _).trans (hT 0 1))
        (show (P 1 0).natDegree ≤ 3 from hP 1 0))
  have hB8 : (conjugatePolynomial (P 1 1)*T 0 0).coeff 8 =
      star ((P 1 1).coeff 4)*(T 0 0).coeff 4 := by
    simpa only [coeff_conjugatePolynomial] using
      (coeff_mul_add_eq_of_natDegree_le
        (show (conjugatePolynomial (P 1 1)).natDegree ≤ 4 from
          (conjugatePolynomial_degree _).trans (hP 1 1))
        (show (T 0 0).natDegree ≤ 4 from hT 0 0))
  have hE8 : E.coeff 8 = d*(star ((T 0 1).coeff 5)*(P 1 0).coeff 3)-
      star d*(star ((P 1 1).coeff 4)*(T 0 0).coeff 4) := by
    simp only [E,mul_assoc,coeff_sub,coeff_C_mul,hA8,hB8]
  have ht₁ := (state_leading z₀ b 4 1).1
  have ht₀ := (state_leading z₀ b 4 0).1
  have hp₀ := (state_leading z₀ b 3 0).2
  have hp₁ := (state_leading z₀ b 3 1).2
  change (T 0 1).coeff 5 = _ at ht₁
  change (T 0 0).coeff 4 = _ at ht₀
  change (P 1 0).coeff 3 = _ at hp₀
  change (P 1 1).coeff 4 = _ at hp₁
  rw [hform,coeff_add,coeff_C_mul,coeff_inputS_mul,hE9,mul_zero,zero_add,hF9,hE8,
    ht₁,ht₀,hp₀,hp₁]
  norm_num [firstLeading,d,pow_succ,Complex.mul_re,Complex.mul_im]
  ring

theorem imaginary_form_degree (z₀ : ℤ) (b : ℝ) :
    (negImagProjection (formPolynomial z₀ b 1 0)).natDegree ≤ 8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_negImagProjection]
  by_cases h : n=9
  · subst n
    simp only [form_top_imaginary_zero,neg_zero,Complex.ofReal_zero]
  · have hz : (formPolynomial z₀ b 1 0).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt ((form_degree z₀ b 0).trans_lt (by simp; omega))
    simp [hz]

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPositiveEvaluation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive coefficient enclosures imply the actual exterior inequalities. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure

theorem positiveCoefficients_get {as : BoundaryCertificate.EnclosurePolynomial}
    (h : positiveCoefficients as = true) (n : ℕ) (hn : n < as.length) :
    (as[n]?.getD zero).error < (as[n]?.getD zero).center.re := by
  have ha : ∀ a ∈ as, a.error < a.center.re := by
    simpa only [positiveCoefficients,List.all_eq_true,decide_eq_true_eq] using h
  simpa only [List.getElem?_eq_getElem hn,Option.getD_some] using
    ha as[n] (List.getElem_mem hn)

theorem positive_eval_of_positiveCoefficients
    (as : BoundaryCertificate.EnclosurePolynomial) (p : Polynomial ℂ) (N : ℕ)
    (hN : 0 < N) (hlen : as.length = N) (hpos : positiveCoefficients as = true)
    (hp : EnclosesPolynomial as p) (hdeg : p.natDegree < N)
    (v : ℝ) (hv : 0 ≤ v) : 0 < (p.eval (v : ℂ)).re := by
  have hc (n : ℕ) (hn : n < N) : 0 < (p.coeff n).re := by
    apply realPart_pos (coefficient_sound hp n)
    exact positiveCoefficients_get hpos n (by omega)
  rw [eval_re_eq_sum p N hdeg]
  apply Finset.sum_pos'
  · intro n hn
    exact mul_nonneg (hc n (Finset.mem_range.mp hn)).le (pow_nonneg hv n)
  · exact ⟨0,Finset.mem_range.mpr hN,by simpa using hc 0 hN⟩

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorPolynomialInequalities
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first two exterior certificate inequalities for the coherent polynomial family. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure
open BoundaryCertificate (constant_sound)

theorem margin_sound (z₀ : ℤ) :
    EnclosesPolynomial (determinantMargin z₀) (marginPolynomial z₀) := by
  refine ⟨((1130*100000000^10*z₀ : ℤ) : ℂ),
    C ((1130*100000000^11 : ℤ) : ℂ),?_,constant_sound _,rfl⟩
  simp [Encloses,BoundaryCertificate.coefficient,GaussianInt.toComplex_def']

noncomputable def realBoundPolynomial (b : ℝ) : Polynomial ℂ :=
  C 43*realProjection (formPolynomial 270400000 b 1 1)+
    C 1000*(realProjection (formPolynomial 270400000 b 1 0)-marginPolynomial 270400000)

theorem realBound_sound (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    EnclosesPolynomial realBound (realBoundPolynomial b) := by
  have hd := realCoefficients_sound (diagonal_sound 270400000 b hb) 11
    ((form_degree 270400000 b 1).trans_lt (by decide))
  have hc := realCoefficients_sound (lowerOffDiagonal_sound 270400000 b hb) 11
    ((form_degree 270400000 b 0).trans_lt (by decide))
  exact addPolynomial_sound (mulPolynomial_sound (constant_sound 43) hd)
    (mulPolynomial_sound (constant_sound 1000) (subPolynomial_sound hc (margin_sound _)))

theorem realBoundPolynomial_degree (b : ℝ) : (realBoundPolynomial b).natDegree ≤ 10 := by
  have hd : (realProjection (formPolynomial 270400000 b 1 1)).natDegree ≤ 10 :=
    (realProjection_degree _).trans (form_degree 270400000 b 1)
  have hc : (realProjection (formPolynomial 270400000 b 1 0)).natDegree ≤ 10 :=
    (realProjection_degree _).trans ((form_degree 270400000 b 0).trans (by decide))
  apply natDegree_add_le_of_degree_le ((natDegree_C_mul_le 43 _).trans hd)
  exact (natDegree_C_mul_le 1000 _).trans ((natDegree_sub_le _ _).trans
    (max_le hc ((margin_degree _).trans (by decide))))

theorem diagonal_polynomial_positive (b v : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hv : 0 ≤ v) :
    0 < ((formPolynomial 270400000 b 1 1).eval (v : ℂ)).re := by
  have hd := realCoefficients_sound (diagonal_sound 270400000 b hb) 11
    ((form_degree 270400000 b 1).trans_lt (by decide))
  have h := positive_eval_of_positiveCoefficients
    (realCoefficients (diagonal 270400000) 11)
    (realProjection (formPolynomial 270400000 b 1 1)) 11 (by decide)
    (by simp [realCoefficients]) diagonal_coefficients_positive hd
    (((realProjection_degree _).trans (form_degree 270400000 b 1)).trans_lt (by decide)) v hv
  simpa only [realProjection_eval,Complex.ofReal_re] using h

theorem real_bound_polynomial_positive (b v : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hv : 0 ≤ v) :
    0 < ((realBoundPolynomial b).eval (v : ℂ)).re := by
  exact positive_eval_of_positiveCoefficients realBound (realBoundPolynomial b) 11
    (by decide) (by decide +kernel) real_bound_coefficients_positive
    (realBound_sound b hb) ((realBoundPolynomial_degree b).trans_lt (by decide)) v hv

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorImaginaryProjection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The final coefficient projection and the third exterior polynomial inequality. -/

open Polynomial
namespace DefocusingNLS.ExteriorCertificate
open GaussianEnclosure

attribute [local irreducible] state polynomialState

theorem negImagPart_sound {a : GaussianEnclosure} {z : ℂ} (ha : a.Encloses z) :
    (BoundaryCertificate.coefficient (-a.center.im) 0 a.error).Encloses (-z.im : ℂ) := by
  have h := (Complex.abs_im_le_norm (z-(a.center : ℂ))).trans ha
  rw [Complex.sub_im, ← GaussianInt.intCast_im] at h
  change ‖(-z.im : ℂ)-GaussianInt.toComplex ⟨-a.center.im,0⟩‖ ≤ _
  have hc : GaussianInt.toComplex ⟨-a.center.im,0⟩ = ((-(a.center.im : ℝ)) : ℂ) := by
    rw [GaussianInt.toComplex_def',Int.cast_zero,zero_mul,add_zero]
    norm_cast
  rw [hc, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  simpa only [BoundaryCertificate.coefficient,neg_sub_neg,abs_sub_comm] using h

theorem negImagCoefficients_sound {as : BoundaryCertificate.EnclosurePolynomial}
    {p : Polynomial ℂ} (hp : EnclosesPolynomial as p) (N : ℕ)
    (hdeg : (negImagProjection p).natDegree < N) :
    EnclosesPolynomial (negImagCoefficients as N) (negImagProjection p) := by
  apply enclosesPolynomial_of_coefficients
  intro n
  by_cases hn : n < N
  · rw [coeff_negImagProjection]
    simpa [negImagCoefficients,List.getElem?_map,hn,BoundaryCertificate.coefficient] using
      negImagPart_sound (coefficient_sound hp n)
  · have hz := coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_lt hn))
    rw [hz]
    simpa [negImagCoefficients,List.getElem?_map,hn] using zero_sound

noncomputable def imaginaryBoundPolynomial (b : ℝ) : Polynomial ℂ :=
  negImagProjection (formPolynomial 300000000 b 1 0)-marginPolynomial 300000000

theorem imaginaryBound_sound (b : ℝ) (hb : |100000000*b-33477607| ≤ 2) :
    EnclosesPolynomial imaginaryBound (imaginaryBoundPolynomial b) :=
  subPolynomial_sound (negImagCoefficients_sound (lowerOffDiagonal_sound _ b hb) 9
    ((imaginary_form_degree _ b).trans_lt (by decide))) (margin_sound _)

theorem imaginaryBoundPolynomial_degree (b : ℝ) :
    (imaginaryBoundPolynomial b).natDegree ≤ 8 :=
  (natDegree_sub_le _ _).trans (max_le (imaginary_form_degree _ b)
    ((margin_degree _).trans (by decide)))

theorem imaginary_bound_polynomial_positive (b v : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hv : 0 ≤ v) :
    0 < ((imaginaryBoundPolynomial b).eval (v : ℂ)).re :=
  positive_eval_of_positiveCoefficients imaginaryBound (imaginaryBoundPolynomial b) 9
    (by decide) (by decide +kernel) imaginary_bound_coefficients_positive
    (imaginaryBound_sound b hb) ((imaginaryBoundPolynomial_degree b).trans_lt (by decide)) v hv

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorFormBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Three inequalities for the forward matrix on whole rays. -/

namespace DefocusingNLS.ExteriorCertificate
open Polynomial

theorem form_eval_re (z₀ : ℤ) (b Z : ℝ) (i j : Fin 2) :
    ((formPolynomial z₀ b i j).eval ((Z-(z₀ : ℝ)/100000000 : ℝ) : ℂ)).re =
      (100000000 : ℝ)^11*(exteriorForm b Z i j).re := by
  rw [formPolynomial_eval, show (z₀ : ℝ)/100000000+(Z-(z₀ : ℝ)/100000000)=Z by ring]
  change (((100000000 : ℝ)^11 : ℂ)*exteriorForm b Z i j).re = _
  norm_num [Complex.mul_re,Complex.mul_im]

theorem form_eval_im (z₀ : ℤ) (b Z : ℝ) (i j : Fin 2) :
    ((formPolynomial z₀ b i j).eval ((Z-(z₀ : ℝ)/100000000 : ℝ) : ℂ)).im =
      (100000000 : ℝ)^11*(exteriorForm b Z i j).im := by
  rw [formPolynomial_eval, show (z₀ : ℝ)/100000000+(Z-(z₀ : ℝ)/100000000)=Z by ring]
  change (((100000000 : ℝ)^11 : ℂ)*exteriorForm b Z i j).im = _
  norm_num [Complex.mul_re,Complex.mul_im]

theorem exterior_diagonal_positive (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 2704/1000 ≤ Z) :
    0 < (exteriorForm b Z 1 1).re := by
  have hv : 0 ≤ Z-(270400000 : ℝ)/100000000 := by norm_num <;> linarith
  have h := diagonal_polynomial_positive b (Z-270400000/100000000) hb hv
  have he := form_eval_re 270400000 b Z 1 1
  norm_num at h he
  rw [he] at h
  linarith

theorem exterior_real_bound (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 2704/1000 ≤ Z) :
    0 < (43/1000 : ℝ)*(exteriorForm b Z 1 1).re+
      (exteriorForm b Z 1 0).re-1130*Z := by
  have hv : 0 ≤ Z-(270400000 : ℝ)/100000000 := by norm_num <;> linarith
  have h := real_bound_polynomial_positive b (Z-270400000/100000000) hb hv
  simp only [realBoundPolynomial,eval_add,eval_mul,eval_C,eval_sub,
    realProjection_eval,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im] at h
  norm_num at h
  have hd := form_eval_re 270400000 b Z 1 1
  have hc := form_eval_re 270400000 b Z 1 0
  have hm := margin_eval_re 270400000 Z
  norm_num at hd hc hm
  rw [hd,hc,hm] at h
  nlinarith

theorem exterior_imaginary_bound (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 3 ≤ Z) :
    0 < -(exteriorForm b Z 1 0).im-1130*Z := by
  have hv : 0 ≤ Z-(300000000 : ℝ)/100000000 := by norm_num <;> linarith
  have h := imaginary_bound_polynomial_positive b (Z-300000000/100000000) hb hv
  simp only [imaginaryBoundPolynomial,eval_sub,negImagProjection_eval,
    Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at h
  have hc := form_eval_im 300000000 b Z 1 0
  have hm := margin_eval_re 300000000 Z
  norm_num at h hc hm
  rw [hc,hm] at h
  nlinarith

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorQuotientDisk
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing and the exact exterior disk for the true outgoing logarithmic derivative. -/

namespace DefocusingNLS.ExteriorCertificate

theorem exterior_slow_nonzero (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 2704/1000 ≤ Z) :
    regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ)) ≠ 0 := by
  have hZ0 : Z ≠ 0 := by linarith
  have hx : (-Complex.I*(Z : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hZ0)
  have hjet := regularizedSlowSolution_jet_nonzero (-Complex.I*(b : ℂ)) 6
    (-Complex.I*(Z : ℂ)) (by simp) (by simp) hx
  exact hermitianPairForm_first_ne_zero _ _ _ _ _
    (exterior_diagonal_positive b Z hb hZ) (slow_exterior_pairForm b Z hZ0)
    (hjet.imp_right neg_ne_zero.mpr)

theorem exterior_slow_quotient_disk (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 2704/1000 ≤ Z) :
    ‖(-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))/
        regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))+
        exteriorForm b Z 1 0/((exteriorForm b Z 1 1).re : ℂ)‖ ≤
      Z*‖(forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det‖/
        (exteriorForm b Z 1 1).re := by
  have hZ0 : Z ≠ 0 := by linarith
  have hd := exterior_diagonal_positive b Z hb hZ
  have he := forwardFormEntry_determinant 5 Z
    (forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5)
  change (exteriorForm b Z 0 0).re*(exteriorForm b Z 1 1).re-
    Complex.normSq (exteriorForm b Z 0 1) = _ at he
  have hdet : (exteriorForm b Z 0 0).re*(exteriorForm b Z 1 1).re-
      Complex.normSq (exteriorForm b Z 0 1) =
      -(Z*‖(forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det‖)^2 := by
    rw [he,Complex.normSq_eq_norm_sq]
    ring
  have h := hermitianPairForm_quotient_disk _ _ _ _ _ _ hd
    (mul_nonneg (by linarith) (norm_nonneg _)) (exterior_slow_nonzero b Z hb hZ)
    (slow_exterior_pairForm b Z hZ0) hdet
  have hc : star (exteriorForm b Z 0 1) = exteriorForm b Z 1 0 :=
    forwardFormEntry_hermitian 5 _ _ (by simp) 1 0
  rwa [hc] at h

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ExteriorQuotientBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified real and imaginary bounds for the outgoing quotient. -/

namespace DefocusingNLS.ExteriorCertificate

theorem exterior_quotient_real_bound (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 2704/1000 ≤ Z) :
    ((-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))/
      regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))).re < 43/1000 := by
  let j := (-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))/
    regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))
  let c := exteriorForm b Z 1 0
  let d := (exteriorForm b Z 1 1).re
  let D := ‖(forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det‖
  have hd : 0 < d := exterior_diagonal_positive b Z hb hZ
  have hnorm : ‖j+c/(d : ℂ)‖ ≤ Z*D/d := exterior_slow_quotient_disk b Z hb hZ
  have hre := (le_abs_self (j+c/(d : ℂ)).re).trans
    ((Complex.abs_re_le_norm _).trans hnorm)
  rw [Complex.add_re,quotient_component_re] at hre
  have hmul := (le_div_iff₀ hd).mp hre
  have he : (j.re+c.re/d)*d=j.re*d+c.re := by
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
  rw [he] at hmul
  have hD : D < 1130 := exterior_forward_det_bound b Z hb
  have hR := exterior_real_bound b Z hb hZ
  have hZD : Z*D < 1130*Z := by nlinarith
  change j.re < 43/1000
  by_contra hn
  have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hn) hd.le
  dsimp only [c,d] at hmul hh
  nlinarith

theorem exterior_quotient_imaginary_positive (b Z : ℝ)
    (hb : |100000000*b-33477607| ≤ 2) (hZ : 3 ≤ Z) :
    0 < ((-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))/
      regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))).im := by
  have hZ' : 2704/1000 ≤ Z := by linarith
  let j := (-deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6) (-Complex.I*(Z : ℂ)))/
    regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (-Complex.I*(Z : ℂ))
  let c := exteriorForm b Z 1 0
  let d := (exteriorForm b Z 1 1).re
  let D := ‖(forwardProduct 5 (Complex.I*(Z : ℂ)) (-Complex.I*(b : ℂ)) 5).det‖
  have hd : 0 < d := exterior_diagonal_positive b Z hb hZ'
  have hnorm : ‖j+c/(d : ℂ)‖ ≤ Z*D/d := exterior_slow_quotient_disk b Z hb hZ'
  have him := (neg_le_abs (j+c/(d : ℂ)).im).trans
    ((Complex.abs_im_le_norm _).trans hnorm)
  rw [Complex.add_im,quotient_component_im] at him
  have hmul := (le_div_iff₀ hd).mp him
  have he : (-(j.im+c.im/d))*d= -j.im*d-c.im := by
    rw [neg_mul,add_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [he] at hmul
  have hD : D < 1130 := exterior_forward_det_bound b Z hb
  have hI := exterior_imaginary_bound b Z hb hZ
  have hZD : Z*D < 1130*Z := by nlinarith
  change 0 < j.im
  by_contra hn
  have hh := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hd.le
  dsimp only [c,d] at hmul hh
  nlinarith

end DefocusingNLS.ExteriorCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreeExterior
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Part (2) of the manuscript's free matching proposition on the certified disk. -/

namespace DefocusingNLS.ProfileCertificate
open ExteriorCertificate

theorem disk_free_exterior (w : Metric.closedBall (0 : ℂ) (radius : ℝ))
    (z : ℝ) (hz : (centerZ : ℝ)+w.val.im ≤ z) :
    regularizedSlowSolution (-Complex.I*(((centerB : ℝ)+w.val.re : ℝ) : ℂ))
      6 (-Complex.I*(z : ℂ)) ≠ 0 ∧
    (freeProfileJ ((centerB : ℝ)+w.val.re) z).re < 43/1000 ∧
    (3 ≤ z → 0 < (freeProfileJ ((centerB : ℝ)+w.val.re) z).im) := by
  obtain ⟨hb,hZ⟩ := disk_coordinates w
  have hbl := (abs_le.mp hb).1
  have hbu := (abs_le.mp hb).2
  have hZl := (abs_le.mp hZ).1
  have hb' : |100000000*((centerB : ℝ)+w.val.re)-33477607| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> norm_num [centerB,radius] at hbl hbu ⊢ <;> linarith
  have hz' : 2704/1000 ≤ z := by
    norm_num [centerZ,radius] at hz hZl ⊢
    linarith
  refine ⟨exterior_slow_nonzero _ z hb' hz',?_,?_⟩
  · rw [freeProfileJ_eq_log_derivative _ _ (by linarith)]
    exact exterior_quotient_real_bound _ z hb' hz'
  · intro hz3
    rw [freeProfileJ_eq_log_derivative _ _ (by linarith)]
    exact exterior_quotient_imaginary_positive _ z hb' hz3

end DefocusingNLS.ProfileCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Concrete complexification coordinates for the faithful homogeneous space

The two complex channels encode x+i y by (x+i y, J x+i J y), where J is
physical conjugation. Both real coordinates are bounded by the product norm.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k
local notation "J" => homogeneousConjugation a k ha ha1 hk

theorem homogeneousConjugation_complex_smul (c : ℂ) (f : H) :
    J (c • f) = conj c • J f := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  apply DFunLike.ext
  intro x
  simp only [homogeneousConjugation_physical, map_smul,
    ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, map_mul]

noncomputable def homogeneousComplexReal : (H × H) →L[ℝ] H :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.fst ℝ H H +
    (J).comp (ContinuousLinearMap.snd ℝ H H))

noncomputable def homogeneousComplexImag : (H × H) →L[ℝ] H :=
  (-Complex.I / 2 : ℂ) • (ContinuousLinearMap.fst ℝ H H -
    (J).comp (ContinuousLinearMap.snd ℝ H H))

@[simp] theorem homogeneousComplexReal_apply (z : H × H) :
    homogeneousComplexReal a k ha ha1 hk z = (1 / 2 : ℂ) • (z.1 + J z.2) := rfl

@[simp] theorem homogeneousComplexImag_apply (z : H × H) :
    homogeneousComplexImag a k ha ha1 hk z = (-Complex.I / 2 : ℂ) • (z.1 - J z.2) := rfl

theorem homogeneousComplexReal_I (z : H × H) :
    homogeneousComplexReal a k ha ha1 hk (Complex.I • z) =
      -homogeneousComplexImag a k ha ha1 hk z := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply,
    Prod.smul_fst, Prod.smul_snd, homogeneousConjugation_complex_smul, Complex.conj_I]
  module

theorem homogeneousComplexImag_I (z : H × H) :
    homogeneousComplexImag a k ha ha1 hk (Complex.I • z) =
      homogeneousComplexReal a k ha ha1 hk z := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply,
    Prod.smul_fst, Prod.smul_snd, homogeneousConjugation_complex_smul, Complex.conj_I]
  simp only [smul_sub, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> norm_num

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complexification of actual real-linear operators on Y

The doubled complex space uses its existing product norm. The factor two
in the norm estimate is harmless for the later fixed long-time contraction.
-/

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k
local notation "J" => homogeneousConjugation a k ha ha1 hk
local notation "X" => homogeneousComplexReal a k ha ha1 hk
local notation "Y" => homogeneousComplexImag a k ha ha1 hk

noncomputable def homogeneousComplexificationReal (T : H →L[ℝ] H) :
    (H × H) →L[ℝ] H × H :=
  (T.comp X + Complex.I • T.comp Y).prod
    ((J).comp (T.comp X) + Complex.I • (J).comp (T.comp Y))

@[simp] theorem homogeneousComplexificationReal_apply (T : H →L[ℝ] H) (z : H × H) :
    homogeneousComplexificationReal a k ha ha1 hk T z =
      (T (X z) + Complex.I • T (Y z), J (T (X z)) + Complex.I • J (T (Y z))) := rfl

theorem homogeneousComplexificationReal_I (T : H →L[ℝ] H) (z : H × H) :
    homogeneousComplexificationReal a k ha ha1 hk T (Complex.I • z) =
      Complex.I • homogeneousComplexificationReal a k ha ha1 hk T z := by
  apply Prod.ext
  all_goals
    simp only [homogeneousComplexificationReal_apply, homogeneousComplexReal_I,
      homogeneousComplexImag_I, map_neg, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul]
    match_scalars
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq]

noncomputable def homogeneousComplexification (T : H →L[ℝ] H) :
    (H × H) →L[ℂ] H × H where
  toFun := homogeneousComplexificationReal a k ha ha1 hk T
  map_add' := map_add (homogeneousComplexificationReal a k ha ha1 hk T)
  map_smul' := by
    intro c z
    let C := homogeneousComplexificationReal a k ha ha1 hk T
    change C (c • z) = c • C z
    calc
      C (c • z) = C (c.re • z + c.im • (Complex.I • z)) := by
        apply congrArg C
        conv_lhs => rw [← c.re_add_im]
        simp only [add_smul, mul_smul, Complex.coe_smul]
        rfl
      _ = c.re • C z + c.im • C (Complex.I • z) := by
        rw [map_add, C.map_smul, C.map_smul]
      _ = c.re • C z + c.im • (Complex.I • C z) := by
        rw [homogeneousComplexificationReal_I]
      _ = c • C z := by
        conv_rhs => rw [← c.re_add_im]
        simp only [add_smul, mul_smul, Complex.coe_smul]
        rfl
  cont := (homogeneousComplexificationReal a k ha ha1 hk T).continuous

@[simp] theorem homogeneousComplexification_apply (T : H →L[ℝ] H) (z : H × H) :
    homogeneousComplexification a k ha ha1 hk T z =
      (T (X z) + Complex.I • T (Y z), J (T (X z)) + Complex.I • J (T (Y z))) := rfl

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual homogeneous linearized semigroup

Finite-slab solutions agree on their common interval and restart at every
nonnegative time. These identities give the strongly continuous evolution
whose time-one map enters the finite-rank decomposition.
-/

open Set Filter Topology
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

noncomputable def homogeneousLinearizedStep (t : ℝ≥0) :
    HomogeneousY a k →L[ℝ] HomogeneousY a k :=
  (ContinuousMap.evalCLM (R := ℝ) ⟨(t : ℝ), t.2, le_rfl⟩).comp
    (homogeneousLinearizedPropagator a b k t ha ha1 hk t.2 m q)

@[simp] theorem homogeneousLinearizedStep_zero :
    homogeneousLinearizedStep a b k ha ha1 hk m q 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro f
  change homogeneousLinearizedTrajectory a b k 0 ha ha1 hk (by positivity) m q f
    ⟨0, le_rfl, le_rfl⟩ = f
  rw [homogeneousLinearizedTrajectory_eq]
  simp only [homogeneousFreeOperator_zero, homogeneousDuhamel, intervalIntegral.integral_same,
    add_zero]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The strongly continuous complexified linearized semigroup -/

open scoped NNReal

namespace DefocusingNLS

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

local notation "H" => HomogeneousY a k

noncomputable def homogeneousComplexLinearizedStep (t : ℝ≥0) :
    (H × H) →L[ℂ] (H × H) :=
  homogeneousComplexification a k ha ha1 hk
    (homogeneousLinearizedStep a b k ha ha1 hk m q t)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorPerturbation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The generator identity for the constructed linearized flow

This derives the bounded-potential perturbation identity from the actual
finite-slab Duhamel construction. No generator-domain assumption is added.
-/

open Set Filter Topology
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

local notation "B" => homogeneousLinearizedPotential a k ha ha1 hk m q
local notation "S" => homogeneousLinearizedStep a b k ha ha1 hk m q

noncomputable def homogeneousLinearizedHistory (u : HomogeneousY a k) :
    ℝ → HomogeneousY a k := fun t => B (S t.toNNReal u)

@[simp] theorem homogeneousLinearizedHistory_zero (u : HomogeneousY a k) :
    homogeneousLinearizedHistory a b k ha ha1 hk m q u 0 = B u := by
  simp only [homogeneousLinearizedHistory, Real.toNNReal_zero,
    homogeneousLinearizedStep_zero, ContinuousLinearMap.id_apply]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInteractionPicture
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation in the free interaction picture

Removing the exact free group from a forced mild trajectory leaves the
ordinary integral of the transported source. Its derivative exists in Y
for continuous forcing, without additional spatial regularity.
-/

open MeasureTheory Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

noncomputable def homogeneousForcedTrajectory (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (t : ℝ) : HomogeneousY a k :=
  homogeneousFreeOperator a b k t ha ha1 hk f + homogeneousDuhamel a b k ha ha1 hk t r

@[simp] theorem homogeneousForcedTrajectory_zero (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) :
    homogeneousForcedTrajectory a b k ha ha1 hk f r 0 = f := by
  simp [homogeneousForcedTrajectory, homogeneousDuhamel]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeRiccati
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic derivative of the actual free exterior and its real Riccati system. -/

namespace DefocusingNLS

noncomputable def radialFreeRaw (b r : ℝ) : ℂ :=
  regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (freeRadialArgument r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialInnerShootingFamily
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The canonical nonlinear inner family and its continuous complex boundary map. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialShootingInnerBoundary (n : ℕ) (w : RadialShootingDisk) : ℂ × ℂ :=
  (radialShootingInnerComplex n w innerBoundaryRadius,
    deriv (radialShootingInnerComplex n w) innerBoundaryRadius)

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

noncomputable def radialFreeMatchingFactor (w : RadialShootingDisk) : ℂ :=
  -((radialShootingR w)^11 : ℝ)*Complex.exp (Complex.I*((radialShootingR w)^2/4 : ℝ))*
    (Complex.I*(radialShootingR w/2 : ℝ))*radialFreeRaw (radialShootingB w) (radialShootingR w)/
    (((innerBoundaryRadius^11 : ℝ) : ℂ)*Complex.exp (Complex.I*(innerBoundaryRadius^2/4 : ℝ))*
      (radialFreeInnerJet w innerBoundaryRadius).1*radialFreeRaw (radialShootingB w) innerBoundaryRadius)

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

noncomputable def radialMatchingNu (z : ProfileMatchingBall) (e : ℝ) : ℂ :=
  2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)-(e : ℂ)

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

noncomputable def circularTailEvaluation (v : CircularTailSpace) (t : ℝ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  (v.1 t,v.2 t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicObservation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The fixed-harmonic pair space, compact observation, and closed core constraint. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable instance spectralHarmonicPair_realInner (ell : ℕ) (R : ℝ) :
    InnerProductSpace ℝ (SpectralHarmonicPair ell R) := InnerProductSpace.complexToReal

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralL2ComplexMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the coupled spectral correction. -/

open Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def circularUnweight (κ : ℝ) (v : CircularTailSpace) (t : ℝ) : E₄ :=
  Real.exp (-κ*t) • circularTailEvaluation v t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicSingularLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The holomorphic outgoing columns used in matching have the singular
limit constructed from the actual canonical profile. -/

open Filter Topology Set Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

def IsCanonicalHolomorphicColumn (ν η b : ℂ) (n : ℕ) (L : ℝ) (c : ℂ × ℂ)
    (Y : ℂ → ℝ → E₄) : Prop :=
  (∀ lam t, 0 ≤ t → HasDerivAt (Y lam)
    (circularLeadingField t (Y lam t)+circularBoundedField (ν-2*lam) (star ν-2*lam) η n
      (radialExteriorCanonical ν n b L t).1 (Y lam t)) t) ∧
  (∀ lam, Tendsto (Y lam) atTop (𝓝 ((c.1,0),(c.2,0)))) ∧
  (∀ z t, 0 ≤ t → AnalyticAt ℂ (fun lam => Y lam t) z) ∧
  ∀ lam J, ∃ j : ℕ, J ≤ j ∧ ∃ v : CircularTailSpace, ∀ t, 0 ≤ t →
    Y lam t=circularPolynomialJet
      (spectralOutgoingPolynomial (ν-2*lam) (star ν-2*lam) η n
        (radialExteriorExpansion ν n b j) c j) t+circularUnweight (2*(j : ℝ)) v t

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

noncomputable def radialMatchedMassFunction (n : ℕ) (z : ProfileMatchingBall) (r : ℝ) : ℝ :=
  ‖radialMatchedProfile n z r‖^2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealStableCoordinates
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real stable coordinates induced by the actual complex contour projection -/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k
local notation "J" => homogeneousConjugation a k ha ha1 hk

noncomputable def homogeneousComplexEmbed : H →L[ℝ] H × H :=
  (ContinuousLinearMap.id ℝ H).prod J

@[simp] theorem homogeneousComplexEmbed_apply (u : H) :
    homogeneousComplexEmbed a k ha ha1 hk u = (u, J u) := rfl

@[simp] theorem homogeneousComplexReal_embed (u : H) :
    homogeneousComplexReal a k ha ha1 hk (homogeneousComplexEmbed a k ha ha1 hk u) = u := by
  simp only [homogeneousComplexEmbed_apply, homogeneousComplexReal_apply,
    homogeneousConjugation_involutive]
  module

@[simp] theorem homogeneousComplexImag_embed (u : H) :
    homogeneousComplexImag a k ha ha1 hk (homogeneousComplexEmbed a k ha ha1 hk u) = 0 := by
  simp only [homogeneousComplexEmbed_apply, homogeneousComplexImag_apply,
    homogeneousConjugation_involutive, sub_self, smul_zero]

noncomputable def homogeneousStableCoordinates (P : (H × H) →L[ℂ] H × H) :
    H →L[ℝ] P.range :=
  (P.rangeRestrict.restrictScalars ℝ).comp (homogeneousComplexEmbed a k ha ha1 hk)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffCoordinateInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite inverse and the actual torus coordinate defect -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

def HasContractingTorusCoordinateTransfer {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F)
    (T : ℝ≥0) (A : Radius → FourierL2 →L[ℝ] FourierL2) : Prop :=
  ∃ D R : π.range →L[ℝ] π.range, (∀ v, D (R v) = v) ∧ ‖R‖ ≤ 1 ∧
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
      ‖(expandingCoordinates a k ha ha1 hk χ π.rangeRestrict
          (torusEndpointRadius T L)).comp (A L) -
        D.comp (expandingCoordinates a k ha ha1 hk χ π.rangeRestrict L)‖ ≤ ε

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusCoordinateTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous torus data with retained localized coordinates -/

open scoped SchwartzMap NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

def HasContinuousDiagonalCoordinateData {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (π : HomogeneousY a k →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (χ : 𝓢(E, ℂ)) (A : ℝ≥0 → Radius → FourierL2 →L[ℝ] FourierL2) : Prop :=
  ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T : ℝ≥0, T₀ ≤ T →
    HasContinuousTorusCoordinateData
      (F := (diagonalRealCoordinates π G hspan hspec).range) T (A T)
      (expandingCoordinates a k ha ha1 hk χ
        (diagonalRealCoordinates π G hspan hspec).rangeRestrict)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_DiagonalCoordinateStableOrbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Global stable orbits in the retained diagonal coordinates -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def HasContinuousDiagonalCoordinateOrbits
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp)
    (π : HomogeneousY a k →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) : Prop :=
  HasContinuousCoordinateStableOrbits
    (F := (diagonalRealCoordinates π G hspan hspec).range)
    a b k ha ha1 hk m χ hχ Qp hQp
    (expandingCoordinates a k ha ha1 hk χ (diagonalRealCoordinates π G hspan hspec).rangeRestrict)

attribute [local irreducible] HasContinuousCoordinateStableOrbits HasContinuousTorusCoordinateData

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCoordinateStableOrbit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical modulation frame paired with its actual stable graph -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def HasPhysicalCoordinateStableOrbits
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp)
    (π : HomogeneousY a k →L[ℝ] V) : Prop :=
  ∃ G : V →L[ℂ] V,
    ∃ hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤,
    ∃ hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2,
    ∃ F : ProfileSymmetryParameters →L[ℝ] HomogeneousY a k,
      Function.Injective F ∧
      (∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
        (p.1 : ℂ) * (Complex.I * Qp y) +
        (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Qp y +
          cartesianTransport Qp y) + cartesianDerivative p.2.1 Qp y) ∧
      HasPhysicalDiagonalFrame π G hspan hspec F ∧
      HasContinuousDiagonalCoordinateOrbits a b k ha ha1 hk m χ hχ Qp hQp π G hspan hspec

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical initial data in the moving similarity coordinates -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def physicalStartingOperator (a k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) : FourierL2 →L[ℂ] FourierL2 :=
  physicalStartingAmplitude a L θ •
    (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2).comp
      ((sobolevToExpanding a k ha hk).comp (sobolevTranslation x).toContinuousLinearMap)

attribute [local irreducible] physicalStartingOperator expandingScaleTransfer sobolevToExpanding
  sobolevTranslation

noncomputable def physicalStartingPerturbation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (L : Radius) (θ : ℝ) (x : SchrodingerTorus) (f : FourierL2) : FourierL2 :=
  physicalStartingOperator a k ha hk L θ x f -
    sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ L

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalCutoffOrbit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A physical initial datum admitting the constructed global similarity orbit -/

open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

def HasPhysicalCutoffOrbit (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (f : FourierL2) : Prop :=
  ∃ (L : Radius) (θ : ℝ) (x : SchrodingerTorus) (u : ℝ → FourierL2),
    ∃ hu : ContinuousOn u (Ici 0),
      u 0 = physicalStartingOperator a k ha hk L θ x f ∧
      (∀ (S : ℝ) (hS : 0 < S), expandingSlabRestriction u hu S =
        expandingPicard a b k L.1 S ha hk L.2 hS.le
          (expandingNonlinearReaction a k L.1 S ha ha1 hk L.2 m) (u 0)
          (expandingSlabRestriction u hu S)) ∧
      Tendsto (fun s => ‖u s - sampledCutoffProfileOrbit a k L.1 ha1 hk L.2 χ hχ Q hQ s‖)
        atTop (𝓝 0)

end DefocusingNLS

end OAI
end


