-- Prove2me | Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
-- name    : OAIQ533NLSB010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:39:26.214488+00:00
-- url     : https://prove2.me/theorems/d1a73212-bf70-52c8-8d56-ac03d8a66165
-- title:
--   Definitions bundle OAIQ533NLSB010 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 67 declarations of OpenAI's Lean: 38 definitions and 29 theorems. The definitions and types are `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyForm`, `OAI.DefocusingNLS.SpectralPenaltyFamily.spectralCoefficientSpaceNormed`, `OAI.DefocusingNLS.SpectralPenaltyFamily.spectralPencilSpaceNormed`, `OAI.DefocusingNLS.compactUniformNormed`, `OAI.DefocusingNLS.freePencilChainLiftNormed`, `OAI.DefocusingNLS.lowerOrderSpaceNormed`, `OAI.DefocusingNLS.matchedPencilAnalyticNormed`, `OAI.DefocusingNLS.matchedWeakAnalyticNormed`, `OAI.DefocusingNLS.normalizedCutoffDefectSchwartz`, `OAI.DefocusingNLS.radialComplexDilationPairing`, `OAI.DefocusingNLS.radialMatchedCanonicalFlux`, `OAI.DefocusingNLS.radialMatchedCanonicalRobin`, `OAI.DefocusingNLS.radialMatchedFluxBoundary`, `OAI.DefocusingNLS.radialMatchedForcedFirstSource`, `OAI.DefocusingNLS.radialMatchedForcedSecondSource`, `OAI.DefocusingNLS.radialMatchedFreeBoundary`, `OAI.DefocusingNLS.radialMatchedGaugeFirstSource`, `OAI.DefocusingNLS.radialMatchedGaugeSecondSource`, `OAI.DefocusingNLS.radialMatchedLimitWeakOperator`, `OAI.DefocusingNLS.radialMatchedPhaseMode`, `OAI.DefocusingNLS.radialMatchedSymmetryMode`, `OAI.DefocusingNLS.radialMatchedTimeMode`, `OAI.DefocusingNLS.radialMatchedTranslationMode`, `OAI.DefocusingNLS.spectralClassicalAngularPairing`, `OAI.DefocusingNLS.spectralClassicalRadialPairing`, `OAI.DefocusingNLS.spectralFirstChainSource`, `OAI.DefocusingNLS.spectralFirstTest`, `OAI.DefocusingNLS.spectralFluxState`, `OAI.DefocusingNLS.spectralLowerOrderSlope`, `OAI.DefocusingNLS.spectralNegWeight`, `OAI.DefocusingNLS.spectralSecondChainSource`, `OAI.DefocusingNLS.spectralSecondClassicalFlux`, `OAI.DefocusingNLS.spectralSecondContinuousSource`, `OAI.DefocusingNLS.spectralSecondDerivativeValue`, `OAI.DefocusingNLS.spectralSecondFlux`, `OAI.DefocusingNLS.spectralSecondSource`, `OAI.DefocusingNLS.spectralSecondTest`, `OAI.DefocusingNLS.spectralSwapPair`.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Nonlinear_CutoffFourierDefect`, `DefocusingNLS_Profile_RadialCartesianSmooth`, `DefocusingNLS_Profile_RadialComplexDilationIdentity`, `DefocusingNLS_Profile_RadialDerivativeBounded`, `DefocusingNLS_Profile_RadialEulerBounds`, `DefocusingNLS_Profile_RadialMatchedBoundaryJoint`, `DefocusingNLS_Profile_RadialMatchedCanonicalFluxLimit`, `DefocusingNLS_Profile_RadialMatchedCanonicalRobinAnalytic`, `DefocusingNLS_Profile_RadialMatchedEvenProfile`, `DefocusingNLS_Profile_RadialMatchedFluxSmoothness`, `DefocusingNLS_Profile_RadialMatchedFreePencilChainLift`, `DefocusingNLS_Profile_RadialMatchedGaugeFlux`, `DefocusingNLS_Profile_RadialMatchedMultiplierLimit`, `DefocusingNLS_Profile_RadialMatchedPencilAnalytic`, `DefocusingNLS_Profile_RadialMatchedPencilUniformLimit`, `DefocusingNLS_Profile_RadialMatchedProfileLimit`, `DefocusingNLS_Profile_RadialMatchedSimpleKernel`, `DefocusingNLS_Profile_RadialMatchedSmooth`, `DefocusingNLS_Profile_RadialMatchedSourceFlux`, `DefocusingNLS_Profile_RadialMatchedSymbol`, `DefocusingNLS_Profile_RadialMatchedWeakOperator`, `DefocusingNLS_Profile_RadialMatchedWeightLimit`, `DefocusingNLS_Profile_RadialPhaseSpectralMode`, `DefocusingNLS_Profile_RadialPhysicalSlopeAsymptotic`, `DefocusingNLS_Profile_RadialProfileDerivativeBounds`, `DefocusingNLS_Profile_RadialShootingPhysicalJet`, `DefocusingNLS_Profile_RadialSignedSymbol`, `DefocusingNLS_Profile_RadialSymmetryPhase`, `DefocusingNLS_Profile_RadialSymmetrySpectralMode`, `DefocusingNLS_Profile_RadialTimeBounds`, `DefocusingNLS_Profile_RadialTimeEigenpair`, `DefocusingNLS_Profile_RadialTimeSpectralMode`, `DefocusingNLS_Profile_RadialTranslationEigenpair`, `DefocusingNLS_Profile_RadialTranslationSpectralMode`, `DefocusingNLS_Spectrum_SpectralChainFirstFlux`, `DefocusingNLS_Spectrum_SpectralChainFluxPrimitive`, `DefocusingNLS_Spectrum_SpectralClassicalTestForms`, `DefocusingNLS_Spectrum_SpectralCompactPencil`, `DefocusingNLS_Spectrum_SpectralFirstFlux`, `DefocusingNLS_Spectrum_SpectralFirstTest`, `DefocusingNLS_Spectrum_SpectralFluxSystem`, `DefocusingNLS_Spectrum_SpectralLowerOrderAnalytic`, `DefocusingNLS_Spectrum_SpectralLowerOrderDerivative`, `DefocusingNLS_Spectrum_SpectralPencilVariational`, `DefocusingNLS_Spectrum_SpectralSecondClassicalFlux`, `DefocusingNLS_Spectrum_SpectralSecondFluxDerivative`, `DefocusingNLS_Spectrum_SpectralSecondFluxRegularity`, `DefocusingNLS_Spectrum_SpectralSecondFluxTesting`, `DefocusingNLS_Spectrum_SpectralSecondTest`.
--
--   **Imports.** It imports the bundles `OAIQ533NLSB007` and `OAIQ533NLSB008` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ533NLSB011`; the statements `OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_second_classical`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_eventually_simple`, `OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting`, `OAI.DefocusingNLS.radialMatchedCanonical_analytic_neighborhood`, `OAI.DefocusingNLS.radialMatchedSource_first_test`, `OAI.DefocusingNLS.radialMatchedSource_second_test`, `OAI.DefocusingNLS.radialMatchedWeak_chain_core`, `OAI.DefocusingNLS.radialMatchedWeak_chain_flux_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension`, `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedWeak_core`, `OAI.DefocusingNLS.radialMatchedWeak_free_coefficients`, `OAI.DefocusingNLS.radialMatchedWeak_nonzero_slowDeterminant_of_boundary`, `OAI.DefocusingNLS.radialMatchedWeak_observation_line`, `OAI.DefocusingNLS.radialMatchedWeak_physical_core`, `OAI.DefocusingNLS.radialMatchedWeak_physical_hasDerivAt`, `OAI.DefocusingNLS.radialMatched_exists_common_order`, `OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits`, `OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour`, `OAI.DefocusingNLS.radialMatched_source_canonical_robin`, `OAI.DefocusingNLS.radialSpectralMode_canonical_source_chain`, `OAI.DefocusingNLS.radialSpectralMode_canonical_source_lift`, `OAI.DefocusingNLS.spectralFirstChain_closedBoundary_at_core`, `OAI.DefocusingNLS.spectralFluxState_chain_hasDerivAt`, `OAI.DefocusingNLS.spectralFluxState_hasDerivAt`, `OAI.DefocusingNLS.spectralLowerOrder_first_classical`, `OAI.DefocusingNLS.spectralLowerOrder_second_classical`, `OAI.DefocusingNLS.spectralSecondChain_closedBoundary`, `OAI.DefocusingNLS.spectralSecondChain_core_power` and `OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core`; the proofs of `OAI.DefocusingNLS.SpectralPenaltyFamily.compactPencil_of_complex_tests`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_first_classical`, `OAI.DefocusingNLS.SpectralPenaltyFamily.penaltyComplexForm_second_classical`, `OAI.DefocusingNLS.radialMatchedCanonical_no_generalized_mode`, `OAI.DefocusingNLS.radialMatchedClassical_pencil`, `OAI.DefocusingNLS.radialMatchedPhysical_pencil`, `OAI.DefocusingNLS.radialMatchedPhysical_pencil_lift`, `OAI.DefocusingNLS.radialMatchedPhysical_source_pencil`, `OAI.DefocusingNLS.radialMatchedSource_first_test`, `OAI.DefocusingNLS.radialMatchedSource_second_test`, `OAI.DefocusingNLS.radialMatchedWeak_chain_core`, `OAI.DefocusingNLS.radialMatchedWeak_chain_flux_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension`, `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_hasDerivAt`, `OAI.DefocusingNLS.radialMatchedWeak_core`, `OAI.DefocusingNLS.radialMatchedWeak_free_coefficients`, `OAI.DefocusingNLS.radialMatchedWeak_nonzero_slowDeterminant_of_boundary`, `OAI.DefocusingNLS.radialMatchedWeak_observation_line`, `OAI.DefocusingNLS.radialMatchedWeak_physical_core`, `OAI.DefocusingNLS.radialMatchedWeak_physical_hasDerivAt`, `OAI.DefocusingNLS.radialMatched_contour_spectral_stability`, `OAI.DefocusingNLS.radialMatched_contour_symmetry_dimensions`, `OAI.DefocusingNLS.radialMatched_exists_common_order`, `OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits`, `OAI.DefocusingNLS.radialMatched_exists_stable_transfer_with_contour`, `OAI.DefocusingNLS.radialSpectralMode_canonical_source_chain`, `OAI.DefocusingNLS.radialSpectralMode_canonical_source_lift`, `OAI.DefocusingNLS.spectralFirstChain_closedBoundary_at_core`, `OAI.DefocusingNLS.spectralFluxState_chain_hasDerivAt`, `OAI.DefocusingNLS.spectralFluxState_hasDerivAt`, `OAI.DefocusingNLS.spectralLowerOrder_first_classical`, `OAI.DefocusingNLS.spectralLowerOrder_second_classical`, `OAI.DefocusingNLS.spectralMatched_caseI`, `OAI.DefocusingNLS.spectralMatched_caseII_normalized_boundary`, `OAI.DefocusingNLS.spectralMatched_caseII_oscillatory_bound`, `OAI.DefocusingNLS.spectralMatched_uniform_shell_vanishing`, `OAI.DefocusingNLS.spectralSecondChain_closedBoundary`, `OAI.DefocusingNLS.spectralSecondChain_core_power`, `OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core`, `OAI.DefocusingNLS.spectralWeakEquation_robin_C1` and `OAI.DefocusingNLS.stable_blowup`.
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
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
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
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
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
import Definitions.hex_53.hex_0d.Def_OAIQ533NLSB007
import Definitions.hex_79.hex_0b.Def_OAIQ533NLSB008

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

noncomputable def normalizedCutoffDefectSchwartz (a b R : ℝ) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : 𝓢(E, ℂ) :=
  let ψ := compactDilationFamily χ hχ Q hQ R
  Complex.I • cutoffVelocitySchwartz χ hχ Q hQ R +
    (((R ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) • Δ ψ +
    (Complex.I * (a : ℂ) + (b : ℂ)) • ψ - schwartzOddPower m ψ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing exterior jet in physical radial coordinates. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingJet_match (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    radialShootingInnerJet n (profileMatchingParameter z) innerBoundaryRadius=
      radialShootingPhysicalJet n z innerBoundaryRadius := by
  obtain ⟨hv,hd⟩ := radialMatchingMap_zero_boundary n z hX hz
  apply Prod.ext
  · exact hv.symm
  · rw [radialShootingPhysicalJet_snd n z hX _ le_rfl]
    exact hd.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The matched radial profile is smooth and stationary at every positive radius. -/

open scoped ContDiff
open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedJet_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialMatchedJet n z)
      (radialStationaryField (n+radialInnerShootingThreshold) (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) r (radialMatchedJet n z r)) r := by
  apply radial_ode_join _ _ _ innerBoundaryRadius
    (by linarith [innerBoundaryRadius_bounds.1])
    (radialShootingInnerJet_continuousOn n (profileMatchingParameter z))
    (radialShootingInnerJet_hasDerivAt n (profileMatchingParameter z))
    (radialShootingPhysicalJet_hasDerivAt n z hX)
    (radialShootingJet_match n z hX hz) _ r hr
  exact (radialStationaryField_contDiffAt _ _ _ _
    (by linarith [innerBoundaryRadius_bounds.1])).continuousAt

theorem radialMatchedJet_contDiffOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ContDiffOn ℝ ∞ (radialMatchedJet n z) (Ioi 0) :=
  radialStationarySolution_contDiffOn _ _ _ _ (radialMatchedJet_hasDerivAt n z hX hz)

theorem radialMatchedProfile_contDiffOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ContDiffOn ℝ ∞ (radialMatchedProfile n z) (Ioi 0) := by
  have hh := (radialMatchedJet_contDiffOn n z hX hz).fst
  rwa [radialMatchedJet_fst] at hh

theorem radialMatchedProfile_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialMatchedProfile n z) (radialMatchedJet n z r).2 r := by
  have hh := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r
    (radialMatchedJet_hasDerivAt n z hX hz r hr)
  change HasDerivAt (fun t => (radialMatchedJet n z t).1) (radialMatchedJet n z r).2 r at hh
  rwa [radialMatchedJet_fst] at hh

theorem radialMatchedProfile_stationary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    deriv (deriv (radialMatchedProfile n z)) r+
      (11/r : ℝ)*deriv (radialMatchedProfile n z) r+
      Complex.I*((r/2 : ℝ)*deriv (radialMatchedProfile n z) r+
        (radialShootingA n : ℂ)*radialMatchedProfile n z r)+
      (radialShootingB (profileMatchingParameter z) : ℂ)*radialMatchedProfile n z r=
        oddPowerNonlinearity (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) := by
  have hh := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r
    (radialMatchedJet_hasDerivAt n z hX hz r hr)
  change HasDerivAt (fun t => (radialMatchedJet n z t).2) _ r at hh
  have he : deriv (radialMatchedProfile n z) =ᶠ[nhds r]
      (fun t => (radialMatchedJet n z t).2) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (radialMatchedProfile_hasDerivAt n z hX hz t ht).deriv
  have hD := (hh.congr_of_eventuallyEq he).deriv
  have hQ := congrFun (radialMatchedJet_fst n z) r
  have hQ' := (radialMatchedProfile_hasDerivAt n z hX hz r hr).deriv
  dsimp only [radialStationaryField] at hD
  rw [hQ,← hQ'] at hD
  change deriv (deriv (radialMatchedProfile n z)) r=
    -(11/r : ℝ)*deriv (radialMatchedProfile n z) r-
      Complex.I*((r/2 : ℝ)*deriv (radialMatchedProfile n z) r+
        (radialShootingA n : ℂ)*radialMatchedProfile n z r)-
      (radialShootingB (profileMatchingParameter z) : ℂ)*radialMatchedProfile n z r+
      oddPowerNonlinearity (n+radialInnerShootingThreshold) (radialMatchedProfile n z r) at hD
  linear_combination hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianSmooth
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full smoothness of the actual matched Cartesian profile, including its origin. -/

open scoped ContDiff
open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCartesian_contDiff (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : ContDiff ℝ ∞ (radialMatchedCartesian n z) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y=0
  · subst y
    have hR : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    have hq := radialShootingSquare_contDiffOn n (profileMatchingParameter z)
    have h0 : (0 : ℝ) ∈ Icc 0 (innerBoundaryRadius^2) := ⟨le_rfl,sq_nonneg _⟩
    have hn : ContDiffWithinAt ℝ ∞ (fun y : E => ‖y‖^2)
        (Metric.ball 0 innerBoundaryRadius) 0 := (contDiff_norm_sq ℝ).contDiffWithinAt
    have hm : MapsTo (fun y : E => ‖y‖^2) (Metric.ball 0 innerBoundaryRadius)
        (Icc 0 (innerBoundaryRadius^2)) := by
      intro y hy
      have hyl : ‖y‖ < innerBoundaryRadius := by simpa only [Metric.mem_ball,dist_zero_right] using hy
      exact ⟨sq_nonneg _,by nlinarith [norm_nonneg y]⟩
    have hq0 : ContDiffWithinAt ℝ ∞
        (radialSquareProfile (radialShootingInnerComplex n (profileMatchingParameter z)))
        (Icc 0 (innerBoundaryRadius^2)) (‖(0 : E)‖^2) := by simpa using hq 0 h0
    have hqc := hq0.comp 0 hn hm
    have he : (fun y : E => radialSquareProfile (radialShootingInnerComplex n (profileMatchingParameter z))
        (‖y‖^2)) =ᶠ[nhds (0 : E)] radialMatchedCartesian n z := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) hR] with y hy
      have hyl : ‖y‖ ≤ innerBoundaryRadius :=
        (by simpa only [Metric.mem_ball,dist_zero_right] using hy : ‖y‖ < innerBoundaryRadius).le
      simp only [radialSquareProfile,Real.sqrt_sq (norm_nonneg y),radialMatchedCartesian,
        radialMatchedProfile,ite_eq_left hyl]
    exact (hqc.contDiffAt (Metric.ball_mem_nhds (0 : E) hR)).congr_of_eventuallyEq he.symm
  · have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hc := ((radialMatchedProfile_contDiffOn n z hX hz) ‖y‖ hnorm).contDiffAt
      (Ioi_mem_nhds hnorm)
    exact hc.comp y (contDiffAt_norm ℝ hy)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full physical symbol bounds and homogeneous-space membership for the matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCartesian_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(k : ℝ)) := by
  obtain ⟨D,R,_hD,_hR,hb⟩ := radialMatchedCartesian_symbol_tail n z hX k
  exact radial_symbol_extend_to_unit _ (radialMatchedCartesian_contDiff n z hX hz)
    k _ D R hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedEvenProfile
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A smooth nonvanishing extension of the actual profile to signed radii. -/

open Set Filter Topology
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedEvenProfile_contDiff (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) : ContDiff ℝ ∞ (radialMatchedEvenProfile n z) :=
  (radialMatchedCartesian_contDiff n z hX hz).comp (contDiff_id.smul contDiff_const)

theorem radialMatchedEvenProfile_stationary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedEvenProfile n z
    Complex.I*(deriv (deriv Q) r+11/(r : ℂ)*deriv Q r)-
      (r : ℂ)/2*deriv Q r+
      (-(radialShootingA n : ℂ)+Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ))*Q r-
      Complex.I*((‖Q r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ)*Q r=0 := by
  dsimp only
  have he := radialMatchedEvenProfile_eventuallyEq n z r hr
  have h := radialMatchedProfile_stationary n z hX hz r hr
  rw [← he.eq_of_nhds,← he.deriv_eq,← he.deriv.deriv_eq,oddPowerNonlinearity_eq] at h
  push_cast at h ⊢
  linear_combination (norm := (ring_nf; simp only [Complex.I_sq] <;> ring)) Complex.I*h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles converge on each fixed ball, including their mass weights. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeProfile_continuousOn (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (R : ℝ) :
    ContinuousOn (radialMatchedFreeProfile z₀) (Icc 0 R) := by
  apply (radialMatchedProfile_uniform_limit s hs z z₀ hz R).continuousOn
  exact (Eventually.of_forall (fun i =>
    (radialMatchedProfile_differentiable (s i) (z i) (hX i) (hm i)).continuous.continuousOn)).frequently

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeightLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive limiting and uniformly coercive mass weights for the actual matched family. -/

open Set Filter Topology MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

variable (s : ℕ → ℕ) (hs : StrictMono s)
  (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatchedFreeProfile_continuous : Continuous (radialMatchedFreeProfile z₀) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  by_cases hr : r < 1
  · have hgeo := radialShooting_geometry (profileMatchingParameter z₀)
    have he : radialMatchedFreeProfile z₀ =ᶠ[𝓝 r] (fun _ => 1) := by
      filter_upwards [Iio_mem_nhds hr] with t ht
      change t < 1 at ht
      have htl : t ≤ radialShootingR (profileMatchingParameter z₀) := by linarith [hgeo.2.1]
      have htb : t ≤ innerBoundaryRadius := htl.trans hgeo.2.2.2.1
      simp only [radialMatchedFreeProfile,ite_eq_left htb,ite_eq_left htl]
    exact continuousAt_const.congr_of_eventuallyEq he
  · exact (radialMatchedFreeProfile_continuousOn s hs z z₀ hz hX hm (r+1)).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))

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

variable (s : ℕ → ℕ) (hs : StrictMono s) (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
  (hz : Tendsto z atTop (𝓝 z₀))
  (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
    (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
  (hm : ∀ i, radialMatchingMap (s i) (z i)=0)

include s hs z hz hX hm

theorem radialMatchedFreeMassFunction_continuous : Continuous (radialMatchedFreeMassFunction z₀) :=
  (radialMatchedFreeProfile_continuous s hs z z₀ hz hX hm).norm.pow 2

theorem radialMatchedFreeTransportFunction_continuous :
    Continuous (radialMatchedFreeTransportFunction z₀) :=
  continuous_const.mul (continuous_id.mul
    (continuous_radialAverage _ (radialMatchedFreeMassFunction_continuous s hs z z₀ hz hX hm)))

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

noncomputable local instance spectralCoefficientSpaceNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  letI : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  letI : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  letI : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  letI : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance spectralPencilSpaceNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  letI : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  letI : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end SpectralPenaltyFamily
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

noncomputable def radialMatchedLimitWeakOperator (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (hR : 0 < R)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R :=
  spectralLowerOrderOperator ell R hR
    (spectralRadialWeightMultiplier R (spectralContinuousCoefficient R
      (radialMatchedFreeMassFunction z) hc))
    (spectralRadialWeightMultiplier R (spectralContinuousCoefficient R
      (radialMatchedFreeTransportFunction z)
      (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))))
    6 ζ B

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilVariational
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact-pencil kernels are exactly the penalized and constrained weak
equations, with no regularity or eigenfunction identification assumed. -/

open InnerProductSpace
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

noncomputable def penaltyForm (s : SpectralPenaltyFamily R l) (ell n : ℕ) :
    SpectralHarmonicPair ell R →L[ℝ] SpectralHarmonicPair ell R →L[ℝ] ℝ :=
  spectralCoercivePenaltyForm (spectralHarmonicPairForm ell R (s.weight n))
    (spectralHarmonicFirstValue ell R)
    (spectralWeightedPressure R (s.weight n) (s.pressure n)
      (s.pressure_measurable n) (s.pressure_bound n)) (s.scale n)

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second scalar equation may be tested across the constrained core boundary. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralSecondTest (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    SpectralHarmonicPair ell R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)).symm (0,spectralHarmonicSmoothEmbedding ell R f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar balance is the ordinary weak derivative equation for the weighted flux. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralSecondFlux (ell : ℕ) (R : ℝ) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (r : ℝ) : ℂ :=
  (r : ℂ)^11*(w.density r • spectralHarmonicDerivative ell R u.snd r +
    a.density r • spectralHarmonicValue ell R u.fst r)

noncomputable def spectralSecondSource (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (c ζ : ℂ) (r : ℝ) : ℂ :=
  (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*(r : ℂ)^9*
    (w.density r • spectralHarmonicValue ell R u.snd r) +
  (c-ζ)*(r : ℂ)^11*(w.density r • spectralHarmonicValue ell R u.fst r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux is locally integrable and its source has a continuous representative. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralSecondContinuousSource (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ) (r : ℝ) : ℂ :=
  (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*(r : ℂ)^9*
    (w.density r • spectralHarmonicRepresentative ell R hR u.snd r) +
  (c-ζ)*(r : ℂ)^11*(w.density r • spectralHarmonicRepresentative ell R hR u.fst r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover the classical second derivative coordinate from its continuous weighted flux. -/

open Set MeasureTheory
namespace DefocusingNLS

noncomputable def spectralSecondDerivativeValue (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (P : ℝ → ℂ) (x : ℝ) : ℂ :=
  (P x/(x : ℂ)^11 - (a.density x : ℂ)*spectralHarmonicRepresentative ell R hR u.fst x)/
    (w.density x : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux equals the flux of the classical radial representative. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralSecondClassicalFlux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (x : ℝ) : ℂ :=
  (x : ℂ)^11*((w.density x : ℂ)*deriv (spectralHarmonicRepresentative ell R hR u.snd) x+
    (a.density x : ℂ)*spectralHarmonicRepresentative ell R hR u.fst x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first scalar equation can be tested outside the constrained core. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralFirstTest (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    SpectralHarmonicPair ell R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)).symm (spectralHarmonicSmoothEmbedding ell R f,0)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFirstFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first channel has flux r¹¹(μ f′−A g), with tests confined outside the core. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralNegWeight {R : ℝ} (a : SpectralHarmonicWeight R) :
    SpectralHarmonicWeight R where
  density := fun r => -a.density r
  bound := a.bound
  radial_measurable := a.radial_measurable.neg
  angular_measurable := a.angular_measurable.neg
  radial_bound := by simpa only [norm_neg] using a.radial_bound
  angular_bound := by simpa only [norm_neg] using a.angular_bound

noncomputable def spectralSwapPair (ell : ℕ) (R : ℝ) (u : SpectralHarmonicPair ell R) :
    SpectralHarmonicPair ell R :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (SpectralHarmonicEnergy ell R)
    (SpectralHarmonicEnergy ell R)).symm (u.snd,u.fst)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxSystem
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak limiting equation is a classical four-component flux ODE outside the core. -/

open Set MeasureTheory
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def spectralFluxState (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (x : ℝ) : E₄ :=
  ((spectralHarmonicRepresentative ell R hR u.fst x,
    spectralHarmonicRepresentative ell R hR u.snd x),
   (spectralSecondClassicalFlux ell R hR w (spectralNegWeight a) (spectralSwapPair ell R u) x,
    spectralSecondClassicalFlux ell R hR w a u x))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact weighted flux equations for a matched-profile gauge eigenmode. -/

open Set
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedGaugeFirstSource (n : ℕ) (z : ProfileMatchingBall)
    (η lam : ℂ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  η*(r : ℂ)^9*(radialMatchedMassFunction n z r : ℂ)*f r+
    (r : ℂ)^11*(radialMatchedMassFunction n z r : ℂ)*
      (2*((n+radialInnerShootingThreshold : ℕ) : ℂ)*
        ((‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ)*f r+
      (lam-((6-2*radialShootingA n : ℝ) : ℂ))*g r)

noncomputable def radialMatchedGaugeSecondSource (n : ℕ) (z : ProfileMatchingBall)
    (η lam : ℂ) (f g : ℝ → ℂ) (r : ℝ) : ℂ :=
  η*(r : ℂ)^9*(radialMatchedMassFunction n z r : ℂ)*g r+
    (r : ℂ)^11*(radialMatchedMassFunction n z r : ℂ)*
      (((6-2*radialShootingA n : ℝ) : ℂ)-lam)*f r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialComplexDilationIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual coupled eigenvalue equation tested against the shifted dilation.
The bulk scalar forms retain their exact outer boundary contribution. -/

open Set MeasureTheory
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialComplexDilationPairing (n : ℕ) (z : ProfileMatchingBall)
    (R s : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ r in (0 : ℝ)..R, (radialMassDensity n z r : ℂ)*
    spectralDilationCross (radialMatchedVelocity n z r) s (f r) (g r) (deriv f r) (deriv g r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialProfileDerivativeBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial top-derivative bounds for the actual smooth profile, obtained by
restricting its already proved Cartesian symbol estimates to a unit ray. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedEvenProfile_derivative_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (j : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ r : ℝ, 1 ≤ r →
      ‖iteratedDeriv j (radialMatchedEvenProfile n z) r‖ ≤
        D*r^(-2*radialShootingA n-(j : ℝ)) := by
  let e : E := (EuclideanSpace.basisFun (Fin 12) ℝ) 0
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL (r : ℝ) : L r=r • e := rfl
  have he : ‖e‖=1 := (EuclideanSpace.basisFun (Fin 12) ℝ).norm_eq_one 0
  have heq : radialMatchedEvenProfile n z=radialMatchedCartesian n z ∘ L := rfl
  have hQ := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  refine ⟨D,hD,?_⟩
  intro r hr
  have hLj : iteratedDeriv j (radialMatchedEvenProfile n z) r =
      iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r) (fun _ => e) := by
    rw [heq,iteratedDeriv,L.iteratedFDeriv_comp_right hQ r (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hL,one_smul]
  have hnorm : ‖L r‖=r := by rw [hL,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith),he,mul_one]
  rw [hLj]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)‖ := by
      simpa only [he,Finset.prod_const_one,mul_one] using
        (iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)).le_opNorm (fun _ => e)
    _ ≤ _ := by simpa only [hnorm] using hb (L r) (by rwa [hnorm])

theorem radialMatchedEvenProfile_top_integrable (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) (hN : 7≤N) :
    IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N (radialMatchedEvenProfile n z) r‖^2)
      (Ioi 0) := by
  let Q := radialMatchedEvenProfile n z
  let s : ℝ := -2*radialShootingA n-(N : ℝ)
  have hQ := radialMatchedEvenProfile_contDiff n z hX hz
  have hC : Continuous (fun r : ℝ => r^11*‖iteratedDeriv N Q r‖^2) :=
    (continuous_id.pow 11).mul (((hQ.continuous_iteratedDeriv N (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).norm).pow 2)
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  have hs : 11+2*s < -1 := by
    have hNr : (7 : ℝ)≤N := by exact_mod_cast hN
    dsimp [s]
    linarith
  obtain ⟨D,hD,hb⟩ := radialMatchedEvenProfile_derivative_bound n z hX hz N
  have hi := (integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ)<1)).const_mul (D^2)
  have ht : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N Q r‖^2) (Ioi 1) := by
    apply hi.mono' hC.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hpow : r^(11+2*s)=r^11*(r^s)^2 := by
      rw [Real.rpow_add hr0,show (2 : ℝ)*s=s*2 by ring,Real.rpow_mul hr0.le]
      simpa only [Nat.cast_ofNat] using congrArg₂ (fun x y : ℝ => x*y)
        (Real.rpow_natCast r 11) (Real.rpow_natCast (r^s) 2)
    have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedDeriv N Q r)) (hb r hr.le) 2
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hpow]
    calc
      _ ≤ r^11*(D*r^s)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hnear : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N Q r‖^2) (Icc 0 1) :=
    hC.continuousOn.integrableOn_Icc
  apply (hnear.union ht).mono_set
  intro r hr
  by_cases h : r≤1
  · exact Or.inl ⟨hr.le,h⟩
  · exact Or.inr (lt_of_not_ge h)

theorem radialMatchedEvenProfile_bounded (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ∃ B : ℝ, 0≤B ∧ ∀ r, ‖radialMatchedEvenProfile n z r‖≤B := by
  have hQ := radialMatchedEvenProfile_contDiff n z hX hz
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hQ.continuous.continuousOn
  obtain ⟨D,hD,hb⟩ := radialMatchedEvenProfile_derivative_bound n z hX hz 0
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  refine ⟨max (max C 0) D,(le_max_right C 0).trans (le_max_left _ _),?_⟩
  intro r
  by_cases hr : |r|≤1
  · exact (hC r (abs_le.mp hr)).trans ((le_max_left C 0).trans (le_max_left _ _))
  · have har : 1≤|r| := (lt_of_not_ge hr).le
    have h := hb |r| har
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero] at h
    have hp : |r|^(-2*radialShootingA n)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos har (by linarith)
    have he : radialMatchedEvenProfile n z r=radialMatchedEvenProfile n z |r| := by
      simp only [radialMatchedEvenProfile_eq,abs_abs]
    rw [he]
    exact (h.trans ((mul_le_mul_of_nonneg_left hp hD).trans_eq (mul_one D))).trans
      (le_max_right _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialDerivativeBounded
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Every radial derivative of the matched profile is globally bounded.
The Cartesian symbol bound applies on both halves of the chosen unit ray. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedEvenProfile_iteratedDeriv_bounded (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (j : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ r, ‖iteratedDeriv j (radialMatchedEvenProfile n z) r‖≤B := by
  let e : E := (EuclideanSpace.basisFun (Fin 12) ℝ) 0
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have he : ‖e‖=1 := (EuclideanSpace.basisFun (Fin 12) ℝ).norm_eq_one 0
  have hL (r : ℝ) : L r=r • e := rfl
  have hQ := radialMatchedCartesian_contDiff n z hX hz
  have hQr := radialMatchedEvenProfile_contDiff n z hX hz
  have hj (r : ℝ) : iteratedDeriv j (radialMatchedEvenProfile n z) r =
      iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r) (fun _ => e) := by
    change iteratedDeriv j (radialMatchedCartesian n z ∘ L) r = _
    rw [iteratedDeriv,L.iteratedFDeriv_comp_right hQ r (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hL,one_smul]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) (hQr.continuous_iteratedDeriv j (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuousOn
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  refine ⟨max (max C 0) D,(le_max_right C 0).trans (le_max_left _ _),?_⟩
  intro r
  by_cases hr : |r|≤1
  · exact (hC r (abs_le.mp hr)).trans ((le_max_left C 0).trans (le_max_left _ _))
  · have har : 1≤|r| := (lt_of_not_ge hr).le
    have hn : ‖L r‖=|r| := by rw [hL,norm_smul,Real.norm_eq_abs,he,mul_one]
    have hp : |r|^(-2*radialShootingA n-(j : ℝ))≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos har (by have hj0 : (0 : ℝ)≤j := Nat.cast_nonneg j; linarith)
    rw [hj]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)‖ := by
        simpa only [he,Finset.prod_const_one,mul_one] using
          (iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)).le_opNorm (fun _ => e)
      _ ≤ D*|r|^(-2*radialShootingA n-(j : ℝ)) := by
        simpa only [hn] using hb (L r) (by rwa [hn])
      _ ≤ D := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hD
      _ ≤ _ := le_max_right _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTranslationEigenpair
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the actual stationary radial equation produces the
degree-one translation eigenpair with eigenvalue one half. -/

open Filter Topology Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_translation_eigenpair (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) 11 (1/2)
      (deriv (radialMatchedEvenProfile n z))
      (fun r => star (deriv (radialMatchedEvenProfile n z) r)) := by
  have heta : ((11 : ℝ) : ℂ)=(11 : ℂ) := by norm_num
  have hlam : ((1/2 : ℝ) : ℂ)=(1/2 : ℂ) := by push_cast; rfl
  rw [← heta,← hlam]
  apply harmonicRadialEigenpair_of_real_first
    (eta := 11) (lam := 1/2)
  intro r hr
  let Q := radialMatchedEvenProfile n z
  let m := n+radialInnerShootingThreshold
  let a := radialShootingA n
  let b := radialShootingB (profileMatchingParameter z)
  have hQ : ContDiff ℝ ∞ Q := radialMatchedEvenProfile_contDiff n z hX hz
  have hQ1 : ContDiff ℝ ∞ (deriv Q) := hQ.deriv'
  have hQ2 : ContDiff ℝ ∞ (deriv (deriv Q)) := hQ1.deriv'
  have h0 := (hQ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt
  have h1 := (hQ1.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt
  have h2 := (hQ2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt
  have hc : HasDerivAt (fun t : ℝ => ((11/t : ℝ) : ℂ))
      (-11/(r : ℂ)^2) r := by
    convert! ((hasDerivAt_const r (11 : ℝ)).div (hasDerivAt_id r) hr.ne').ofReal_comp using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [id]
    push_cast
    ring
  have ht := ((hasDerivAt_id r).div_const (2 : ℝ)).ofReal_comp
  have hN : HasDerivAt (fun t => oddPowerNonlinearity m (Q t))
      ((((m+1 : ℕ) : ℂ)*Q r^m*star (Q r)^m)*deriv Q r+
        ((m : ℂ)*Q r^(m+1)*star (Q r)^(m-1))*star (deriv Q r)) r := by
    convert! (hasFDerivAt_oddPowerNonlinearity m (Q r)).comp_hasDerivAt r h0 using 1
    all_goals try with_reducible_and_instances rfl
  let S := fun t : ℝ => Complex.I*(deriv (deriv Q) t+(11/t : ℝ)*deriv Q t)-
    (t/2 : ℝ)*deriv Q t+(-(a : ℂ)+Complex.I*(b : ℂ))*Q t-
    Complex.I*oddPowerNonlinearity m (Q t)
  have hS : S =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with t htr
    have h := radialMatchedEvenProfile_stationary n z hX hz t htr
    dsimp only [S,a,b,m,Q]
    rw [oddPowerNonlinearity_eq]
    simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,mul_assoc] using h
  have hd := (((h2.add (hc.mul h1)).const_mul Complex.I).sub (ht.mul h1)).add
    (h0.const_mul (-(a : ℂ)+Complex.I*(b : ℂ)))
  have hD := hd.sub (hN.const_mul Complex.I)
  change HasDerivAt S _ r at hD
  have he := hD.unique ((hasDerivAt_const r (0 : ℂ)).congr_of_eventuallyEq hS)
  have hQr : Q r=radialMatchedProfile n z r := radialMatchedEvenProfile_nonneg n z r hr.le
  change ((1/2 : ℝ) : ℂ)*deriv Q r = _
  rw [← hQr]
  dsimp only [a,b,m,id] at he
  push_cast at he ⊢
  linear_combination -he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSignedSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial symbol estimate on both signed rays. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedEvenProfile_signed_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (j : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ r : ℝ, 1≤|r| →
      ‖iteratedDeriv j (radialMatchedEvenProfile n z) r‖ ≤
        D*|r|^(-2*radialShootingA n-(j : ℝ)) := by
  let e : E := (EuclideanSpace.basisFun (Fin 12) ℝ) 0
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have he : ‖e‖=1 := (EuclideanSpace.basisFun (Fin 12) ℝ).norm_eq_one 0
  have hL (r : ℝ) : L r=r • e := rfl
  have hQ := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  refine ⟨D,hD,?_⟩
  intro r hr
  have hj : iteratedDeriv j (radialMatchedEvenProfile n z) r =
      iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r) (fun _ => e) := by
    change iteratedDeriv j (radialMatchedCartesian n z ∘ L) r = _
    rw [iteratedDeriv,L.iteratedFDeriv_comp_right hQ r (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,hL,one_smul]
  have hn : ‖L r‖=|r| := by rw [hL,norm_smul,Real.norm_eq_abs,he,mul_one]
  rw [hj]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)‖ := by
      simpa only [he,Finset.prod_const_one,mul_one] using
        (iteratedFDeriv ℝ j (radialMatchedCartesian n z) (L r)).le_opNorm (fun _ => e)
    _ ≤ _ := by simpa only [hn] using hb (L r) (by rwa [hn])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialEulerBounds
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The time generator preserves every radial symbol order. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedEuler_signed_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (c : ℂ) (j : ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ r : ℝ, 1≤(abs r) →
      ‖iteratedDeriv j (radialAffineEuler c (radialMatchedEvenProfile n z)) r‖ ≤
        D*(abs r)^(-2*radialShootingA n-(j : ℝ)) := by
  let Q := radialMatchedEvenProfile n z
  obtain ⟨D0,hD0,hb0⟩ := radialMatchedEvenProfile_signed_symbol n z hX hz j
  obtain ⟨D1,hD1,hb1⟩ := radialMatchedEvenProfile_signed_symbol n z hX hz (j+1)
  refine ⟨‖c+(j : ℂ)/2‖*D0+D1/2,by positivity,?_⟩
  intro r hr
  have hr0 : 0 < (abs r) := by linarith
  have hp : (abs r)*(abs r)^(-2*radialShootingA n-((j+1 : ℕ) : ℝ))=
      (abs r)^(-2*radialShootingA n-(j : ℝ)) := by
    calc
      _ = (abs r)^(1 : ℝ)*(abs r)^(-2*radialShootingA n-((j+1 : ℕ) : ℝ)) := by
        rw [Real.rpow_one]
      _ = (abs r)^(1+(-2*radialShootingA n-((j+1 : ℕ) : ℝ))) :=
        (Real.rpow_add hr0 _ _).symm
      _ = _ := by congr 1; push_cast <;> ring
  rw [radialAffineEuler_iteratedDeriv c Q (radialMatchedEvenProfile_contDiff n z hX hz),
    radialAffineEuler,← iteratedDeriv_succ]
  calc
    _ ≤ ‖(c+(j : ℂ)/2)*iteratedDeriv j Q r‖+
        ‖(r : ℂ)/2*iteratedDeriv (j+1) Q r‖ := norm_add_le _ _
    _ = ‖c+(j : ℂ)/2‖*‖iteratedDeriv j Q r‖+
        ((abs r)/2)*‖iteratedDeriv (j+1) Q r‖ := by
      rw [norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs]
      norm_num
    _ ≤ ‖c+(j : ℂ)/2‖*(D0*(abs r)^(-2*radialShootingA n-(j : ℝ)))+
        ((abs r)/2)*(D1*(abs r)^(-2*radialShootingA n-((j+1 : ℕ) : ℝ))) :=
      add_le_add (mul_le_mul_of_nonneg_left (hb0 r hr) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hb1 r hr) (by positivity))
    _ = ‖c+(j : ℂ)/2‖*D0*(abs r)^(-2*radialShootingA n-(j : ℝ))+
        (D1/2)*((abs r)*(abs r)^(-2*radialShootingA n-((j+1 : ℕ) : ℝ))) := by ring
    _ = _ := by rw [hp]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBoundaryJoint
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint convergence through the actual matched gauge and flux coefficients. -/

open Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedFluxBoundary (n : ℕ) (z : ProfileMatchingBall) (R : ℝ)
    (M : ℂ × ℂ →L[ℂ] ℂ × ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralFluxBoundary R (radialMatchedMassFunction n z R)
    (radialMatchedTransportFunction n z R)
    (spectralGaugeRobin (radialMatchedProfile n z R) (deriv (radialMatchedProfile n z) R) M)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFluxSmoothness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual limiting kernel vectors have smooth flux states on the free far field. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedCore_radius_pos (z : ProfileMatchingBall) :
    0 < radialShootingR (profileMatchingParameter z) :=
  lt_of_lt_of_le (by norm_num) (radialShooting_geometry (profileMatchingParameter z)).2.1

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

noncomputable def radialMatchedFreeBoundary (ell : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (ζ : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
    (radialMatchedFreeTransportFunction z R)
    (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R)
      (spectralJetRobin
        (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)
        (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalFluxLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual gauge and flux factors preserve joint canonical Robin convergence. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def radialMatchedCanonicalFlux (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (Y Z : ℂ → ℝ → E₄) (lam : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  radialMatchedFluxBoundary n z R
      (spectralJetRobin
        (spectralPhysicalPair (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
          (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) R)
        (spectralPhysicalPair (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
          (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) R))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalRobinAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphy of the physical outgoing Robin matrix used for first chains. -/

namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable def radialMatchedCanonicalRobin (n : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (Y Z : ℂ → ℝ → E₄) (lam : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  spectralJetRobin
    (spectralPhysicalPair (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
      (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Y lam) R)
    (spectralPhysicalPair (radialShootingNu (n+radialInnerShootingThreshold) z-2*lam)
      (star (radialShootingNu (n+radialInnerShootingThreshold) z)-2*lam) (Z lam) R)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic dependence of the weak lower-order operator on the spectral
parameter and on the outgoing boundary matrix. -/

namespace DefocusingNLS

noncomputable local instance lowerOrderSpaceNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual lower-order spectral derivative contains the volume rotation
and the derivative of the outgoing boundary operator. -/

namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdProd_solutions_r8309c3_1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    IsBoundedSMul ℂ ((F × F) × (ℂ × ℂ) →L[ℂ] E) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := (F × F) × (ℂ × ℂ) →L[ℂ] E))
noncomputable def spectralLowerOrderSlope (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R :=
  spectralWeakOperatorSlope (E := SpectralHarmonicPair ell R) (F := SpectralRadialL2 R)
    (spectralHarmonicPairValues ell R)
    (spectralHarmonicPairTraces ell R hR) Q B

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFreePencilChainLift
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual constrained free compact pencil has no first analytic chain,
as used in the paper's spectral simplicity argument. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance freePencilChainLiftNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPencilAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphy of the finite-power matched pencil follows from its actual
mass and transport coefficients and the outgoing Robin family. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance matchedWeakAnalyticNormed (ell : ℕ) (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance matchedPencilAnalyticNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPencilUniformLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Locally uniform convergence of the actual finite-power compact pencil
from locally uniform convergence of its outgoing boundary matrices. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance compactUniformNormed (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted flux equations and integration by parts for the actual Jordan source. -/

open Set
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedForcedFirstSource (n : ℕ) (z : ProfileMatchingBall)
    (η lam : ℂ) (f g _F G : ℝ → ℂ) (r : ℝ) : ℂ :=
  η*(r : ℂ)^9*(radialMatchedMassFunction n z r : ℂ)*f r+
    (r : ℂ)^11*(radialMatchedMassFunction n z r : ℂ)*
      (2*((n+radialInnerShootingThreshold : ℕ) : ℂ)*
        ((‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ)*f r+
      (lam-((6-2*radialShootingA n : ℝ) : ℂ))*g r+G r)

noncomputable def radialMatchedForcedSecondSource (n : ℕ) (z : ProfileMatchingBall)
    (η lam : ℂ) (f g F _G : ℝ → ℂ) (r : ℝ) : ℂ :=
  η*(r : ℂ)^9*(radialMatchedMassFunction n z r : ℂ)*g r+
    (r : ℂ)^11*(radialMatchedMassFunction n z r : ℂ)*
      ((((6-2*radialShootingA n : ℝ) : ℂ)-lam)*f r-F r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymmetryPhase
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The phase symmetry is an actual solution of the two circular mode
equations for the constructed profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_phase_eigenpair (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) 0 0
      (fun r => Complex.I*radialMatchedEvenProfile n z r)
      (fun r => -Complex.I*star (radialMatchedEvenProfile n z r)) := by
  have hp := harmonicRadialEigenpair_phase (radialShootingA n)
    (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
    (radialMatchedEvenProfile n z) (fun r hr => by
      have h := radialMatchedEvenProfile_stationary n z hX hz r hr
      rw [oddPowerNonlinearity_eq]
      simpa only [Complex.ofReal_div,Complex.ofReal_ofNat,mul_assoc] using h)
  intro r hr
  simpa only [radialMatchedEvenProfile_nonneg n z r hr.le] using hp r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhaseSpectralMode
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The phase symmetry satisfies every regularity and integrability condition
retained for an actual radial spectral mode. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedPhaseMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) (hN : 7≤N) :
    RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) 0 0 := by
  let Q := radialMatchedEvenProfile n z
  have hQ := radialMatchedEvenProfile_contDiff n z hX hz
  have hf : ContDiff ℝ ∞ (fun r => Complex.I*Q r) := contDiff_const.mul hQ
  have hg : ContDiff ℝ ∞ (fun r => -Complex.I*star (Q r)) :=
    contDiff_const.mul ((starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hQ)
  have htop := radialMatchedEvenProfile_top_integrable n z hX hz N hN
  refine ⟨(fun r => Complex.I*Q r),(fun r => -Complex.I*star (Q r)),
    hf.of_le (by norm_num),hg.of_le (by norm_num),radialMatched_phase_eigenpair n z hX hz,
    hf.contDiffOn,hg.contDiffOn,?_,?_,?_,?_⟩
  · simpa only [← smul_eq_mul,iteratedDeriv_fun_const_smul_field,norm_smul,
      Complex.norm_I,one_mul,one_smul] using htop
  · simpa only [← smul_eq_mul,iteratedDeriv_fun_const_smul_field,iteratedDeriv_star_real,
      norm_smul,norm_neg,Complex.norm_I,one_mul,one_smul,norm_star] using htop
  · obtain ⟨B,hB,hb⟩ := radialMatchedEvenProfile_bounded n z hX hz
    refine ⟨B,hB,?_⟩
    intro r
    simpa only [Prod.norm_mk,norm_mul,norm_neg,Complex.norm_I,one_mul,norm_star,
      max_self] using hb r
  · refine ⟨1,by norm_num,Or.inl (mul_ne_zero Complex.I_ne_zero ?_)⟩
    exact radialMatchedEvenProfile_ne_zero n z hX 1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhysicalSlopeAsymptotic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The first radial derivative has the precise physical symbol order. -/

open Filter Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_scaled_deriv_tendsto (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    Tendsto (fun r : ℝ => r^(2*radialShootingA n+1)*‖deriv (radialMatchedProfile n z) r‖)
      atTop (nhds ‖radialShootingNu (n+radialInnerShootingThreshold) z*radialShootingM z‖) := by
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
    (radialShootingM z) (Real.log innerBoundaryRadius)
  have hZ : Tendsto Z atTop (nhds (radialShootingM z,0)) :=
    (radialExteriorCanonical_spec hX).2.1.tendsto
  have hZ1 : Tendsto (fun t => (Z t).1) atTop (nhds (radialShootingM z)) :=
    (continuous_fst.tendsto (radialShootingM z,(0 : ℂ))).comp hZ
  have hZ2 : Tendsto (fun t => (Z t).2) atTop (nhds (0 : ℂ)) :=
    (continuous_snd.tendsto (radialShootingM z,(0 : ℂ))).comp hZ
  have ht : Tendsto (fun r : ℝ => ‖ν*(Z (Real.log r)).1+(Z (Real.log r)).2‖)
      atTop (nhds ‖ν*radialShootingM z‖) := by
    simpa only [add_zero,Function.comp_def] using ((hZ1.const_mul ν).add hZ2).norm.comp Real.tendsto_log_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop innerBoundaryRadius,eventually_gt_atTop (0 : ℝ)] with r hr hr0
  have hν : 1-ν.re=2*radialShootingA n+1 := by
    dsimp only [ν]
    rw [radialShootingNu_physical]
    simp
    ring
  have hd : deriv (radialMatchedProfile n z) r=radialPhysicalExteriorSlope ν Z r := by
    rw [(radialMatchedProfile_hasDerivAt n z hX hz r hr0).deriv]
    simp only [radialMatchedJet,ite_eq_right (not_le.mpr hr),radialShootingPhysicalJet,
      radialPhysicalJet,ν,Z]
  rw [hd,← hν]
  exact (radialPhysicalExteriorSlope_scaled_norm ν Z r hr0).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeBounds
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Global boundedness and the weighted Sobolev condition for the time mode. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedEuler_bounded (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (c : ℂ) :
    ∃ B : ℝ, 0≤B ∧ ∀ r, ‖radialAffineEuler c (radialMatchedEvenProfile n z) r‖≤B := by
  have hQ := radialAffineEuler_contDiff c _ (radialMatchedEvenProfile_contDiff n z hX hz)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) hQ.continuous.continuousOn
  obtain ⟨D,hD,hb⟩ := radialMatchedEuler_signed_symbol n z hX hz c 0
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  refine ⟨max (max C 0) D,(le_max_right C 0).trans (le_max_left _ _),?_⟩
  intro r
  by_cases hr : |r|≤1
  · exact (hC r (abs_le.mp hr)).trans ((le_max_left C 0).trans (le_max_left _ _))
  · have har : 1≤|r| := (lt_of_not_ge hr).le
    have h := hb r har
    simp only [iteratedDeriv_zero,Nat.cast_zero,sub_zero] at h
    have hp : |r|^(-2*radialShootingA n)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos har (by linarith)
    exact (h.trans ((mul_le_mul_of_nonneg_left hp hD).trans_eq (mul_one D))).trans
      (le_max_right _ _)

theorem radialMatchedEuler_top_integrable (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (c : ℂ) (N : ℕ) (hN : 7≤N) :
    IntegrableOn (fun r : ℝ => r^11*
      ‖iteratedDeriv N (radialAffineEuler c (radialMatchedEvenProfile n z)) r‖^2) (Ioi 0) := by
  let T := radialAffineEuler c (radialMatchedEvenProfile n z)
  let s : ℝ := -2*radialShootingA n-(N : ℝ)
  have hT := radialAffineEuler_contDiff c _ (radialMatchedEvenProfile_contDiff n z hX hz)
  have hC : Continuous (fun r : ℝ => r^11*‖iteratedDeriv N T r‖^2) :=
    (continuous_id.pow 11).mul (((hT.continuous_iteratedDeriv N (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).norm).pow 2)
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  have hs : 11+2*s < -1 := by
    have hNr : (7 : ℝ)≤N := by exact_mod_cast hN
    dsimp [s]
    linarith
  obtain ⟨D,hD,hb⟩ := radialMatchedEuler_signed_symbol n z hX hz c N
  have hi := (integrableOn_Ioi_rpow_of_lt hs (by norm_num : (0 : ℝ)<1)).const_mul (D^2)
  have ht : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N T r‖^2) (Ioi 1) := by
    apply hi.mono' hC.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    have hb' := hb r (by simpa only [abs_of_pos hr0] using hr.le)
    rw [abs_of_pos hr0] at hb'
    have hpow : r^(11+2*s)=r^11*(r^s)^2 := by
      rw [Real.rpow_add hr0,show (2 : ℝ)*s=s*2 by ring,Real.rpow_mul hr0.le]
      simpa only [Nat.cast_ofNat] using congrArg₂ (fun x y : ℝ => x*y)
        (Real.rpow_natCast r 11) (Real.rpow_natCast (r^s) 2)
    have hsq := pow_le_pow_left₀ (norm_nonneg (iteratedDeriv N T r)) hb' 2
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hpow]
    calc
      _ ≤ r^11*(D*r^s)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by ring
  have hnear : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N T r‖^2) (Icc 0 1) :=
    hC.continuousOn.integrableOn_Icc
  apply (hnear.union ht).mono_set
  intro r hr
  by_cases h : r≤1
  · exact Or.inl ⟨hr.le,h⟩
  · exact Or.inr (lt_of_not_ge h)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeEigenpair
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The time-translation symmetry in the actual two-channel radial system. -/

open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_time_eigenpair (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    IsHarmonicRadialEigenpair (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedProfile n z) 0 1
      (radialAffineEuler ((radialShootingA n : ℂ)-
        Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ))
        (radialMatchedEvenProfile n z))
      (fun r => star (radialAffineEuler ((radialShootingA n : ℂ)-
        Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ))
        (radialMatchedEvenProfile n z) r)) := by
  have heta : ((0 : ℝ) : ℂ)=(0 : ℂ) := rfl
  have hlam : ((1 : ℝ) : ℂ)=(1 : ℂ) := by norm_num
  rw [← heta,← hlam]
  apply harmonicRadialEigenpair_of_real_first (eta := 0) (lam := 1)
  intro r hr
  let Q := radialMatchedEvenProfile n z
  let m := n+radialInnerShootingThreshold
  let a := radialShootingA n
  let b := radialShootingB (profileMatchingParameter z)
  let c : ℂ := (a : ℂ)-Complex.I*(b : ℂ)
  have hQ : ContDiff ℝ ∞ Q := radialMatchedEvenProfile_contDiff n z hX hz
  have hQr : Q r=radialMatchedProfile n z r := radialMatchedEvenProfile_nonneg n z r hr.le
  have hm : 2*(m : ℝ)*a=1 := by
    have h := radialShootingA_power n (profileMatchingParameter z)
    dsimp only [m,a]
    nlinarith
  have hs : Complex.I*(deriv (deriv Q) r+(11/r : ℝ)*deriv Q r)-
      (r/2 : ℝ)*deriv Q r-c*Q r-Complex.I*oddPowerNonlinearity m (Q r)=0 := by
    have h := radialMatchedEvenProfile_stationary n z hX hz r hr
    rw [oddPowerNonlinearity_eq]
    dsimp only [c,a,b,m,Q]
    push_cast at h ⊢
    linear_combination h
  have ht := (radialMatched_translation_eigenpair n z hX hz r hr).1
  rw [← hQr] at ht
  have hn : oddPowerDerivative m (Q r) (radialAffineEuler c Q r)=
      c*oddPowerNonlinearity m (Q r)+oddPowerNonlinearity m (Q r)+
        ((r : ℂ)/2)*oddPowerDerivative m (Q r) (deriv Q r) := by
    have hsm : (r : ℂ)/2*deriv Q r=(r/2 : ℝ) • deriv Q r := by
      simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_ofNat]
    rw [radialAffineEuler,map_add,hsm,map_smul,
      oddPower_time_cancellation a b m hm (Q r)]
    dsimp only [c]
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_ofNat]
  change (1 : ℂ)*radialAffineEuler c Q r = _
  rw [radialAffineEuler_second c Q hQ,radialAffineEuler_deriv c Q hQ,← hQr]
  simp only [oddPowerDerivative,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe,starL'_apply,smul_eq_mul] at hn
  dsimp only [radialAffineEuler,Q,c,a,b,m] at hs ht hn ⊢
  simp only [star_add,star_sub,star_mul,star_div₀,Complex.star_def,
    Complex.conj_ofReal,Complex.conj_I,map_ofNat] at hn ⊢
  simp only [starRingEnd_apply] at hn ⊢
  push_cast at hs ht hn ⊢
  have hrC : (r : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hr.ne'
  linear_combination (norm := (field_simp [hrC] <;> ring))
    -((radialShootingA n : ℂ)-Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)+1)*hs+
      ((r : ℂ)/2)*ht+Complex.I*hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeSpectralMode
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual nonzero radial time-translation spectral mode. -/

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedEuler_nonzero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ∃ r : ℝ, 0 < r ∧ radialAffineEuler ((radialShootingA n : ℂ)-
      Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ))
      (radialMatchedEvenProfile n z) r≠0 := by
  let c : ℂ := (radialShootingA n : ℂ)-
    Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)
  let T := radialAffineEuler c (radialMatchedEvenProfile n z)
  have hc : c≠0 := by
    intro he
    have hre := congrArg Complex.re he
    have ha : 0 < radialShootingA n := by
      unfold radialShootingA
      exact one_div_pos.mpr (mul_pos (by norm_num)
        (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
    simp only [c,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.zero_re] at hre
    exact ha.ne' hre
  have h0 : T 0≠0 := by
    simpa only [T,radialAffineEuler,Complex.ofReal_zero,zero_div,zero_mul,add_zero] using
      mul_ne_zero hc (radialMatchedEvenProfile_ne_zero n z hX 0)
  have hT := radialAffineEuler_contDiff c _ (radialMatchedEvenProfile_contDiff n z hX hz)
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), T r≠0 := hT.continuous.continuousAt.eventually_ne h0
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε/2,by linarith,hball ?_⟩
  simp only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
  rw [abs_of_pos (by linarith : 0<ε/2)]
  linarith

noncomputable def radialMatchedTimeMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) (hN : 7≤N) :
    RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) 0 1 := by
  let c : ℂ := (radialShootingA n : ℂ)-
    Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)
  let T := radialAffineEuler c (radialMatchedEvenProfile n z)
  have hf : ContDiff ℝ ∞ T :=
    radialAffineEuler_contDiff c _ (radialMatchedEvenProfile_contDiff n z hX hz)
  have hg : ContDiff ℝ ∞ (fun r => star (T r)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hf
  have ht := radialMatchedEuler_top_integrable n z hX hz c N hN
  refine ⟨T,(fun r => star (T r)),hf.of_le (by norm_num),hg.of_le (by norm_num),
    radialMatched_time_eigenpair n z hX hz,hf.contDiffOn,hg.contDiffOn,ht,?_,?_,?_⟩
  · simpa only [iteratedDeriv_conjugate_p0,norm_star] using ht
  · obtain ⟨B,hB,hb⟩ := radialMatchedEuler_bounded n z hX hz c
    refine ⟨B,hB,?_⟩
    intro r
    simpa only [Prod.norm_mk,norm_star,max_self] using hb r
  · obtain ⟨r,hr,hn⟩ := radialMatchedEuler_nonzero n z hX hz
    exact ⟨r,hr,Or.inl hn⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTranslationSpectralMode
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual translation mode, including its weighted top derivative and
nonvanishing at a positive radius. -/

open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedEvenProfile_deriv_nonzero (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ∃ r : ℝ, 0 < r ∧ deriv (radialMatchedEvenProfile n z) r≠0 := by
  have ha : 0 < radialShootingA n := by
    unfold radialShootingA
    exact one_div_pos.mpr (mul_pos (by norm_num)
      (Nat.cast_pos.mpr (radialShootingInner_power_pos n (profileMatchingParameter z))))
  have hnu : radialShootingNu (n+radialInnerShootingThreshold) z≠0 := by
    intro he
    have hre := congrArg Complex.re he
    rw [radialShootingNu_physical] at hre
    simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.zero_re] at hre
    norm_num at hre
    linarith
  have hpos : 0<‖radialShootingNu (n+radialInnerShootingThreshold) z*radialShootingM z‖ :=
    norm_pos_iff.mpr (mul_ne_zero hnu (radialShootingM_ne_zero z))
  have hp := (radialMatchedProfile_scaled_deriv_tendsto n z hX hz).eventually
    (eventually_gt_nhds hpos)
  obtain ⟨r,hpr,hr⟩ := (hp.and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨r,hr,?_⟩
  rw [(radialMatchedEvenProfile_eventuallyEq n z r hr).deriv_eq]
  intro he
  simp only [he,norm_zero,mul_zero] at hpr
  exact (lt_irrefl 0) hpr

noncomputable def radialMatchedTranslationMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) (hN : 7≤N) :
    RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) 11 (1/2) := by
  let f := deriv (radialMatchedEvenProfile n z)
  have hf : ContDiff ℝ ∞ f := (radialMatchedEvenProfile_contDiff n z hX hz).deriv'
  have hg : ContDiff ℝ ∞ (fun r => star (f r)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp hf
  have ht : IntegrableOn (fun r : ℝ => r^11*‖iteratedDeriv N f r‖^2) (Ioi 0) := by
    simpa only [iteratedDeriv_succ'] using
      radialMatchedEvenProfile_top_integrable n z hX hz (N+1) (by omega)
  refine ⟨f,(fun r => star (f r)),hf.of_le (by norm_num),hg.of_le (by norm_num),
    radialMatched_translation_eigenpair n z hX hz,hf.contDiffOn,hg.contDiffOn,
    ht,?_,?_,?_⟩
  · simpa only [iteratedDeriv_conjugate_p1,norm_star] using ht
  · obtain ⟨B,hB,hb⟩ := radialMatchedEvenProfile_iteratedDeriv_bounded n z hX hz 1
    refine ⟨B,hB,?_⟩
    intro r
    simpa only [Prod.norm_mk,norm_star,max_self,iteratedDeriv_one] using hb r
  · obtain ⟨r,hr,hn⟩ := radialMatchedEvenProfile_deriv_nonzero n z hX hz
    exact ⟨r,hr,Or.inl hn⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialSymmetrySpectralMode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! All three symmetry eigenvalues have actual nonzero radial spectral modes. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable def radialMatchedSymmetryMode (n ell N : ℕ) (hN : 7 ≤ N)
    (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (lam : ℂ)
    (hsym : (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2)) :
    RadialSpectralMode (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) N (radialMatchedProfile n z) ((ell : ℂ)*(ell+10)) lam := by
  apply Classical.choice
  rcases hsym with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by simpa using radialMatchedPhaseMode n z hX hz N hN⟩
  · exact ⟨by simpa using radialMatchedTimeMode n z hX hz N hN⟩
  · exact ⟨by convert radialMatchedTranslationMode n z hX hz N hN using 1; norm_num⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak first-chain load has a continuous radial source and therefore
produces classical fluxes across the core interface. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

noncomputable def spectralSecondChainSource (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R)
    (c ζ : ℂ) (x : ℝ) : ℂ :=
  spectralSecondContinuousSource ell R hR w u₁ c ζ x -
    (x : ℂ)^11 * (w.density x • spectralHarmonicRepresentative ell R hR u₀.fst x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFirstFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak first-chain load has a continuous radial source and therefore
produces classical fluxes across the core interface. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

noncomputable def spectralFirstChainSource (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R)
    (c ζ : ℂ) (x : ℝ) : ℂ :=
  spectralSecondContinuousSource ell R hR w (spectralSwapPair ell R u₁) (-c) (-ζ) x +
    (x : ℂ)^11 * (w.density x • spectralHarmonicRepresentative ell R hR u₀.snd x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalTestForms
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar test forms for classical representatives of energy vectors. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

noncomputable def spectralClassicalRadialPairing (R : ℝ) (q : ℝ → ℝ)
    (f : ℝ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∫ r, star (φ r)*(q r • f r) ∂radialPressureMeasure R

noncomputable def spectralClassicalAngularPairing (R : ℝ) (q : ℝ → ℝ)
    (f : ℝ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∫ r, star (φ r)*(q r • f r) ∂spectralAngularMeasure R

end DefocusingNLS

end OAI
end


