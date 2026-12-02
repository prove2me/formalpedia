-- Prove2me | Definitions.hex_79.hex_0b.Def_OAIQ533NLSB008
-- name    : OAIQ533NLSB008
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T06:38:08.963192+00:00
-- url     : https://prove2.me/theorems/790b716e-6efa-5192-ae64-540a541ff854
-- title:
--   Definitions bundle OAIQ533NLSB008 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 92 declarations of OpenAI's Lean: 50 definitions, 1 instance and 41 theorems. The definitions and types are `OAI.DefocusingNLS.expandingGlobalReaction`, `OAI.DefocusingNLS.expandingNonprincipalEnergy`, `OAI.DefocusingNLS.expandingPerturbationSource`, `OAI.DefocusingNLS.expandingPhysicalBall`, `OAI.DefocusingNLS.expandingPhysicalContinuous`, `OAI.DefocusingNLS.expandingProfilePhysicalPath`, `OAI.DefocusingNLS.expandingSchrodingerTrajectory`, `OAI.DefocusingNLS.expandingSmoothDerivative`, `OAI.DefocusingNLS.fixedCutoffProfile`, `OAI.DefocusingNLS.homogeneousAngularProjection`, `OAI.DefocusingNLS.homogeneousCommutatorRow`, `OAI.DefocusingNLS.homogeneousCommutatorRowValue`, `OAI.DefocusingNLS.homogeneousDyadicPiece`, `OAI.DefocusingNLS.homogeneousHarmonicMoment`, `OAI.DefocusingNLS.homogeneousHighFrequencyPart`, `OAI.DefocusingNLS.homogeneousLinearizedFirstCoefficient`, `OAI.DefocusingNLS.homogeneousLinearizedSecondCoefficient`, `OAI.DefocusingNLS.homogeneousLinearizedTopCommutator`, `OAI.DefocusingNLS.homogeneousLocalL2Observation`, `OAI.DefocusingNLS.homogeneousLowFrequencyPart`, `OAI.DefocusingNLS.homogeneousPairHarmonicMoment`, `OAI.DefocusingNLS.homogeneousPairSphereFunction`, `OAI.DefocusingNLS.homogeneousPolarDerivative`, `OAI.DefocusingNLS.homogeneousRadialAngularDerivative`, `OAI.DefocusingNLS.homogeneousRadialTest`, `OAI.DefocusingNLS.homogeneousRadialTestComponent`, `OAI.DefocusingNLS.homogeneousRealCoreCutoff`, `OAI.DefocusingNLS.homogeneousRealProduct`, `OAI.DefocusingNLS.homogeneousSimilarityDilation`, `OAI.DefocusingNLS.homogeneousWeightedObservation`, `OAI.DefocusingNLS.homogeneousWeightedObservationValue`, `OAI.DefocusingNLS.mapInteractionPatch`, `OAI.DefocusingNLS.modulatedCutoffProfile`, `OAI.DefocusingNLS.partialFilterKernel`, `OAI.DefocusingNLS.physicalFrameCutoff`, `OAI.DefocusingNLS.physicalModulationRadius`, `OAI.DefocusingNLS.physicalReferenceData`, `OAI.DefocusingNLS.profileCoreSchwartz`, `OAI.DefocusingNLS.radialFreeLog`, `OAI.DefocusingNLS.radialFreeVelocity` and 10 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Linear_ExpandingFilteredDerivatives`, `DefocusingNLS_Linear_ExpandingFilteredLimit`, `DefocusingNLS_Linear_ExpandingNonprincipalEnergy`, `DefocusingNLS_Linear_ExpandingPerturbationReaction`, `DefocusingNLS_Linear_ExpandingPhysicalTrajectory`, `DefocusingNLS_Linear_ExpandingProfilePhysicalPath`, `DefocusingNLS_Linear_ExpandingSlabMild`, `DefocusingNLS_Linear_ExpandingSmoothFilter`, `DefocusingNLS_Linear_HomogeneousAngularProjection`, `DefocusingNLS_Linear_HomogeneousCommutatorRows`, `DefocusingNLS_Linear_HomogeneousDilationDerivative`, `DefocusingNLS_Linear_HomogeneousDyadicPartition`, `DefocusingNLS_Linear_HomogeneousDyadicSeries`, `DefocusingNLS_Linear_HomogeneousFrequencySplit`, `DefocusingNLS_Linear_HomogeneousHarmonicFunctional`, `DefocusingNLS_Linear_HomogeneousHarmonicTransport`, `DefocusingNLS_Linear_HomogeneousLinearizedCommutator`, `DefocusingNLS_Linear_HomogeneousLinearizedCompact`, `DefocusingNLS_Linear_HomogeneousLocalL2`, `DefocusingNLS_Linear_HomogeneousNonlinearity`, `DefocusingNLS_Linear_HomogeneousPolarL2`, `DefocusingNLS_Linear_HomogeneousPolynomialMoment`, `DefocusingNLS_Linear_HomogeneousRadialL2`, `DefocusingNLS_Linear_HomogeneousRadialTestPairing`, `DefocusingNLS_Linear_HomogeneousWeightedObservation`, `DefocusingNLS_Linear_SchwartzDyadicCutoff`, `DefocusingNLS_Linear_SchwartzPartialDerivative`, `DefocusingNLS_Linear_SchwartzPartialKernel`, `DefocusingNLS_Linear_SobolevSymmetryFlow`, `DefocusingNLS_Nonlinear_CutoffForcingHistory`, `DefocusingNLS_Nonlinear_CutoffResidualDuhamel`, `DefocusingNLS_Nonlinear_FixedCutoffProfileDerivative`, `DefocusingNLS_Nonlinear_PhysicalModulationRadius`, `DefocusingNLS_Nonlinear_PhysicalModulationTaylor`, `DefocusingNLS_Nonlinear_PhysicalStartingFunction`, `DefocusingNLS_Nonlinear_SampledPhysicalFrame`, `DefocusingNLS_Profile_RadialBoundaryCoefficientContinuity`, `DefocusingNLS_Profile_RadialExteriorProfileLimit`, `DefocusingNLS_Profile_RadialExteriorShootingData`, `DefocusingNLS_Profile_RadialFreeAnnulus`, `DefocusingNLS_Profile_RadialFreeDecay`, `DefocusingNLS_Profile_RadialFreeDeformation`, `DefocusingNLS_Profile_RadialFreeModulus`, `DefocusingNLS_Profile_RadialFreePhysicalNormalization`, `DefocusingNLS_Profile_RadialFreeRiccati`, `DefocusingNLS_Profile_RadialMatchedBlowup`, `DefocusingNLS_Profile_RadialMatchedProfileLimit`, `DefocusingNLS_Profile_RadialMatchedSymbol`, `DefocusingNLS_Spectrum_SpectralHarmonicComplexForm`, `DefocusingNLS_Spectrum_SpectralHarmonicCoordinates`, `DefocusingNLS_Spectrum_SpectralHarmonicObservation`, `DefocusingNLS_Spectrum_SpectralHarmonicPenaltyLimit`, `DefocusingNLS_Spectrum_SpectralPressureAway`, `DefocusingNLS_Spectrum_SpectralWeightedCoreWeak`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`; the bundles `OAIQ533NLSB004` and `OAIQ533NLSB005` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLSB009` and `OAIQ533NLSB010`; the statement `OAI.DefocusingNLS.spectralWeakEquation_robin_C1`; the proofs of `OAI.DefocusingNLS.continuousDiagonalCoordinateOrbits_of_linear`, `OAI.DefocusingNLS.cutoffProfile_coordinate_transfer_of_inverse` and `OAI.DefocusingNLS.physicalCoordinateStableOrbits_open`.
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
import Mathlib.Algebra.Order.Field.GeomSum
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
import Mathlib.Analysis.Normed.Module.RCLike.Real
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
import Definitions.hex_2b.hex_a5.Def_OAIQ533NLSB004
import Definitions.hex_15.hex_a3.Def_OAIQ533NLSB005

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power nonlinearity on the whole-space homogeneous algebra -/

open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousRealProduct (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℝ] HomogeneousY a k →L[ℝ] HomogeneousY a k :=
  (homogeneousYProduct a k ha ha1 hk).bilinearRestrictScalars ℝ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicSeries
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A quantitative dyadic criterion for membership in the faithful Y space

Summable bounds on normalized annular pieces give convergence in Y and
identify the physical representative of the sum.
-/

open MeasureTheory

namespace DefocusingNLS

noncomputable def homogeneousDyadicPiece (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (n : ℕ) : HomogeneousY a k :=
  homogeneousDilation a k ((2 : ℝ) ^ n) ha ha1 hk (one_le_pow₀ (by norm_num)) (v n)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact local L² observation

The measure is ordinary Lebesgue measure on the closed Euclidean ball.
The observation agrees almost everywhere with the actual physical Fourier
realization and is compact by the already proved uniform local observation.
-/

open MeasureTheory Set

namespace DefocusingNLS

noncomputable def homogeneousLocalL2Observation (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    HomogeneousY a k →L[ℂ] Lp ℂ 2 (homogeneousBallMeasure R) :=
  (BoundedContinuousFunction.toLp 2 (homogeneousBallMeasure R) ℂ).comp
    (homogeneousLocalObservation a k ha ha1 hk (Metric.closedBall 0 R))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothFilter
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

noncomputable def expandingPhysicalContinuous (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) : C(E, ℂ) where
  toFun y := spatialFourierSeries (expandingFourierCoefficient a k L f) (L⁻¹ • y)
  continuous_toFun := (continuous_spatialFourierSeries _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)).comp
      (continuous_const_smul L⁻¹)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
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

theorem homogeneousCoreCutoff_hasCompactSupport :
    HasCompactSupport (homogeneousCoreCutoff : E → ℂ) :=
  homogeneousCoreBump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

theorem homogeneousAnnulusCutoff_hasCompactSupport :
    HasCompactSupport (homogeneousAnnulusCutoff : E → ℂ) := by
  exact (homogeneousCoreCutoff_hasCompactSupport.comp_homeomorph
    homogeneousHalfScale.toHomeomorph).sub homogeneousCoreCutoff_hasCompactSupport

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothly filtered expanding-torus data converge on physical compact sets -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def expandingPhysicalBall (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    C(Metric.closedBall (0 : E) R, ℂ) :=
  shiftedBallRestriction R (expandingPhysicalContinuous a k L ha ha1 hk hL f) 0

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered frequency derivatives of the compactly filtered torus field -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def smoothDerivativeKernel (R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) : 𝓢(E, ℂ) :=
  homogeneousOrderedDerivative N j (radianInverseKernel (smoothFrequencyCutoff R hR))

noncomputable def expandingSmoothDerivative (L R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) : FourierL2 →L[ℂ] FourierL2 :=
  expandingSchwartzFilter L (smoothDerivativeKernel R hR N j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeightedObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneousPhysical_weighted_memLp (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) (f : HomogeneousY a k) :
    MemLp (fun x => V x * homogeneousPhysicalCLM a k ha ha1 hk f x) 2 volume := by
  let C := ‖homogeneousPointEvaluation a k ha ha1 hk 0‖ * ‖f‖
  apply (hV.norm.const_mul C).mono'
    (hV.aestronglyMeasurable.mul (homogeneousPhysicalCLM a k ha ha1 hk f).continuous.aestronglyMeasurable)
  filter_upwards [] with x
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_mul_of_nonneg_left (homogeneousPhysical_point_bound a k ha ha1 hk f x)
    (norm_nonneg _)).trans_eq (mul_comm _ _)

noncomputable def homogeneousWeightedObservationValue (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) (f : HomogeneousY a k) : Lp ℂ 2 (volume : Measure E) :=
  (homogeneousPhysical_weighted_memLp a k ha ha1 hk V hV f).toLp
    (fun x => V x * homogeneousPhysicalCLM a k ha ha1 hk f x)

theorem homogeneousWeightedObservationValue_ae (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) (f : HomogeneousY a k) :
    homogeneousWeightedObservationValue a k ha ha1 hk V hV f =ᵐ[volume]
      (fun x => V x * homogeneousPhysicalCLM a k ha ha1 hk f x) := MemLp.coeFn_toLp _

theorem homogeneousWeightedObservationValue_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) (f : HomogeneousY a k) :
    ‖homogeneousWeightedObservationValue a k ha ha1 hk V hV f‖ ≤
      (‖hV.toLp V‖ * ‖homogeneousPointEvaluation a k ha ha1 hk 0‖) * ‖f‖ := by
  have h : ‖homogeneousWeightedObservationValue a k ha ha1 hk V hV f‖ ≤
      (‖homogeneousPointEvaluation a k ha ha1 hk 0‖ * ‖f‖) * ‖hV.toLp V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV f,
      hV.coeFn_toLp] with x hx hv
    rw [hx, norm_mul, hv]
    exact (mul_le_mul_of_nonneg_left (homogeneousPhysical_point_bound a k ha ha1 hk f x)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  exact h.trans_eq (by ring)

noncomputable def homogeneousWeightedObservation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) : HomogeneousY a k →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
  let A : HomogeneousY a k →ₗ[ℂ] Lp ℂ 2 (volume : Measure E) :=
    { toFun := homogeneousWeightedObservationValue a k ha ha1 hk V hV
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV (f + g),
          homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV f,
          homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV g,
          Lp.coeFn_add (homogeneousWeightedObservationValue a k ha ha1 hk V hV f)
            (homogeneousWeightedObservationValue a k ha ha1 hk V hV g)] with x hfg hf hg hadd
        rw [hfg, hadd, Pi.add_apply, hf, hg, map_add, ZeroAtInftyContinuousMap.add_apply, mul_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV (c • f),
          homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV f,
          Lp.coeFn_smul c (homogeneousWeightedObservationValue a k ha ha1 hk V hV f)] with x hcf hf hsmul
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf, map_smul, ZeroAtInftyContinuousMap.smul_apply]
        simp only [smul_eq_mul]
        ring }
  A.mkContinuous (‖hV.toLp V‖ * ‖homogeneousPointEvaluation a k ha ha1 hk 0‖)
    (homogeneousWeightedObservationValue_norm_le a k ha ha1 hk V hV)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPartialDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Partial Cartesian symbols and their compactly supported Schwartz derivatives -/

open Set
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_schwartzPartialDerivative (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (K : 𝓢(E, ℂ)) :
    ∃ G : 𝓢(E, ℂ),
      (∀ ξ : E, radianFourierKernel G ξ = homogeneousPartialSymbol N j s ξ * radianFourierKernel K ξ) ∧
      tsupport (G : E → ℂ) ⊆ tsupport (K : E → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨K, ?_, subset_rfl⟩
      intro ξ
      simp [homogeneousPartialSymbol]
  | @insert i s hi ih =>
      obtain ⟨G, hG, hsup⟩ := ih
      refine ⟨∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) (j i)} G, ?_, ?_⟩
      · intro ξ
        rw [radianFourierKernel_lineDeriv, hG]
        simp only [EuclideanSpace.inner_basisFun_real, homogeneousPartialSymbol,
          Finset.prod_insert hi]
        ring
      · exact (SchwartzMap.tsupport_lineDerivOp_subset _ G).trans hsup

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPartialKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Concrete partial-derivative kernels for the finite product formula -/

open Set
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzPartialDerivative (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (K : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  Classical.choose (exists_schwartzPartialDerivative N j s K)

noncomputable def partialFilterKernel (R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) (s : Finset (Fin N)) : 𝓢(E, ℂ) :=
  schwartzPartialDerivative N j s (radianInverseKernel (smoothFrequencyCutoff R hR))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonprincipalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonprincipal quadratic form and its uniform bounds -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

noncomputable local instance nonprincipalEnergyMeasure_r889cd8_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nonprincipalEnergyProbability_r889cd8_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def expandingNonprincipalEnergy (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (P : ℝ) (hP : 0 ≤ P)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ P)
    (f : FourierL2) : ℝ :=
  inner ℝ f (expandingLinearizedPotential a N L ha ha1 hN hL m q f) -
    ∑ j : Fin N → Fin 12,
      inner ℝ (expandingOrderedPhysicalEnergy a L N hL j f)
        (torusPrincipalPotential m (expandingUnitTorusFunction a N L q)
          (expandingUnitTorusFunction a N L q).continuous P hP hQB
          (expandingOrderedPhysicalEnergy a L N hL j f))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationReaction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

noncomputable def expandingPerturbationSource (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q g v : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, v t) -
    expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0 (t, v t)
  continuous_toFun :=
    ((expandingPerturbationReaction a k L T ha ha1 hk hL m q g).continuous.comp
      (continuous_id.prodMk v.continuous)).sub
      ((expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0).continuous.comp
        (continuous_id.prodMk v.continuous))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalTrajectory
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The constructed moving-scale solution belongs to the maximal physical flow -/

open Set Filter Topology

namespace DefocusingNLS

noncomputable def expandingSchrodingerTrajectory (a b k L S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hS : 0 ≤ S)
    (u : C(Icc (0 : ℝ) S, FourierL2)) (t : ℝ) : FourierL2 :=
  expandingPhysicalAmplitude a b L (expandingInverseClock L t) •
    expandingToSobolev a k ha1 hk
      (expandingPhysicalPath a k L S ha hk hL u (projIcc 0 S hS (expandingInverseClock L t)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDyadicCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical dyadic assembly of a cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def profileCoreSchwartz (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : 𝓢(E, ℂ) :=
  (homogeneousCoreCutoff_hasCompactSupport.mul_right (f' := Q)).toSchwartzMap
    (homogeneousCoreCutoff.smooth'.mul hQ)

@[simp] theorem profileCoreSchwartz_apply (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    profileCoreSchwartz Q hQ y = homogeneousCoreCutoff y * Q y := rfl

theorem profileCoreSchwartz_hasCompactSupport (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    HasCompactSupport (profileCoreSchwartz Q hQ : E → ℂ) :=
  homogeneousCoreCutoff_hasCompactSupport.mul_right

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfilePhysicalPath
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual linearized trajectory in physical space-time coordinates -/

open Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingProfileTrajectory expandingTorusFunction expandingSpacetimePath

noncomputable def expandingProfilePhysicalPath (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ Q) (f : FourierL2) : C(Icc (0 : ℝ) T × E, ℂ) :=
  expandingSpacetimePath a k L T ha ha1 hk hL
    (expandingProfileTrajectory a b k L T ha ha1 hk hL hT m Q hQ q hq f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSlabMild
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # From adjacent mild equations to the global similarity equation

The exact restart identity transports the actual forcing at each successive
radius.  Consequently a continuous path satisfying the equation on every
equal slab satisfies the original mild equation on every finite interval.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

noncomputable def expandingGlobalReaction (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (u : ℝ → FourierL2) (t : ℝ) : FourierL2 :=
  (-Complex.I) • expandingOddPower a k (expandingRadius L (max 0 t)) ha ha1 hk
    (hL.trans (expandingRadius_ge L _ hL (le_max_left _ _))) m (u t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolarL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

/-- Every Cartesian derivative from the homogeneous completion has an exact
sphere/radius L² representative with the same norm. -/
noncomputable def homogeneousPolarDerivative (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12) :
    HomogeneousY a N →L[ℂ] Lp ℂ 2 physicalPolarMeasure :=
  physicalPolarL2.toContinuousLinearMap.comp
    (homogeneousPhysicalDerivative a N ha ha1 hk j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAngularProjection
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical angular projections of the actual physical realization

Only square integrability of the angular test is needed. Harmonicity and
the angular eigenvalue are deliberately absent from this calculus lemma.
-/

open MeasureTheory Set Filter Topology

namespace DefocusingNLS

noncomputable def homogeneousAngularProjection (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (h : PhysicalUnitSphere → ℂ) (u : HomogeneousY a k) (r : ℝ) : ℂ :=
  ∫ ω, inner ℂ (h ω) (homogeneousPhysicalCLM a k ha ha1 hk u (r • ω.1)) ∂physicalSphereMeasure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorRows
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded rows of the frequency-localized commutator

Each row of the actual commutator kernel, after a fixed Schwartz frequency
cutoff, is a bounded functional on the faithful homogeneous space. This
gives pointwise convergence from weak convergence without assuming an
unproved compact operator.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousCommutatorRow_integrable (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E) (u : HomogeneousY a k) :
    Integrable (fun η : E => homogeneousCommutatorRowKernel N j V χ ξ η * u η) := by
  apply (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1.bdd_mul
    (c := homogeneousCommutatorRowBound N j V χ ξ)
    (homogeneousCommutatorRowKernel_continuous N j V χ ξ).aestronglyMeasurable
  exact ae_of_all _ (homogeneousCommutatorRowKernel_norm_le N j V χ ξ)

noncomputable def homogeneousCommutatorRowValue (a k : ℝ)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E) (u : HomogeneousY a k) : ℂ :=
  ∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η * u η

theorem homogeneousCommutatorRowValue_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E) (u : HomogeneousY a k) :
    ‖homogeneousCommutatorRowValue a k N j V χ ξ u‖ ≤
      (homogeneousCommutatorRowBound N j V χ ξ *
        Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹)) * ‖u‖ := by
  let C := homogeneousCommutatorRowBound N j V χ ξ
  have hC : 0 ≤ C := homogeneousCommutatorRowBound_nonneg N j V χ ξ
  have hu := integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)
  have hn : Real.sqrt (∫ η : E, ‖u η‖ ^ 2 ∂homogeneousFourierMeasure a k) = ‖u‖ := by
    rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  have hlu : (∫ η : E, ‖u η‖) ≤
      Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹) * ‖u‖ := by
    simpa only [hn] using hu.2
  have hm := integral_mono_of_nonneg (ae_of_all _ (fun η : E => norm_nonneg
    (homogeneousCommutatorRowKernel N j V χ ξ η * u η)))
    (hu.1.norm.const_mul C) (ae_of_all _ (fun η => by
      change ‖homogeneousCommutatorRowKernel N j V χ ξ η * u η‖ ≤ C * ‖u η‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (homogeneousCommutatorRowKernel_norm_le N j V χ ξ η)
        (norm_nonneg _)))
  calc
    _ ≤ ∫ η : E, ‖homogeneousCommutatorRowKernel N j V χ ξ η * u η‖ :=
      norm_integral_le_integral_norm _
    _ ≤ C * ∫ η : E, ‖u η‖ := hm.trans_eq (integral_const_mul _ _)
    _ ≤ C * (Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hlu hC
    _ = _ := by ring

noncomputable def homogeneousCommutatorRow (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E) :
    HomogeneousY a k →L[ℂ] ℂ := by
  let A : HomogeneousY a k →ₗ[ℂ] ℂ :=
    { toFun := homogeneousCommutatorRowValue a k N j V χ ξ
      map_add' := by
        intro u v
        have huv := (Lp.coeFn_add u v).filter_mono
          (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
        change (∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η * (u + v) η) = _
        rw [integral_congr_ae (by
          filter_upwards [huv] with η hη
          rw [hη, Pi.add_apply, mul_add]),
          integral_add (homogeneousCommutatorRow_integrable a k ha ha1 hk N j V χ ξ u)
            (homogeneousCommutatorRow_integrable a k ha ha1 hk N j V χ ξ v)]
        rfl
      map_smul' := by
        intro c u
        have hcu := (Lp.coeFn_smul c u).filter_mono
          (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
        change (∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η * (c • u) η) =
          c * ∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η * u η
        have he : (fun η : E => homogeneousCommutatorRowKernel N j V χ ξ η * (c • u) η) =ᵐ[volume]
            (fun η : E => c * (homogeneousCommutatorRowKernel N j V χ ξ η * u η)) := by
          filter_upwards [hcu] with η hη
          simp only [hη, Pi.smul_apply, smul_eq_mul]
          ring
        rw [integral_congr_ae he, integral_const_mul] }
  exact A.mkContinuous (homogeneousCommutatorRowBound N j V χ ξ *
    Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹))
    (homogeneousCommutatorRowValue_norm_le a k ha ha1 hk N j V χ ξ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilationDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Right differentiation of the physical similarity dilation -/

open Filter Set Topology

namespace DefocusingNLS

noncomputable def homogeneousSimilarityDilation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (s : ℝ) :
    HomogeneousY a k →L[ℂ] HomogeneousY a k :=
  homogeneousDilation a k (Real.exp (max s 0 / 2)) ha ha1 hk
    (Real.one_le_exp_iff.mpr (by positivity))

attribute [local irreducible] homogeneousDilation homogeneousSimilarityDilation

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFrequencySplit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete low/high frequency splitting on the Schwartz domain

The low cutoff equals one up to R and vanishes beyond 2R. Its complement
does not increase any homogeneous Fourier energy.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousLowFrequencyPart (R : ℝ) (hR : 0 < R) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  Classical.choose (radianFourierKernel_surjective
    (SchwartzMap.smulLeftCLM ℂ (homogeneousFrequencyCutoff R hR) (radianFourierKernel f)))

noncomputable def homogeneousHighFrequencyPart (R : ℝ) (hR : 0 < R) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  f - homogeneousLowFrequencyPart R hR f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeRiccati
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic derivative of the actual free exterior and its real Riccati system. -/

namespace DefocusingNLS

noncomputable def radialFreeLog (b r : ℝ) : ℂ :=
  deriv (radialFreeRaw b) r / radialFreeRaw b r

theorem radialFreeRaw_hasDerivAt (b r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialFreeRaw b)
      (freeRadialTangent r * deriv (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6)
        (freeRadialArgument r)) r := by
  exact (analyticOnNhd_regularizedSlowSolution_slit (-Complex.I*(b : ℂ)) 6
    (by simp) _ (freeRadialArgument_mem_slit hr)).differentiableAt.hasDerivAt.scomp r
      (hasDerivAt_freeRadialArgument r)

theorem radialFreeRaw_hasDerivAt_deriv (b r : ℝ) (hr : 0 < r) :
    HasDerivAt (deriv (radialFreeRaw b))
      (-radialFreeCoefficient r*deriv (radialFreeRaw b) r-(b : ℂ)*radialFreeRaw b r) r := by
  have h := analytic_path_hasDerivAt_deriv
    (regularizedSlowSolution (-Complex.I*(b : ℂ)) 6)
    freeRadialArgument freeRadialTangent r
    (analyticOnNhd_regularizedSlowSolution_slit (-Complex.I*(b : ℂ)) 6
      (by simp) _ (freeRadialArgument_mem_slit hr))
    hasDerivAt_freeRadialArgument (-Complex.I/2) (hasDerivAt_freeRadialTangent r)
  have he := freeRadial_raw_equation b r hr
  change deriv (deriv (radialFreeRaw b)) r +
    ((11 : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)*deriv (radialFreeRaw b) r+
    (b : ℂ)*radialFreeRaw b r=0 at he
  have hc : (11 : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2=radialFreeCoefficient r := by
    simp only [radialFreeCoefficient]
    push_cast
    ring
  rw [hc] at he
  have hd := h.deriv
  change HasDerivAt (deriv (radialFreeRaw b)) _ r at h
  change deriv (deriv (radialFreeRaw b)) r = _ at hd
  rw [← hd] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  linear_combination -he

theorem radial_free_log_riccati (b r : ℝ) (hr : 0 < r)
    (hF : radialFreeRaw b r ≠ 0) :
    HasDerivAt (radialFreeLog b)
      (-(radialFreeLog b r)^2-radialFreeCoefficient r*radialFreeLog b r-(b : ℂ)) r := by
  have h := (radialFreeRaw_hasDerivAt_deriv b r hr).div
    (radialFreeRaw_hasDerivAt b r hr) hF
  rw [← (radialFreeRaw_hasDerivAt b r hr).deriv] at h
  apply h.congr_deriv
  dsimp [radialFreeLog]
  field_simp [hF]
  ring

theorem radialFreeLog_eq_j (b r : ℝ) (hr : 0 < r) :
    radialFreeLog b r = Complex.I*((r/2 : ℝ) : ℂ)*
      ProfileCertificate.freeProfileJ b (r^2/4) := by
  rw [ProfileCertificate.freeProfileJ_eq_log_derivative b (r^2/4)
    (div_pos (sq_pos_of_pos hr) (by norm_num))]
  dsimp [radialFreeLog]
  rw [(radialFreeRaw_hasDerivAt b r hr).deriv]
  dsimp [radialFreeRaw,freeRadialTangent,freeRadialArgument]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified slow free solution has nonincreasing modulus beyond the matching radius. -/

open Set
namespace DefocusingNLS

theorem radialFreeLog_components_j (b r : ℝ) (hr : 0 < r) :
    (radialFreeLog b r).re = -(r/2)*(ProfileCertificate.freeProfileJ b (r^2/4)).im ∧
    (radialFreeLog b r).im+r/4 =
      r*((1/4 : ℝ)+(ProfileCertificate.freeProfileJ b (r^2/4)).re/2) := by
  rw [radialFreeLog_eq_j b r hr]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_add]
  constructor <;> ring

theorem radialFreeLog_nonpos_on_disk
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ)) :
    let b := (ProfileCertificate.centerB : ℝ)+w.val.re
    ∀ r, innerBoundaryRadius ≤ r → (radialFreeLog b r).re ≤ 0 := by
  intro b
  let Z := (ProfileCertificate.centerZ : ℝ)+w.val.im
  let R := freeProfileRadius Z
  let u := fun r => (radialFreeLog b r).re
  let v := fun r => (radialFreeLog b r).im+r/4
  obtain ⟨hb,hZ⟩ := ProfileCertificate.disk_coordinates w
  have hZ' : |Z-(ProfileCertificate.centerZ : ℝ)| ≤ (1/100000000 : ℝ) := by
    simpa only [Z,add_sub_cancel_left,ProfileCertificate.radius,Rat.cast_div,
      Rat.cast_one,Rat.cast_ofNat] using hZ
  obtain ⟨hR,hS,hshell⟩ := radial_boundary_shell_geometry Z hZ'
  change (3 : ℝ) ≤ R at hR
  change innerBoundaryRadius-R ∈ _ at hshell
  have hRS : R ≤ innerBoundaryRadius := by linarith [hshell.1]
  have hRU : R ≤ (7/2 : ℝ) := by linarith
  have hZ0 : 0 < Z := by
    have hz := (abs_le.mp hZ).1
    dsimp [Z]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hz ⊢
    linarith
  have hb0 : (334/1000 : ℝ) ≤ b := by
    have hb' := (abs_le.mp hb).1
    dsimp [b]
    norm_num [ProfileCertificate.centerB,ProfileCertificate.radius] at hb' ⊢
    linarith
  have hz (r : ℝ) (hr : R ≤ r) : Z ≤ r^2/4 := by
    have hsq := freeProfileRadius_sq hZ0.le
    change R^2/4=Z at hsq
    nlinarith
  have hraw (r : ℝ) (hr : R ≤ r) : radialFreeRaw b r ≠ 0 :=
    (ProfileCertificate.disk_free_exterior w (r^2/4) (hz r hr)).1
  have hd (r : ℝ) (hr : R ≤ r) :=
    radial_riccati_components (radialFreeLog b) b r (by linarith)
      (radial_free_log_riccati b r (by linarith) (hraw r hr))
  have huc : ContinuousOn u (Ici R) := by
    intro r hr
    exact (hd r hr).1.continuousAt.continuousWithinAt
  have hvc : ContinuousOn v (Ici R) := by
    intro r hr
    exact (hd r hr).2.continuousAt.continuousWithinAt
  have hjR : ‖ProfileCertificate.freeProfileJ b Z‖ < (3/1000000000 : ℝ) :=
    ProfileCertificate.diskProfile_bound w
  have hjre := (abs_le.mp (Complex.abs_re_le_norm (ProfileCertificate.freeProfileJ b Z))).1
  have hjim := (abs_le.mp (Complex.abs_im_le_norm (ProfileCertificate.freeProfileJ b Z))).1
  have hjRcomp := radialFreeLog_components_j b R (by linarith)
  rw [show R^2/4=Z from freeProfileRadius_sq hZ0.le] at hjRcomp
  have hvR : 0 ≤ v R := by
    dsimp [v]
    rw [hjRcomp.2]
    have : 0 ≤ (1/4 : ℝ)+(ProfileCertificate.freeProfileJ b Z).re/2 := by linarith
    exact mul_nonneg (by linarith) this
  have huR : u R ≤ (1/100000000 : ℝ) := by
    dsimp [u]
    rw [hjRcomp.1]
    have hRR : R ≤ (10/3 : ℝ) := hRS.trans hS
    nlinarith
  have hvnon : ∀ r ∈ Icc R (7/2 : ℝ), 0 ≤ v r :=
    radial_phase_nonneg u v R (7/2)
      (hvc.mono (fun _ hr => hr.1)) hvR (fun r hr => (hd r hr.1).2)
  have hpot : ∀ r ∈ Icc R (7/2 : ℝ),
      (18/100 : ℝ) < b+r^2/16-(v r)^2 := by
    intro r hr
    have hc := (radialFreeLog_components_j b r (by linarith [hr.1])).2
    have hj := (ProfileCertificate.disk_free_exterior w (r^2/4) (hz r hr.1)).2.1
    have hupper : v r ≤ (543/2000 : ℝ)*r := by
      dsimp [v]
      rw [hc]
      have hh := mul_nonneg (by linarith [hr.1] : 0 ≤ r) (sub_nonneg.mpr hj.le)
      nlinarith
    apply radial_free_potential_lower b r (v r) hb0 (by linarith [hr.1])
      (by nlinarith [hr.1,hr.2]) (hvnon r hr) hupper
  have huS : u innerBoundaryRadius < 0 :=
    radial_riccati_shell u v b R innerBoundaryRadius hR hRS
      (by linarith [hshell.2]) (by linarith [hshell.1])
      (huc.mono (fun _ hr => hr.1)) huR (fun r hr => (hd r hr.1).1)
      (fun r hr => hpot r ⟨hr.1,hr.2.trans (by linarith)⟩)
  have hunon : ∀ r ∈ Icc innerBoundaryRadius (7/2 : ℝ), u r ≤ 0 :=
    radial_riccati_nonpos u v b innerBoundaryRadius (7/2)
      (huc.mono (fun _ hr => hRS.trans hr.1)) huS.le
      (fun r hr => (hd r (hRS.trans hr.1)).1)
      (fun r hr => lt_trans (by norm_num) (hpot r ⟨hRS.trans hr.1,hr.2⟩))
  intro r hr
  by_cases hru : r ≤ (7/2 : ℝ)
  · exact hunon r ⟨hr,hru⟩
  · have hrr : 0 < r := by linarith
    have hj := (ProfileCertificate.disk_free_exterior w (r^2/4)
      (hz r (hRS.trans hr))).2.2 (by nlinarith)
    rw [(radialFreeLog_components_j b r hrr).1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hj.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeModulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Modulus monotonicity and the exact normalization factor for the outgoing free H solution. -/

open Set
namespace DefocusingNLS

theorem radialFreeRaw_norm_antitone
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ)) :
    AntitoneOn (fun r => ‖radialFreeRaw ((ProfileCertificate.centerB : ℝ)+w.val.re) r‖)
      (Ici innerBoundaryRadius) := by
  let b := (ProfileCertificate.centerB : ℝ)+w.val.re
  let Z := (ProfileCertificate.centerZ : ℝ)+w.val.im
  have hz := (ProfileCertificate.disk_coordinates w).2
  have hZ : |Z-(ProfileCertificate.centerZ : ℝ)| ≤ (1/100000000 : ℝ) := by
    simpa [Z,ProfileCertificate.radius] using hz
  obtain ⟨hR,_,hshell⟩ := radial_boundary_shell_geometry Z hZ
  have hZ0 : 0 < Z := by
    have hh := (abs_le.mp hz).1
    dsimp [Z]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hh ⊢
    linarith
  have hsq := freeProfileRadius_sq hZ0.le
  have hRS : freeProfileRadius Z ≤ innerBoundaryRadius := by
    dsimp [freeProfileRadius]
    linarith [hshell.1]
  have hraw (r : ℝ) (hr : innerBoundaryRadius ≤ r) : radialFreeRaw b r ≠ 0 := by
    apply (ProfileCertificate.disk_free_exterior w (r^2/4) ?_).1
    have := hRS.trans hr
    dsimp [freeProfileRadius] at hsq this
    nlinarith
  have hd (r : ℝ) (hr : innerBoundaryRadius ≤ r) :
      HasDerivAt (fun t => Complex.normSq (radialFreeRaw b t))
        (2*Complex.normSq (radialFreeRaw b r)*(radialFreeLog b r).re) r := by
    have hh := radialFreeRaw_hasDerivAt b r (by linarith [innerBoundaryRadius_bounds.1])
    have hh' : HasDerivAt (radialFreeRaw b) (deriv (radialFreeRaw b) r) r :=
      hh.deriv ▸ hh
    exact complex_normSq_log_derivative _ r _ hh' (hraw r hr)
  have hc : ContinuousOn (fun t => Complex.normSq (radialFreeRaw b t))
      (Ici innerBoundaryRadius) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici innerBoundaryRadius) hc
    (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
    (fun r hr => mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
      (radialFreeLog_nonpos_on_disk w r (interior_subset hr)))
  intro r hr s hs hrs
  have h := hanti hr hs hrs
  change Complex.normSq (radialFreeRaw b s) ≤ Complex.normSq (radialFreeRaw b r) at h
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  change ‖radialFreeRaw b s‖ ≤ ‖radialFreeRaw b r‖
  nlinarith [norm_nonneg (radialFreeRaw b r),norm_nonneg (radialFreeRaw b s)]

theorem radialFreeSlowValue_norm (b t : ℝ) (m : ℂ) :
    ‖radialFreeSlowValue (-Complex.I*(b : ℂ)) m t‖ =
      (‖m‖/Real.exp (b*Real.pi/2))*‖radialFreeRaw b (Real.exp t)‖ := by
  have he : (Real.exp t)^2=Real.exp (2*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  change ‖m*((radialFreeSlowArgument t)^(-Complex.I*(b : ℂ))*
    regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (radialFreeSlowArgument t))‖ = _
  rw [norm_mul,norm_mul,radialFreeSlow_cpow_norm]
  have hh : radialFreeRaw b (Real.exp t)=
      regularizedSlowSolution (-Complex.I*(b : ℂ)) 6 (radialFreeSlowArgument t) := by
    dsimp [radialFreeRaw,freeRadialArgument,radialFreeSlowArgument]
    rw [he]
  rw [hh]
  ring

theorem radialFreeSlowValue_norm_antitone
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ)) (m : ℂ) :
    AntitoneOn
      (fun t => ‖radialFreeSlowValue
        (-Complex.I*(((ProfileCertificate.centerB : ℝ)+w.val.re : ℝ) : ℂ)) m t‖)
      (Ici (Real.log innerBoundaryRadius)) := by
  intro s hs t ht hst
  change ‖radialFreeSlowValue (-Complex.I*(((ProfileCertificate.centerB : ℝ)+w.val.re : ℝ) : ℂ)) m t‖ ≤
    ‖radialFreeSlowValue (-Complex.I*(((ProfileCertificate.centerB : ℝ)+w.val.re : ℝ) : ℂ)) m s‖
  rw [radialFreeSlowValue_norm,radialFreeSlowValue_norm]
  apply mul_le_mul_of_nonneg_left
  · apply radialFreeRaw_norm_antitone w
    · change innerBoundaryRadius ≤ Real.exp s
      calc
        innerBoundaryRadius = Real.exp (Real.log innerBoundaryRadius) :=
          (Real.exp_log (by linarith [innerBoundaryRadius_bounds.1])).symm
        _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
    · change innerBoundaryRadius ≤ Real.exp t
      calc
        innerBoundaryRadius = Real.exp (Real.log innerBoundaryRadius) :=
          (Real.exp_log (by linarith [innerBoundaryRadius_bounds.1])).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht
    · exact Real.exp_le_exp.mpr hst
  · exact div_nonneg (norm_nonneg _) (Real.exp_pos _).le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A genuine subunit annulus for the boundary-normalized free exterior. -/

open Set Filter
namespace DefocusingNLS

theorem radialFreeSlow_annulus
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ)) (m : ℂ)
    (hm : m ≠ 0)
    (hsmall : ‖radialFreeSlowValue
      (-Complex.I*(((ProfileCertificate.centerB : ℝ)+w.val.re : ℝ) : ℂ)) m
        (Real.log innerBoundaryRadius)‖ < 1) :
    let q := -Complex.I*(((ProfileCertificate.centerB : ℝ)+w.val.re : ℝ) : ℂ)
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < ‖m‖ ∧ ‖m‖+2*δ < 1 ∧ ρ < 1 ∧
      (∀ t, Real.log innerBoundaryRadius ≤ t →
        ‖(radialFreeSlowJet q m t).1‖+2*δ ≤ ρ) ∧
      ∀ t, Real.log innerBoundaryRadius ≤ t → δ < ‖(radialFreeSlowJet q m t).1‖ := by
  intro q
  let h := ‖radialFreeSlowValue q m (Real.log innerBoundaryRadius)‖
  have h0 : 0 ≤ h := norm_nonneg _
  have h1 : h < 1 := hsmall
  have hmono := radialFreeSlowValue_norm_antitone w m
  have hlim := (radialFreeSlowValue_tendsto q m (by simp [q])).norm
  have hupper (t : ℝ) (ht : Real.log innerBoundaryRadius ≤ t) :
      ‖radialFreeSlowValue q m t‖ ≤ h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hlower (t : ℝ) (ht : Real.log innerBoundaryRadius ≤ t) :
      ‖m‖ ≤ ‖radialFreeSlowValue q m t‖ := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hmono ht (ht.trans hs) hs
  have hmh : ‖m‖ ≤ h := hlower _ le_rfl
  let δ := min (‖m‖/4) ((1-h)/8)
  let ρ := (1+h)/2
  have hm0 : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hd0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hdm : δ ≤ ‖m‖/4 := min_le_left _ _
  have hdh : δ ≤ (1-h)/8 := min_le_right _ _
  refine ⟨δ,ρ,hd0,by linarith,by linarith,by dsimp [ρ] <;> linarith,?_,?_⟩
  · intro t ht
    change ‖radialFreeSlowValue q m t‖+2*δ ≤ ρ
    have hh := hupper t ht
    dsimp [ρ]
    linarith
  · intro t ht
    change δ < ‖radialFreeSlowValue q m t‖
    have hh := hlower t ht
    linarith

theorem radialFreeBoundaryCoefficient_spec
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ))
    (h : ℝ) (hh : 0 < h) :
    let b := (ProfileCertificate.centerB : ℝ)+w.val.re
    radialFreeBoundaryCoefficient b h ≠ 0 ∧
      radialFreeSlowValue (-Complex.I*(b : ℂ)) (radialFreeBoundaryCoefficient b h)
        (Real.log innerBoundaryRadius)=(h : ℂ) := by
  intro b
  let Z := (ProfileCertificate.centerZ : ℝ)+w.val.im
  have hz := (ProfileCertificate.disk_coordinates w).2
  have hZ : |Z-(ProfileCertificate.centerZ : ℝ)| ≤ (1/100000000 : ℝ) := by
    simpa [Z,ProfileCertificate.radius] using hz
  obtain ⟨hR,_,hshell⟩ := radial_boundary_shell_geometry Z hZ
  have hZ0 : 0 < Z := by
    have hb := (abs_le.mp hz).1
    dsimp [Z]
    norm_num [ProfileCertificate.centerZ,ProfileCertificate.radius] at hb ⊢
    linarith
  have hR2 : Z ≤ innerBoundaryRadius^2/4 := by
    have he := freeProfileRadius_sq hZ0.le
    dsimp [freeProfileRadius] at he
    nlinarith [hshell.1]
  have he : radialFreeSlowArgument (Real.log innerBoundaryRadius)=
      -Complex.I*((innerBoundaryRadius^2/4 : ℝ) : ℂ) := by
    dsimp [radialFreeSlowArgument]
    rw [show (2 : ℝ)*Real.log innerBoundaryRadius=
      Real.log innerBoundaryRadius+Real.log innerBoundaryRadius by ring,
      Real.exp_add,Real.exp_log (by linarith [innerBoundaryRadius_bounds.1])]
    congr 2
    ring
  have hN : normalizedSlowSolution (-Complex.I*(b : ℂ)) 6
      (radialFreeSlowArgument (Real.log innerBoundaryRadius)) ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (radialFreeSlowArgument_ne_zero _))
    · rw [he]
      exact (ProfileCertificate.disk_free_exterior w _ hR2).1
  refine ⟨div_ne_zero (Complex.ofReal_ne_zero.mpr hh.ne') hN,?_⟩
  exact div_mul_cancel₀ (h : ℂ) hN

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalNormalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Boundary normalization for the physical profile, including its radial phase. -/

open Set Filter
namespace DefocusingNLS

theorem radialFreePhysicalBoundaryCoefficient_spec
    (w : Metric.closedBall (0 : ℂ) (ProfileCertificate.radius : ℝ))
    (h : ℝ) (hh : 0 < h) :
    let b := (ProfileCertificate.centerB : ℝ)+w.val.re
    let m := radialFreePhysicalBoundaryCoefficient b h
    m ≠ 0 ∧
      Complex.exp (2*Complex.I*(b : ℂ)*(Real.log innerBoundaryRadius : ℂ))*
        radialFreeSlowValue (-Complex.I*(b : ℂ)) m (Real.log innerBoundaryRadius)=(h : ℂ) ∧
      ‖radialFreeSlowValue (-Complex.I*(b : ℂ)) m (Real.log innerBoundaryRadius)‖=h := by
  intro b m
  obtain ⟨hne,hvalue⟩ := radialFreeBoundaryCoefficient_spec w h hh
  have hexp : Complex.exp (2*Complex.I*(b : ℂ)*(Real.log innerBoundaryRadius : ℂ))*
      Complex.exp (-(2*Complex.I*(b : ℂ)*(Real.log innerBoundaryRadius : ℂ)))=1 := by
    rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  have hnorm : ‖Complex.exp (-(2*Complex.I*(b : ℂ)*(Real.log innerBoundaryRadius : ℂ)))‖=1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) hne,?_,?_⟩
  · change Complex.exp _*radialFreeSlowValue _ (Complex.exp _*radialFreeBoundaryCoefficient b h) _=_
    rw [radialFreeSlowValue_mul,← mul_assoc,hexp,one_mul]
    exact hvalue
  · change ‖radialFreeSlowValue _ (Complex.exp _*radialFreeBoundaryCoefficient b h) _‖=h
    rw [radialFreeSlowValue_mul,norm_mul,hnorm,hvalue,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hh]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialBoundaryCoefficientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous physical normalization of the outgoing H solution. -/

namespace DefocusingNLS

theorem continuous_radialFreePhysical_unitCoefficient :
    Continuous (fun w : RadialShootingDisk =>
      radialFreePhysicalBoundaryCoefficient (radialShootingB w) 1) := by
  have hq : Continuous (fun w : RadialShootingDisk => -Complex.I*(radialShootingB w : ℂ)) := by
    unfold radialShootingB
    fun_prop
  have hH : Continuous (fun w : RadialShootingDisk =>
      normalizedSlowSolution (-Complex.I*(radialShootingB w : ℂ)) 6
        (radialFreeSlowArgument (Real.log innerBoundaryRadius))) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (continuousAt_normalizedSlowSolution_parameter _ 6 _ (by simp)
      (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_ne_zero _)).comp
        (f := fun w : RadialShootingDisk => -Complex.I*(radialShootingB w : ℂ))
        (x := w) hq.continuousAt
  have hn (w : RadialShootingDisk) :
      normalizedSlowSolution (-Complex.I*(radialShootingB w : ℂ)) 6
        (radialFreeSlowArgument (Real.log innerBoundaryRadius)) ≠ 0 := by
    intro he
    have hh := (radialFreePhysicalBoundaryCoefficient_spec w 1 (by norm_num)).2.1
    change Complex.exp _*radialFreeSlowValue (-Complex.I*(radialShootingB w : ℂ))
      (radialFreePhysicalBoundaryCoefficient (radialShootingB w) 1) _=(1 : ℂ) at hh
    simp only [radialFreeSlowValue,he,mul_zero] at hh
    exact zero_ne_one hh
  unfold radialFreePhysicalBoundaryCoefficient radialFreeBoundaryCoefficient
  exact (show Continuous (fun w : RadialShootingDisk =>
      Complex.exp (-(2*Complex.I*(radialShootingB w : ℂ)*(Real.log innerBoundaryRadius : ℂ)))) by
        unfold radialShootingB
        fun_prop).mul (continuous_const.div hH hn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorShootingData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact shooting data for simultaneous complex value and slope matching. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem continuous_radialShootingM : Continuous radialShootingM :=
  continuous_radialShootingValue.mul
    (continuous_radialFreePhysical_unitCoefficient.comp continuous_profileMatchingParameter)

theorem radialShootingM_ne_zero (z : ProfileMatchingBall) : radialShootingM z ≠ 0 :=
  mul_ne_zero (norm_pos_iff.mp (radialShootingValue_norm z).1)
    (radialFreePhysicalBoundaryCoefficient_spec (profileMatchingParameter z) 1 (by norm_num)).1

theorem radialShooting_free_value (z : ProfileMatchingBall) :
    Complex.exp (2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)*
      (Real.log innerBoundaryRadius : ℂ))*
      radialFreeSlowValue (radialShootingQ z) (radialShootingM z)
        (Real.log innerBoundaryRadius)=radialShootingValue z := by
  have hh := (radialFreePhysicalBoundaryCoefficient_spec (profileMatchingParameter z) 1
    (by norm_num)).2.1
  change Complex.exp (2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)*
    (Real.log innerBoundaryRadius : ℂ))*radialFreeSlowValue (radialShootingQ z)
    (radialFreePhysicalBoundaryCoefficient (radialShootingB (profileMatchingParameter z)) 1) _=
      (1 : ℂ) at hh
  unfold radialShootingM
  rw [radialFreeSlowValue_mul]
  calc
    _ = radialShootingValue z*(Complex.exp _*radialFreeSlowValue (radialShootingQ z)
      (radialFreePhysicalBoundaryCoefficient (radialShootingB (profileMatchingParameter z)) 1)
      (Real.log innerBoundaryRadius)) := by ring
    _ = _ := by rw [hh,mul_one]

theorem radialShooting_free_annulus (z : ProfileMatchingBall) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < ‖radialShootingM z‖ ∧ ‖radialShootingM z‖+2*δ < 1 ∧ ρ < 1 ∧
      (∀ t, Real.log innerBoundaryRadius ≤ t →
        ‖(radialFreeSlowJet (radialShootingQ z) (radialShootingM z) t).1‖+2*δ ≤ ρ) ∧
      ∀ t, Real.log innerBoundaryRadius ≤ t →
        δ < ‖(radialFreeSlowJet (radialShootingQ z) (radialShootingM z) t).1‖ := by
  apply radialFreeSlow_annulus (profileMatchingParameter z) (radialShootingM z)
    (radialShootingM_ne_zero z)
  have he := congrArg norm (radialShooting_free_value z)
  have hn : ‖Complex.exp (2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ)*
      (Real.log innerBoundaryRadius : ℂ))‖=1 := by
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rw [norm_mul,hn,one_mul] at he
  change ‖radialFreeSlowValue (radialShootingQ z) (radialShootingM z)
    (Real.log innerBoundaryRadius)‖ < 1
  rw [he]
  exact (radialShootingValue_norm z).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Completed radial derivative contractions in the exact radial measure -/

open MeasureTheory Set

namespace DefocusingNLS

/-- The contraction is formed after completing each Cartesian derivative.
Its angular coefficients are r^11-weighted L² functions. -/
noncomputable def homogeneousRadialAngularDerivative (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (u : HomogeneousY a N)
    (r : PhysicalPositiveRadius) : ℂ :=
  ∑ j : Fin N → Fin 12, ∫ ω, inner ℂ
    ((radialTensorCoefficient N j ω : ℂ) * h ω)
    (homogeneousPolarDerivative a N ha ha1 hk j u (ω, r)) ∂physicalSphereMeasure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicTransport
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Angular averaging of radial transport and multiplication

These identities use the actual physical realization. They complement the
radial Laplacian identity with the other terms of the linearized generator.
-/

open MeasureTheory Set Filter
open scoped ContDiff SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_harmonic_smul (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (Y : E → ℂ)
    (c : ℂ) (r : ℝ) :
    harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk (c • u) x) r =
      c * harmonicAngularCoefficient Y (fun x => homogeneousPhysicalCLM a k ha ha1 hk u x) r := by
  rw [harmonicAngularCoefficient, harmonicAngularCoefficient, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [map_smul, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousHarmonicFunctional
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear harmonic observations and their separating property -/

open Set MeasureTheory

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousHarmonicMoment (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Y : E → ℂ) (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1)) (r : ℝ) :
    HomogeneousY a k →ₗ[ℂ] ℂ where
  toFun u := harmonicAngularCoefficient Y (homogeneousPhysicalCLM a k ha ha1 hk u) r
  map_add' u v := by
    change (∫ z : PhysicalUnitSphere, Y z.1 *
      (homogeneousPhysicalCLM a k ha ha1 hk (u + v)) (r • z.1) ∂physicalSphereMeasure) = _
    simp only [map_add, ZeroAtInftyContinuousMap.add_apply, mul_add]
    exact integral_add
      (integrable_harmonicSphere_product Y _ hY
        (homogeneousPhysicalCLM a k ha ha1 hk u).continuous r)
      (integrable_harmonicSphere_product Y _ hY
        (homogeneousPhysicalCLM a k ha ha1 hk v).continuous r)
  map_smul' c u := homogeneous_harmonic_smul a k ha ha1 hk u Y c r

noncomputable def homogeneousPairHarmonicMoment (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Y : E → ℂ) (hY : Continuous (fun z : PhysicalUnitSphere => Y z.1))
    (first : Bool) (r : ℝ) : (HomogeneousY a k × HomogeneousY a k) →ₗ[ℂ] ℂ :=
  (homogeneousHarmonicMoment a k ha ha1 hk Y hY r).comp
    (if first then LinearMap.fst ℂ _ _ else LinearMap.snd ℂ _ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact low-order part of the actual linearized potential

The two coefficients of the odd-power derivative are actual vectors in Y.
Their physical formulas identify the algebraic decomposition, so the
low-order compactness theorem applies directly to the Schrödinger potential.
-/

open Filter Topology
open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

noncomputable def homogeneousLinearizedFirstCoefficient (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k) :
    HomogeneousY a k :=
  (-Complex.I * ((m + 2 : ℕ) : ℂ)) •
    homogeneousYProduct a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m q)
      (homogeneousConjugation a k ha ha1 hk q)

noncomputable def homogeneousLinearizedSecondCoefficient (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k) :
    HomogeneousY a k :=
  (-Complex.I * ((m + 1 : ℕ) : ℂ)) •
    homogeneousYProduct a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m q) q

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact top-order error for the actual odd-power linearization

The first two terms in the displayed identity are exactly the pointwise
principal coefficients acting on the ordered derivative. The remaining
real-linear map vanishes strongly on every bounded weakly null sequence.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure E)

noncomputable def homogeneousLinearizedTopCommutator (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) :
    HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] H :=
  ((homogeneousTopCommutator a (N + 1) ha ha1 hk j
    (homogeneousLinearizedFirstCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q)).restrictScalars ℝ) +
  ((homogeneousTopCommutator a (N + 1) ha ha1 hk j
    (homogeneousLinearizedSecondCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q)).restrictScalars ℝ).comp
      (homogeneousConjugation a ((N + 1 : ℕ) : ℝ) ha ha1 hk)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPolynomialMoment
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial linearity of a fixed-radius homogeneous observation -/

open MeasureTheory

namespace DefocusingNLS

noncomputable def homogeneousPairSphereFunction (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (first : Bool) (r : ℝ) (u : HomogeneousY a k × HomogeneousY a k) :
    C(PhysicalUnitSphere, ℂ) :=
  ⟨fun z => homogeneousPhysicalCLM a k ha ha1 hk (if first then u.1 else u.2) (r • z.1),
    (homogeneousPhysicalCLM a k ha ha1 hk (if first then u.1 else u.2)).continuous.comp
      (by fun_prop)⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRadialTestPairing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded radial test functionals on the actual homogeneous completion

Tensor-product tests turn the completed Cartesian derivatives into bounded
functionals. Their exact radial integral formula is the bridge used when
passing radial integration by parts through the Schwartz completion.
-/

open MeasureTheory

namespace DefocusingNLS

/-- Each separated angular/radial test acts boundedly on an ordered derivative. -/
noncomputable def homogeneousRadialTestComponent (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (h : PhysicalUnitSphere → ℂ) (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure) :
    HomogeneousY a N →L[ℂ] ℂ :=
  (innerSL ℂ (polarProductTest (fun ω => (radialTensorCoefficient N j ω : ℂ) * h ω)
    ψ (memLp_radialTensor_test N j h hh) hψ)).comp
    (homogeneousPolarDerivative a N ha ha1 hk j)

/-- The finite contracted test remains bounded on the full completion. -/
noncomputable def homogeneousRadialTest (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (h : PhysicalUnitSphere → ℂ) (ψ : PhysicalPositiveRadius → ℂ)
    (hh : MemLp h 2 physicalSphereMeasure) (hψ : MemLp ψ 2 physicalRadiusMeasure) :
    HomogeneousY a N →L[ℂ] ℂ :=
  ∑ j : Fin N → Fin 12, homogeneousRadialTestComponent a N ha ha1 hk j h ψ hh hψ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevSymmetryFlow
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial and phase covariance of the maximal physical flow -/

open Set

namespace DefocusingNLS

noncomputable def mapInteractionPatch (k : ℝ) (hk : 6 < k) (m : ℕ)
    (L : FourierL2 →L[ℝ] FourierL2)
    (hL : ∀ t f, schrodingerInteractionField k hk m t (L f) =
      L (schrodingerInteractionField k hk m t f))
    {f : FourierL2} (P : SobolevInteractionPatch k hk m f) :
    SobolevInteractionPatch k hk m (L f) where
  left := P.left
  right := P.right
  left_neg := P.left_neg
  right_pos := P.right_pos
  curve := fun t => L (P.curve t)
  initial := by rw [P.initial]
  solves t ht := by
    rw [hL]
    exact L.hasFDerivAt.comp_hasDerivAt t (P.solves t ht)

@[simp] theorem sobolevPhase_inv_apply (c : Circle) (f : FourierL2) :
    sobolevPhase c⁻¹ (sobolevPhase c f) = f := by
  simp only [sobolevPhase_apply, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    one_smul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual cutoff residual as a moving-scale forcing history -/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def sampledCutoffResidualHistory (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : ℝ → FourierL2 :=
  fun t => sampledCutoffResidualPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ
    (projIcc 0 T hT t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffForcingHistory
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous histories for the actual approximate nonlinear solution -/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def sampledCutoffProfileHistory (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : ℝ → FourierL2 :=
  fun t => sampledCutoffProfilePath a k L T ha ha1 hk hL χ hχ Q hQ (projIcc 0 T hT t)

noncomputable def sampledCutoffNonlinearPath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (m : ℕ) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := expandingOddPower a k (expandingRadiusCurve L T hL t).1
    ha ha1 hk (expandingRadiusCurve L T hL t).2 m
      (sampledCutoffProfilePath a k L T ha ha1 hk hL χ hχ Q hQ t)
  continuous_toFun := (continuous_expandingOddPower_scale a k ha ha1 hk m).comp
    ((expandingRadiusCurve L T hL).continuous.prodMk
      (sampledCutoffProfilePath a k L T ha ha1 hk hL χ hχ Q hQ).continuous)

noncomputable def sampledCutoffForcingPath (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : C(Icc (0 : ℝ) T, FourierL2) :=
  (-Complex.I) • sampledCutoffNonlinearPath a k L T ha ha1 hk hL
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ m +
    (-Complex.I) • sampledCutoffResidualPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ

noncomputable def sampledCutoffForcingHistory (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : ℝ → FourierL2 :=
  fun t => sampledCutoffForcingPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ
    (projIcc 0 T hT t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FixedCutoffProfileDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong differentiation of the cutoff profile in a fixed torus norm -/

open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable def fixedCutoffProfile (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (M : Radius)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (R : ℝ) : FourierL2 :=
  expandingScaleTransfer a k 1 M.1 ha hk le_rfl M.2
    (physicalSchwartzTorusSamplingCLM a k 1 ha1 hk le_rfl
      (compactDilationFamily χ hχ Q hQ R))

attribute [local irreducible] fixedCutoffProfile expandingScaleTransfer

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

theorem radialMatchedCartesian_symbol_tail (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (k : ℕ) :
    ∃ D R : ℝ, 0 ≤ D ∧ 0 < R ∧ ∀ y : E, R ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(k : ℝ)) := by
  let ν := radialShootingNu (n+radialInnerShootingThreshold) z
  let Z := radialExteriorCanonical ν (n+radialInnerShootingThreshold)
    (radialShootingM z) (Real.log innerBoundaryRadius)
  let H := fun t : ℝ => Complex.exp (ν*(t : ℂ))*(Z t).1
  have hH : ContDiffOn ℝ ∞ H (Ioi (Real.log innerBoundaryRadius)) :=
    (radial_complexExp_contDiff ν).contDiffOn.mul
      (radialExteriorODE_position_contDiffOn ν _ Z _
        (fun t ht => ((radialExteriorCanonical_spec hX).2.2 t ht.le).2))
  obtain ⟨D,R,hD,hR,hb⟩ := radial_log_composition_symbol H
    (Real.log innerBoundaryRadius) ν.re hH
    (radialExteriorCanonical_logarithmic_symbol ν (radialShootingM z) _ _ hX
      (radialShootingM_ne_zero z)) k
  refine ⟨D,max R (innerBoundaryRadius+1),hD,lt_of_lt_of_le hR (le_max_left _ _),?_⟩
  intro y hy
  have hyr : innerBoundaryRadius < ‖y‖ :=
    lt_of_lt_of_le (by linarith : innerBoundaryRadius < innerBoundaryRadius+1)
      ((le_max_right _ _).trans hy)
  have he : radialMatchedCartesian n z =ᶠ[nhds y]
      (fun x : E => H (Real.log ‖x‖)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hyr)] with x hx
    simp only [radialMatchedCartesian,radialMatchedProfile,ite_eq_right (not_le.mpr hx),
      radialShootingExteriorProfile,radialPhysicalExterior,H,Z,ν]
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  have hν : ν.re = -2*radialShootingA n := by
    dsimp only [ν]
    rw [radialShootingNu_physical]
    simp
  simpa only [hν] using hb y ((le_max_left _ _).trans hy)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_SampledPhysicalFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.physicalModulationParameterEquiv_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sampling the actual smooth physical frame and its finite coordinates -/

open Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

noncomputable def physicalFrameCutoff (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (F : Params →L[ℝ] HomogeneousY a k)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (L : Radius) : Params →ₗ[ℝ] 𝓢(E, ℂ) where
  toFun p := cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ
    (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) (hF p)
  map_add' p q := by
    ext y
    simp only [cutoffProfileSchwartz_apply, map_add, add_apply,
      ZeroAtInftyContinuousMap.add_apply, mul_add]
  map_smul' c p := by
    ext y
    simp only [cutoffProfileSchwartz_apply, map_smul, RingHom.id_apply,
      ContinuousLinearMap.map_smul_of_tower, ZeroAtInftyContinuousMap.smul_apply,
      smul_apply, Complex.real_smul]
    ring

noncomputable def sampledPhysicalFrame (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (F : Params →L[ℝ] HomogeneousY a k)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (L : Radius) : Params →L[ℝ] FourierL2 :=
  (((physicalSchwartzTorusSamplingCLM a k L.1 ha1 hk L.2).restrictScalars ℝ).toLinearMap.comp
    (physicalFrameCutoff a k ha ha1 hk χ hχ F hF L)).toContinuousLinearMap

@[simp] theorem sampledPhysicalFrame_apply (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (F : Params →L[ℝ] HomogeneousY a k)
    (hF : ∀ p, ContDiff ℝ ∞ (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y))
    (L : Radius) (p : Params) :
    sampledPhysicalFrame a k ha ha1 hk χ hχ F hF L p =
      physicalSchwartzTorusSamplingCLM a k L.1 ha1 hk L.2
        (cutoffProfileSchwartz L.1 (by linarith [L.2]) χ hχ
          (fun y => homogeneousPhysicalCLM a k ha ha1 hk (F p) y) (hF p)) := rfl

attribute [local irreducible] sampledPhysicalFrame physicalFrameCutoff

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationTaylor
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full modulation error is quadratic up to the inverse-radius cutoff term -/

open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}
local notation "Params" => ProfileSymmetryParameters

noncomputable def modulatedCutoffProfile (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (L : Radius) (p : Params) : FourierL2 :=
  Complex.exp ((a * p.2.2 : ℝ) - (p.1 : ℂ) * Complex.I) •
    sobolevTranslation (euclideanToTorus ((1 / L.1) • p.2.1))
      (fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ (expandingRadius L.1 p.2.2)) -
    fixedCutoffProfile a k ha ha1 hk L χ hχ Q hQ L.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalStartingFunction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The moving-coordinate operator represents the physical initial datum -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] expandingScaleTransfer sobolevToExpanding

noncomputable def physicalReferenceData (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (L : Radius) : FourierL2 :=
  (L.1 ^ (2 * a) : ℝ) • expandingToSobolev a k ha1 hk
    (expandingInverseTransfer a k L.1 ha hk L.2
      (sampledCutoffProfileAtRadius a k ha1 hk χ hχ Q hQ L))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalModulationRadius
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous physical parameters with a positive similarity radius -/

open Metric
open scoped SchwartzMap ContDiff
namespace DefocusingNLS
local notation "Params" => ProfileSymmetryParameters
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] physicalStartingPerturbation physicalStartingOperator
  sobolevTranslation

noncomputable def physicalModulationRadius (R : Radius) (p : Params) : Radius :=
  ⟨max 1 (expandingRadius R.1 (-p.2.2)), le_max_left _ _⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of the actual exterior profile on each fixed annulus. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingExterior_uniform_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (R : ℝ) :
    TendstoUniformlyOn (fun i => radialShootingExteriorProfile (s i) (z i))
      (radialShootingFreeExterior z₀) atTop (Icc innerBoundaryRadius R) := by
  let N := fun i => s i+radialInnerShootingThreshold
  have hN : StrictMono N := fun i j hij => Nat.add_lt_add_right (hs hij) _
  let ν := fun i => radialShootingNu (N i) (z i)
  let ν₀ := -2*radialShootingQ z₀
  have hν : Tendsto ν atTop (𝓝 ν₀) :=
    radialShootingNu_subsequence_tendsto N hN z z₀ hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hq : -1 < (radialShootingQ z₀).re := by simp [radialShootingQ]
  have hH := (radialExteriorCanonical_H_limit_subsequence N hN ν
    (fun i => radialShootingM (z i)) (radialShootingQ z₀) (radialShootingM z₀)
    hq hν (continuous_radialShootingM.continuousAt.tendsto.comp hz) δ ρ
    (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  have hlog : ContinuousOn Real.log (Icc innerBoundaryRadius R) := by
    apply Real.continuousOn_log.mono
    intro r hr
    exact ne_of_gt (lt_of_lt_of_le (by linarith [innerBoundaryRadius_bounds.1]) hr.1)
  have hH' := (uniformContinuous_fst.comp_tendstoUniformlyOn hH).comp Real.log
  have hHann : TendstoUniformlyOn
      (fun i r => (radialExteriorCanonical (ν i) (N i) (radialShootingM (z i))
        (Real.log innerBoundaryRadius) (Real.log r)).1)
      (fun r => (radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀)
        (Real.log r)).1) atTop (Icc innerBoundaryRadius R) := by
    apply hH'.mono
    intro r hr
    exact Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) hr.1
  let : CompactSpace (Icc innerBoundaryRadius R) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E : ℂ → Icc innerBoundaryRadius R → ℂ :=
    fun v r => Complex.exp (v*(Real.log r.val : ℂ))
  have hE : Continuous ↿E := by
    apply Complex.continuous_exp.comp
    exact continuous_fst.mul (Complex.continuous_ofReal.comp
      (hlog.domRestrict.comp continuous_snd))
  have hEu : TendstoUniformly (fun i => E (ν i)) (E ν₀) atTop :=
    fun u hu => hν.eventually ((Continuous.tendstoUniformly E hE ν₀) u hu)
  have hEann : TendstoUniformlyOn (fun i r => Complex.exp (ν i*(Real.log r : ℂ)))
      (fun r => Complex.exp (ν₀*(Real.log r : ℂ))) atTop (Icc innerBoundaryRadius R) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    exact hEu
  have hcJ : Continuous (radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀)) :=
    continuous_iff_continuousAt.mpr (fun t => (radialFreeSlowJet_hasDerivAt _ _ hq t).continuousAt)
  have hcH : ContinuousOn (fun r => (radialFreeSlowJet (radialShootingQ z₀)
      (radialShootingM z₀) (Real.log r)).1) (Icc innerBoundaryRadius R) :=
    hcJ.fst.comp_continuousOn hlog
  have hcE : ContinuousOn (fun r => Complex.exp (ν₀*(Real.log r : ℂ)))
      (Icc innerBoundaryRadius R) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hlog))
  have hp := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (hEann.tendstoLocallyUniformlyOn.mul₀ hHann.tendstoLocallyUniformlyOn hcE hcH)
  convert hp using 1 <;> first | (with_reducible_and_instances rfl) | (ext <;> rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreeDeformation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive deformation of the actual free exterior on the certified parameter disk. -/

open Set Filter
namespace DefocusingNLS

noncomputable def radialFreeVelocity (b r : ℝ) : ℝ :=
  r/2+2*(radialFreeLog b r).im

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

noncomputable instance spectralHarmonicCore_inner (ell : ℕ) (R l : ℝ) :
    InnerProductSpace ℝ (SpectralHarmonicCore ell R l) := Submodule.innerProductSpace _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicPenaltyLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted penalty estimate enforces the same unweighted core constraint. -/

open MeasureTheory InnerProductSpace Filter Topology Set
namespace DefocusingNLS

theorem spectralWeightedPressure_dominates (R : ℝ) (w : SpectralHarmonicWeight R)
    (c : ℝ) (hw : ∀ᵐ r ∂radialPressureMeasure R, c ≤ w.density r)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hpn : ∀ᵐ r ∂radialPressureMeasure R, 0 ≤ p r) (u : SpectralRadialL2 R) :
    c*inner ℝ (spectralPressureOperator R p hpm hpb u) u ≤
      inner ℝ (spectralWeightedPressure R w p hpm hpb u) u := by
  have he : 0 ≤ inner ℝ (spectralWeightedPressure R w p hpm hpb u-
      c • spectralPressureOperator R p hpm hpb u) u := by
    change 0 ≤ ∫ r, inner ℝ ((spectralWeightedPressure R w p hpm hpb u-
      c • spectralPressureOperator R p hpm hpb u : SpectralRadialL2 R) r) (u r)
        ∂radialPressureMeasure R
    apply integral_nonneg_of_ae
    have hwa := spectralL2Weight_ae (radialPressureMeasure R) (fun r => w.density r*p r)
      (w.radial_measurable.mul hpm) w.bound (weightedPressure_bound R w p hpb) u
    filter_upwards [hwa,spectralPressureProduct_ae R p hpm hpb u,
      Lp.coeFn_sub (spectralWeightedPressure R w p hpm hpb u)
        (c • spectralPressureOperator R p hpm hpb u),
      Lp.coeFn_smul c (spectralPressureOperator R p hpm hpb u),hw,hpn]
      with r hwr hpr hsub hsm hlow hp0
    change spectralWeightedPressure R w p hpm hpb u r=(w.density r*p r) • u r at hwr
    change spectralPressureOperator R p hpm hpb u r=p r • u r at hpr
    rw [hsub,Pi.sub_apply,hsm,Pi.smul_apply,hwr,hpr,inner_sub_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    simp only [Pi.zero_apply]
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hlow) hp0) (sq_nonneg ‖u r‖)]
  rw [inner_sub_left,real_inner_smul_left] at he
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compatibility of the radial and angular coordinates after harmonic completion. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicAngularValue_ae (ell : ℕ) (R : ℝ) (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicAngularValue ell R u =ᵐ[spectralAngularMeasure R]
      fun r => (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*spectralHarmonicValue ell R u r := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp ((spectralHarmonicSmooth_dense ell R) u)
  choose f hf using hv
  have ht' : Tendsto (fun n => spectralHarmonicSmoothEmbedding ell R (f n)) atTop (𝓝 u) := by
    simpa only [hf] using ht
  have hV : Tendsto (fun n => spectralRadialSmoothValue R (f n)) atTop
      (𝓝 (spectralHarmonicValue ell R u)) := by
    exact (spectralHarmonicValue ell R).continuous.continuousAt.tendsto.comp ht'
  obtain ⟨φ,hφ,hVa⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hG : Tendsto (fun n => spectralHarmonicAngularValue ell R
      (spectralHarmonicSmoothEmbedding ell R (f (φ n)))) atTop
      (𝓝 (spectralHarmonicAngularValue ell R u)) :=
    ((spectralHarmonicAngularValue ell R).continuous.continuousAt.tendsto.comp ht').comp
      hφ.tendsto_atTop
  obtain ⟨ψ,hψ,hGa⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hVs : ∀ᵐ r ∂radialPressureMeasure R,
      ∀ n, spectralRadialSmoothValue R (f (φ (ψ n))) r=f (φ (ψ n)) r :=
    ae_all_iff.mpr (fun n => spectralRadialSmoothValue_ae R (f (φ (ψ n))))
  have hGs : ∀ᵐ r ∂spectralAngularMeasure R, ∀ n,
      spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R
        (f (φ (ψ n)))) r=(Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*f (φ (ψ n)) r := by
    apply ae_all_iff.mpr
    intro n
    rw [spectralHarmonicAngularValue_smooth]
    filter_upwards [Lp.coeFn_smul (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)
        (spectralSmoothAngularValue R (f (φ (ψ n)))),
      BoundedContinuousFunction.coeFn_toLp 2 (spectralAngularMeasure R) ℂ
        (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ (f (φ (ψ n))))]
      with r hs hv
    rw [hs,Pi.smul_apply]
    change (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*
      spectralSmoothAngularValue R (f (φ (ψ n))) r=_
    change spectralSmoothAngularValue R (f (φ (ψ n))) r=f (φ (ψ n)) r at hv
    rw [hv]
  have hVc := (spectralAngularMeasure_absolutelyContinuous R).ae_le hVa
  have hVsc := (spectralAngularMeasure_absolutelyContinuous R).ae_le hVs
  filter_upwards [hGa,hGs,hVc,hVsc] with r hA hAn hV hVn
  have hVr : Tendsto (fun n => f (φ (ψ n)) r) atTop
      (𝓝 (spectralHarmonicValue ell R u r)) := by
    simpa only [hVn,Function.comp_def] using hV.comp hψ.tendsto_atTop
  have hAr : Tendsto (fun n => (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*f (φ (ψ n)) r)
      atTop (𝓝 (spectralHarmonicAngularValue ell R u r)) := by
    simpa only [hAn] using hA
  exact tendsto_nhds_unique hAr (tendsto_const_nhds.mul hVr)

theorem spectralHarmonicCore_angular_zero (ell : ℕ) (R l : ℝ)
    (u : SpectralHarmonicEnergy ell R)
    (hu : (fun r => spectralHarmonicValue ell R u r) =ᵐ[(radialPressureMeasure R).restrict (Iic l)] 0) :
    (fun r => spectralHarmonicAngularValue ell R u r) =ᵐ[(spectralAngularMeasure R).restrict (Iic l)] 0 := by
  have hv : ∀ᵐ r ∂radialPressureMeasure R, r ≤ l → spectralHarmonicValue ell R u r=0 := by
    simpa only [mem_Iic,Pi.zero_apply] using (ae_restrict_iff' measurableSet_Iic).mp hu
  change ∀ᵐ r ∂(spectralAngularMeasure R).restrict (Iic l), spectralHarmonicAngularValue ell R u r=0
  rw [ae_restrict_iff' measurableSet_Iic]
  filter_upwards [spectralHarmonicAngularValue_ae ell R u,
    (spectralAngularMeasure_absolutelyContinuous R).ae_le hv] with r ha hv hr
  simp only [ha,hv hr,mul_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPressureAway
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Pressure terms tested away from the core are controlled by the exterior coefficient. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralWeightedPressure_symmetric (R : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1) (u v : SpectralRadialL2 R) :
    inner ℝ (spectralWeightedPressure R w p hpm hpb u) v=
      inner ℝ u (spectralWeightedPressure R w p hpm hpb v) := by
  change (∫ r, inner ℝ (spectralWeightedPressure R w p hpm hpb u r) (v r)
    ∂radialPressureMeasure R)=∫ r, inner ℝ (u r) (spectralWeightedPressure R w p hpm hpb v r)
      ∂radialPressureMeasure R
  apply integral_congr_ae
  filter_upwards [spectralL2Weight_ae (radialPressureMeasure R) (fun r => w.density r*p r)
      (w.radial_measurable.mul hpm) w.bound (weightedPressure_bound R w p hpb) u,
    spectralL2Weight_ae (radialPressureMeasure R) (fun r => w.density r*p r)
      (w.radial_measurable.mul hpm) w.bound (weightedPressure_bound R w p hpb) v] with r hu hv
  change spectralWeightedPressure R w p hpm hpb u r=(w.density r*p r) • u r at hu
  change spectralWeightedPressure R w p hpm hpb v r=(w.density r*p r) • v r at hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

theorem spectralWeightedPressure_offCore_norm (R L a η : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hext : ∀ᵐ r ∂radialPressureMeasure R, L < r → ‖a⁻¹*(w.density r*p r)‖ ≤ η)
    (v : SpectralRadialL2 R) (hv : (fun r => v r) =ᵐ[(radialPressureMeasure R).restrict (Iic L)] 0) :
    ‖a⁻¹ • spectralWeightedPressure R w p hpm hpb v‖ ≤ η*‖v‖ := by
  have hcore : ∀ᵐ r ∂radialPressureMeasure R, r ≤ L → v r=0 := by
    simpa only [mem_Iic,Pi.zero_apply] using (ae_restrict_iff' measurableSet_Iic).mp hv
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_smul a⁻¹ (spectralWeightedPressure R w p hpm hpb v),
    spectralL2Weight_ae (radialPressureMeasure R) (fun r => w.density r*p r)
      (w.radial_measurable.mul hpm) w.bound (weightedPressure_bound R w p hpb) v,
    hcore,hext] with r hs hpv hc he
  change spectralWeightedPressure R w p hpm hpb v r=(w.density r*p r) • v r at hpv
  rw [hs,Pi.smul_apply,hpv,smul_smul,norm_smul]
  by_cases hr : r ≤ L
  · simp only [hc hr,norm_zero,mul_zero,le_refl]
  · exact mul_le_mul_of_nonneg_right (he (lt_of_not_ge hr)) (norm_nonneg _)

theorem spectralWeightedPressure_offCore_inner (R L a η : ℝ) (w : SpectralHarmonicWeight R)
    (p : ℝ → ℝ) (hpm : AEStronglyMeasurable p (radialPressureMeasure R))
    (hpb : ∀ᵐ r ∂radialPressureMeasure R, ‖p r‖ ≤ 1)
    (hext : ∀ᵐ r ∂radialPressureMeasure R, L < r → ‖a⁻¹*(w.density r*p r)‖ ≤ η)
    (u v : SpectralRadialL2 R) (hv : (fun r => v r) =ᵐ[(radialPressureMeasure R).restrict (Iic L)] 0) :
    ‖a⁻¹*inner ℝ (spectralWeightedPressure R w p hpm hpb u) v‖ ≤ ‖u‖*(η*‖v‖) := by
  rw [spectralWeightedPressure_symmetric,← real_inner_smul_right]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left
    (spectralWeightedPressure_offCore_norm R L a η w p hpm hpb hext v hv) (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedCoreWeak
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact observations of the weighted constrained inverse converge for weak inputs. -/

open MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralHarmonicObservation_weakSequence (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ℕ → SpectralHarmonicPair ell R) (u₀ : SpectralHarmonicPair ell R)
    (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : SpectralHarmonicPair ell R →L[ℝ] ℝ,
      Tendsto (fun n => L (u n)) atTop (𝓝 (L u₀))) :
    Tendsto (fun n => spectralHarmonicObservation ell R hR (u n)) atTop
      (𝓝 (spectralHarmonicObservation ell R hR u₀)) := by
  exact spectralCompact_weakSequence ((spectralHarmonicObservation ell R hR).restrictScalars ℝ)
    (spectralHarmonicObservation_compact ell R hR) u u₀ M hu hweak

theorem spectralHarmonicFirstValue_weakSequence (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : ℕ → SpectralHarmonicPair ell R) (u₀ : SpectralHarmonicPair ell R)
    (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ L : SpectralHarmonicPair ell R →L[ℝ] ℝ,
      Tendsto (fun n => L (u n)) atTop (𝓝 (L u₀))) :
    Tendsto (fun n => spectralHarmonicFirstValue ell R (u n)) atTop
      (𝓝 (spectralHarmonicFirstValue ell R u₀)) := by
  have hp : Continuous (fun z : SpectralRadialObservationSpace R => z.1.1) :=
    continuous_fst.fst
  exact hp.continuousAt.tendsto.comp
    (spectralHarmonicObservation_weakSequence ell R hR u u₀ M hu hweak)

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

theorem radialMatchedProfile_uniform_limit (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (R : ℝ) :
    TendstoUniformlyOn (fun i => radialMatchedProfile (s i) (z i))
      (radialMatchedFreeProfile z₀) atTop (Icc 0 R) := by
  have hI := (radialShootingInner_complex_C1_limit s hs
    (fun i => profileMatchingParameter (z i)) (profileMatchingParameter z₀)
    (continuous_profileMatchingParameter.continuousAt.tendsto.comp hz)).1
  have hO := radialShootingExterior_uniform_limit s hs z z₀ hz R
  rw [Metric.tendstoUniformlyOn_iff] at hI hO ⊢
  intro ε hε
  filter_upwards [hI ε hε,hO ε hε] with i hi ho r hr
  by_cases h : r ≤ innerBoundaryRadius
  · simpa only [radialMatchedFreeProfile,radialMatchedProfile,ite_eq_left h] using hi r ⟨hr.1,h⟩
  · simpa only [radialMatchedFreeProfile,radialMatchedProfile,ite_eq_right h] using
      ho r ⟨(lt_of_not_ge h).le,hr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicComplexForm
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact complex form recovered by testing the real variational equation with v and i v. -/

namespace DefocusingNLS

noncomputable def spectralHarmonicComplexForm (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicEnergy ell R) : ℂ :=
  let V := (spectralRadialValue R).comp (spectralHarmonicRadialForget ell R)
  let D := (spectralRadialDerivative R).comp (spectralHarmonicRadialForget ell R)
  let G := spectralHarmonicAngularValue ell R
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  inner ℂ (P (V u)) (V v) + inner ℂ (P (D u)) (D v) + inner ℂ (A (G u)) (G v)

noncomputable def spectralHarmonicPairComplexForm (ell : ℕ) (R : ℝ)
    (w : SpectralHarmonicWeight R) (u v : SpectralHarmonicPair ell R) : ℂ :=
  spectralHarmonicComplexForm ell R w u.fst v.fst +
    spectralHarmonicComplexForm ell R w u.snd v.snd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedBlowup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual finite-time blowup data at every sufficiently large odd power

The constructed stable orbits give finite-time blowup with the profile's
self-similar growth rate.
-/

open Filter Topology Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousRealCoreCutoff : 𝓢(E, ℝ) :=
  homogeneousCoreBump.hasCompactSupport.toSchwartzMap homogeneousCoreBump.contDiff

attribute [local irreducible] homogeneousStableCoordinates diagonalRealCoordinates


end DefocusingNLS

end OAI
end


