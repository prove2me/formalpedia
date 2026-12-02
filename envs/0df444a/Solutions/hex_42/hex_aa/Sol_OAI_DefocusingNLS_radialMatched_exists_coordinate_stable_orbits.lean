-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:46:15.55941+00:00
-- url     : https://prove2.me/submissions/e23ee473-364c-427f-8f4a-cffd4a5bb348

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
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_8a.hex_e7.Thm_OAI_DefocusingNLS_continuousDiagonalCoordinateOrbits_of_linear
import Theorems.hex_24.hex_f8.Thm_OAI_DefocusingNLS_cutoffProfile_continuous_coordinate_steps
import Theorems.hex_24.hex_b8.Thm_OAI_DefocusingNLS_radialMatched_contour_symmetry_dimensions
import Theorems.hex_bd.hex_53.Thm_OAI_DefocusingNLS_radialMatched_exists_stable_transfer_with_contour

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-derivative loss for the free Schrödinger evolution

In the common weighted-ℓ² model, the inclusion from `H^k` to `H^(k-2)`
multiplies by `(1+|n|²)⁻¹`. The time derivative is the bounded multiplier
`-i |n|²/(1+|n|²)`. Finite Fourier sums give the derivative of the full
flow by uniform convergence of their derivatives.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- The scalar phase has the exact Schrödinger derivative. -/
theorem hasDerivAt_schrodingerMultiplier_mul (n : frequencyLattice) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => schrodingerMultiplier s n * c)
      (schrodingerMultiplier t n * (-Complex.I * ((‖n‖ ^ 2 : ℝ) : ℂ) * c)) t := by
  have h := (((((hasDerivAt_id (t : ℂ)).mul_const ((‖n‖ ^ 2 : ℝ) : ℂ)).const_mul
    (-Complex.I)).cexp).mul_const c).comp_ofReal
  simpa [schrodingerMultiplier, mul_assoc] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

theorem frequencyCoordinates_add (m n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (m + n) j = frequencyCoordinates m j + frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_frequency_add (m n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (m + n) x = torusCharacter m x * torusCharacter n x := by
  change (∏ j, fourier (frequencyCoordinates (m + n) j) (x j)) = _
  simp only [frequencyCoordinates_add, fourier_add]
  exact Finset.prod_mul_distrib

/-- Collect an absolutely convergent double series by the sum of its frequencies. -/
theorem tsum_frequency_convolution (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    (∑' n, a n) * (∑' n, b n) = ∑' n, ∑' m, a m * b (n - m) := by
  let D : frequencyLattice × frequencyLattice → ℂ := fun p => a p.1 * b p.2
  let C : frequencyLattice × frequencyLattice → ℂ := fun p => a p.2 * b (p.1 - p.2)
  have heq : D = C ∘ frequencySumEquiv := by
    funext p
    change a p.1 * b p.2 = a p.1 * b (p.1 + p.2 - p.1)
    rw [add_sub_cancel_left]
  have hD : Summable D := summable_mul_of_summable_norm ha hb
  have hC : Summable C := frequencySumEquiv.summable_iff.mp (heq ▸ hD)
  calc
    _ = ∑' p, D p := tsum_mul_tsum_of_summable_norm ha hb
    _ = ∑' p, C p := by rw [heq]; exact frequencySumEquiv.tsum_eq C
    _ = ∑' n, ∑' m, C (n,m) := hC.tsum_prod

/-- The absolutely convergent Fourier Cauchy product on the actual torus. -/
theorem tsum_fourier_product (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (x : SchrodingerTorus) :
    (∑' n, a n * torusCharacter n x) * (∑' n, b n * torusCharacter n x) =
      ∑' n, (∑' m, a m * b (n - m)) * torusCharacter n x := by
  have ha' : Summable (fun n => ‖a n * torusCharacter n x‖) := by simpa using ha
  have hb' : Summable (fun n => ‖b n * torusCharacter n x‖) := by simpa using hb
  rw [tsum_frequency_convolution _ _ ha' hb']
  apply tsum_congr
  intro n
  rw [← tsum_mul_right]
  apply tsum_congr
  intro m
  have hchar : torusCharacter m x * torusCharacter (n - m) x = torusCharacter n x := by
    rw [← torusCharacter_frequency_add, add_sub_cancel]
  calc
    _ = (a m * b (n - m)) * (torusCharacter m x * torusCharacter (n - m) x) := by ring
    _ = _ := by rw [hchar]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation in the Fourier Sobolev model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

theorem frequencyCoordinates_neg (n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (-n) j = -frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_neg, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_neg (n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (-n) x = conj (torusCharacter n x) := by
  change (∏ j, fourier (frequencyCoordinates (-n) j) (x j)) =
    conj (∏ j, fourier (frequencyCoordinates n j) (x j))
  simp only [frequencyCoordinates_neg, fourier_neg, map_prod]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCZero
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

/-- The inverse Fourier normalization recovers every Schwartz function exactly. -/
theorem inverseRadianFourier_kernel (χ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier (radianFourierKernel χ) y = χ y := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : (𝓕 (𝓕 χ : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) (-y) = χ y := by
    have h := congrArg (fun ψ : 𝓢(E, ℂ) => ψ y)
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) χ)
    exact h
  change (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
    radianFourierIntegral (fun ξ => (𝓕 χ) ((2 * Real.pi)⁻¹ • ξ)) (-y) = χ y
  rw [radianFourier_dilation (2 * Real.pi) hp, radianFourierIntegral_eq_fourier]
  simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hi' : (𝓕 ((𝓕 χ : 𝓢(E, ℂ)) : E → ℂ)) (-y) = χ y := hi
  rw [hi']
  change ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (12 : ℕ) : ℝ) : ℂ) * χ y) = χ y
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 12 hp.ne'),
    Complex.ofReal_one, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

/-- The physical map agrees with the original Schwartz function on the dense domain. -/
theorem homogeneousPhysicalCLM_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousSchwartzEmbedding a k ha ha1 hk χ) y =
      χ y := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have he : (homogeneousSchwartzEmbedding a k ha ha1 hk χ : E → ℂ) =ᵐ[volume]
      radianFourierKernel χ := by
    rw [homogeneousSchwartzEmbedding_apply]
    exact (SchwartzMap.coeFn_toLp _ _ _).filter_mono
      (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  change inverseRadianFourier (homogeneousSchwartzEmbedding a k ha ha1 hk χ) y = χ y
  rw [inverseRadianFourier_congr_ae he, inverseRadianFourier_kernel]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneousSchrodingerPhase_temperate (t : ℝ) :
    (homogeneousSchrodingerPhase t).HasTemperateGrowth :=
  Function.HasTemperateGrowth.comp (g := fun t : ℝ => Complex.exp (t * Complex.I)) OAI.hasTemperateGrowth_exp_mul_I
    ((Function.HasTemperateGrowth.const (-t)).mul (Function.hasTemperateGrowth_norm_sq E))

theorem homogeneousSchrodingerOperator_Schwartz (a k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    homogeneousSchrodingerOperator a k t (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk
        (SchwartzMap.smulLeftCLM ℂ (homogeneousSchrodingerPhase t) ψ) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  apply Lp.ext
  filter_upwards [homogeneousSchrodingerVector_ae a k t
    (homogeneousFrequencyEmbedding a k ha ha1 hk ψ),
    SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k),
    SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ (homogeneousSchrodingerPhase t) ψ)
      2 (homogeneousFourierMeasure a k)] with ξ hf hψ hS
  change homogeneousSchrodingerVector a k t
    (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) ξ = _
  rw [hf]
  change homogeneousSchrodingerPhase t ξ * ψ.toLp 2 (homogeneousFourierMeasure a k) ξ =
    (SchwartzMap.smulLeftCLM ℂ (homogeneousSchrodingerPhase t) ψ).toLp
      2 (homogeneousFourierMeasure a k) ξ
  rw [hψ, hS]
  exact (SchwartzMap.smulLeftCLM_apply_apply (homogeneousSchrodingerPhase_temperate t) ψ ξ).symm

/-- The physical representative of the usual free Schrödinger evolution. -/
theorem homogeneousSchrodingerOperator_physical (a k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousSchrodingerOperator a k t f) y =
      inverseRadianFourier (fun ξ => homogeneousSchrodingerPhase t ξ * f ξ) y := by
  have he := (homogeneousSchrodingerVector_ae a k t f).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  exact congrFun (inverseRadianFourier_congr_ae he) y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreePhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem inverseRadianFourier_dilation (R : ℝ) (hR : 0 < R) (f : E → ℂ) (y : E) :
    inverseRadianFourier (fun ξ => f (R • ξ)) y =
      (((R⁻¹) ^ (12 : ℕ) : ℝ) : ℂ) * inverseRadianFourier f (R⁻¹ • y) := by
  have h := radianFourier_dilation R⁻¹ (inv_pos.mpr hR) f (-y)
  simp only [inv_inv, smul_neg] at h
  change radianFourierIntegral (fun ξ => f (R • ξ)) (-y) =
    (((R⁻¹) ^ (12 : ℕ) : ℝ) : ℂ) * radianFourierIntegral f (-(R⁻¹ • y)) at h
  unfold inverseRadianFourier
  rw [h]
  ring_nf

theorem homogeneousFreePhase_scaled (s : ℝ) (ξ : E) :
    homogeneousFreePhase s ξ =
      homogeneousSchrodingerPhase (1 - Real.exp (-s)) (Real.exp (s / 2) • ξ) := by
  unfold homogeneousFreePhase homogeneousSchrodingerPhase
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
    ← Real.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (s / 2) = s by ring_nf]
  have he : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
  have hreal : -(Real.exp s - 1) * ‖ξ‖ ^ 2 =
      -(1 - Real.exp (-s)) * (Real.exp s * ‖ξ‖ ^ 2) := by nlinarith
  exact congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) hreal

theorem homogeneousFreeAmplitude_dilation (a b s : ℝ) :
    homogeneousFreeAmplitude a b s *
      (((Real.exp (s / 2))⁻¹ ^ (12 : ℕ) : ℝ) : ℂ) =
        homogeneousPhysicalAmplitude a b s := by
  have he : ((Real.exp (s / 2))⁻¹) ^ (12 : ℕ) = Real.exp (-6 * s) := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    norm_num
    ring_nf
  rw [he, homogeneousFreeAmplitude, homogeneousPhysicalAmplitude, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

theorem inverseRadianFourier_homogeneousFree (a b s : ℝ) (ψ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier (homogeneousFreeFourier a b s ψ) y =
      homogeneousPhysicalAmplitude a b s *
        inverseRadianFourier
          (fun ξ => homogeneousSchrodingerPhase (1 - Real.exp (-s)) ξ * ψ ξ)
          (Real.exp (-s / 2) • y) := by
  have hf : (homogeneousFreeFourier a b s ψ : E → ℂ) =
      homogeneousFreeAmplitude a b s •
        (fun ξ => homogeneousSchrodingerPhase (1 - Real.exp (-s))
          (Real.exp (s / 2) • ξ) * ψ (Real.exp (s / 2) • ξ)) := by
    funext ξ
    rw [homogeneousFreeFourier_apply, homogeneousFreePhase_scaled]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring_nf
  rw [hf, inverseRadianFourier_smul]
  change homogeneousFreeAmplitude a b s * inverseRadianFourier
    (fun ξ => homogeneousSchrodingerPhase (1 - Real.exp (-s))
      (Real.exp (s / 2) • ξ) * ψ (Real.exp (s / 2) • ξ)) y = _
  rw [inverseRadianFourier_dilation _ (Real.exp_pos _)
    (fun ξ => homogeneousSchrodingerPhase (1 - Real.exp (-s)) ξ * ψ ξ) y]
  rw [← mul_assoc, homogeneousFreeAmplitude_dilation]
  congr 2
  rw [← Real.exp_neg]
  congr 1
  ring_nf

/-- Formula (lin:free-flow) on every element of the actual homogeneous completion. -/
theorem homogeneousFreeOperator_physical (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f) y =
      homogeneousPhysicalAmplitude a b s *
        homogeneousPhysicalCLM a k ha ha1 hk
          (homogeneousSchrodingerOperator a k (1 - Real.exp (-s)) f)
          (Real.exp (-s / 2) • y) := by
  have hev (z : E) : Continuous (fun g : C₀(E, ℂ) => g z) :=
    (BoundedContinuousFunction.evalCLM ℂ z).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hleft : Continuous (fun f : HomogeneousY a k =>
      homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f) y) :=
    ((hev y).comp
      (homogeneousPhysicalCLM a k ha ha1 hk).continuous).comp
        (homogeneousFreeOperator a b k s ha ha1 hk).continuous
  have hright : Continuous (fun f : HomogeneousY a k =>
      homogeneousPhysicalAmplitude a b s * homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousSchrodingerOperator a k (1 - Real.exp (-s)) f)
        (Real.exp (-s / 2) • y)) := by
    exact continuous_const.mul
      (((hev (Real.exp (-s / 2) • y)).comp
        (homogeneousPhysicalCLM a k ha ha1 hk).continuous).comp
          (homogeneousSchrodingerOperator a k (1 - Real.exp (-s))).continuous)
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer hleft hright (by
    funext ψ
    simp only [Function.comp_apply, homogeneousFreeOperator_on_Schwartz,
      homogeneousSchrodingerOperator_Schwartz, homogeneousPhysicalCLM_rawSchwartz]
    rw [inverseRadianFourier_homogeneousFree]
    congr 2
    ext ξ
    exact (SchwartzMap.smulLeftCLM_apply_apply
      (homogeneousSchrodingerPhase_temperate (1 - Real.exp (-s))) ψ ξ).symm)
  exact congrFun he f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

theorem homogeneousFourierDilation_energy (a R s : ℝ) (hR : 0 < R) (ψ : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy s (homogeneousFourierDilation a R hR ψ) =
      R ^ (12 - 4 * a - 2 * s) * homogeneousFrequencyEnergy s ψ := by
  have he : (homogeneousFourierDilation a R hR ψ : E → ℂ) =
      fun ξ => ((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ) := by
    funext ξ
    exact homogeneousFourierDilation_apply a R hR ψ ξ
  rw [he]
  have hn (ξ : E) : ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2 =
      (R ^ (12 - 2 * a)) ^ 2 * ‖ψ (R • ξ)‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow]
  have hi (ξ : E) :
      ‖ξ‖ ^ (2 * s) * ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2 =
        (R ^ (12 - 2 * a)) ^ 2 * (‖ξ‖ ^ (2 * s) * ‖ψ (R • ξ)‖ ^ 2) := by
    rw [hn]
    ring
  change (∫ ξ, ‖ξ‖ ^ (2 * s) * ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2) = _
  simp_rw [hi]
  rw [integral_const_mul]
  change (R ^ (12 - 2 * a)) ^ 2 * homogeneousFrequencyEnergy s (fun ξ => ψ (R • ξ)) = _
  rw [homogeneousFrequencyEnergy_dilation s R hR, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le, ← mul_assoc, ← Real.rpow_add hR]
  congr 2
  norm_num
  ring

theorem homogeneousFourierDilation_norm_le (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk
        (homogeneousFourierDilation a R (by linarith) ψ)‖ ≤
      R ^ (-a) * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  have hRp : 0 < R := by linarith
  have hhigh : R ^ (12 - 4 * a - 2 * k) ≤ R ^ (-2 * a) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hlow : 12 - 4 * a - 2 * (6 - a) = -2 * a := by ring
  have hsq : (R ^ (-a)) ^ 2 = R ^ (-2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    congr 1
    norm_num
    ring
  have hsquare :
      ‖homogeneousFrequencyEmbedding a k ha ha1 hk
          (homogeneousFourierDilation a R hRp ψ)‖ ^ 2 ≤
        (R ^ (-a) * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖) ^ 2 := by
    rw [homogeneousFrequencyEmbedding_norm_sq, homogeneousFourierDilation_energy,
      homogeneousFourierDilation_energy, hlow]
    conv_rhs => rw [mul_pow, hsq, homogeneousFrequencyEmbedding_norm_sq]
    have hp : 0 ≤ homogeneousFrequencyEnergy k ψ := integral_nonneg (fun _ => by positivity)
    have hc : 0 ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ := by positivity
    calc
      _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
          (R ^ (-2 * a) * homogeneousFrequencyEnergy (6 - a) ψ +
            R ^ (-2 * a) * homogeneousFrequencyEnergy k ψ) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hhigh hp)) hc
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hRp.le _) (norm_nonneg _))).mp hsquare

theorem homogeneousDilation_on_Schwartz (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (ψ : 𝓢(E, ℂ)) :
    homogeneousDilation a k R ha ha1 hk hR (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFourierDilation a R (by linarith) ψ) :=
  LinearMap.extendOfNorm_eq (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨R ^ (-a), homogeneousFourierDilation_norm_le a k R ha ha1 hk hR⟩ ψ

theorem homogeneousDilation_norm_le (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (f : HomogeneousY a k) :
    ‖homogeneousDilation a k R ha ha1 hk hR f‖ ≤ R ^ (-a) * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (R ^ (-a)) (homogeneousFourierDilation_norm_le a k R ha ha1 hk hR) f

theorem inverseRadianFourier_homogeneousDilation (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier (homogeneousFourierDilation a R hR ψ) y =
      (R ^ (-2 * a) : ℝ) * inverseRadianFourier ψ (R⁻¹ • y) := by
  have he : (homogeneousFourierDilation a R hR ψ : E → ℂ) =
      ((R ^ (12 - 2 * a) : ℝ) : ℂ) • (fun ξ => ψ (R • ξ)) := by
    funext ξ
    exact homogeneousFourierDilation_apply a R hR ψ ξ
  rw [he, inverseRadianFourier_smul]
  change ((R ^ (12 - 2 * a) : ℝ) : ℂ) * inverseRadianFourier (fun ξ => ψ (R • ξ)) y = _
  rw [inverseRadianFourier_dilation R hR, ← mul_assoc, ← Complex.ofReal_mul]
  have hc : R ^ (12 - 2 * a) * (R⁻¹) ^ (12 : ℕ) = R ^ (-2 * a) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    norm_num
    ring
  rw [hc]

/-- The operator is exactly the physical scaling `R^(-2a) f(y/R)`. -/
theorem homogeneousDilation_physical (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousDilation a k R ha ha1 hk hR f) y =
      (R ^ (-2 * a) : ℝ) * homogeneousPhysicalCLM a k ha ha1 hk f (R⁻¹ • y) := by
  have hev (z : E) : Continuous (fun h : C₀(E, ℂ) => h z) :=
    (BoundedContinuousFunction.evalCLM ℂ z).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hl := ((hev y).comp (homogeneousPhysicalCLM a k ha ha1 hk).continuous).comp
    (homogeneousDilation a k R ha ha1 hk hR).continuous
  have hr : Continuous (fun f : HomogeneousY a k =>
      ((R ^ (-2 * a) : ℝ) : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk f (R⁻¹ • y)) :=
    continuous_const.mul ((hev (R⁻¹ • y)).comp (homogeneousPhysicalCLM a k ha ha1 hk).continuous)
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer hl hr (by
    funext ψ
    change homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousDilation a k R ha ha1 hk hR (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) y =
        ((R ^ (-2 * a) : ℝ) : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk
          (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) (R⁻¹ • y)
    rw [homogeneousDilation_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
      homogeneousPhysicalCLM_rawSchwartz]
    exact inverseRadianFourier_homogeneousDilation a R (by linarith) ψ y)
  exact congrFun he f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous convolution bound in the exact homogeneous norm -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem homogeneousAlgebraConstant_nonneg (a k : ℝ) :
    0 ≤ homogeneousAlgebraConstant a k := by
  unfold homogeneousAlgebraConstant
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous convolution on the faithful homogeneous completion -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousConvolutionPartial_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousConvolutionPartial a k ha ha1 hk ψ‖ ≤
      homogeneousAlgebraConstant a k * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  apply LinearMap.opNorm_extendOfNorm_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (mul_nonneg (homogeneousAlgebraConstant_nonneg a k) (norm_nonneg _))
  exact homogeneousSchwartzConvolution_norm_le a k ha ha1 hk ψ

theorem homogeneousYConvolution_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYConvolution a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ) := by
  have h := LinearMap.extendOfNorm_eq
    (f := homogeneousConvolutionPartialLinear a k ha ha1 hk)
    (e := (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨homogeneousAlgebraConstant a k, homogeneousConvolutionPartial_norm_le a k ha ha1 hk⟩ ψ
  change ((homogeneousConvolutionPartialLinear a k ha ha1 hk).extendOfNorm
    (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) _ = _
  exact (congrArg (fun T : HomogeneousY a k →L[ℂ] HomogeneousY a k =>
    T (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) h).trans
      (homogeneousConvolutionPartial_on_Schwartz a k ha ha1 hk ψ φ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous algebra is the actual pointwise physical product -/

open MeasureTheory
open scoped SchwartzMap Convolution FourierTransform ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierIntegral_schwartzConvolution (ψ φ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierIntegral (homogeneousSchwartzConvolution ψ φ) ξ =
      radianFourierIntegral ψ ξ * radianFourierIntegral φ ξ := by
  simp only [radianFourierIntegral_eq_fourier]
  have he : (homogeneousSchwartzConvolution ψ φ : E → ℂ) =
      (ψ : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : E → ℂ) := by
    funext y
    exact SchwartzMap.convolution_apply _ ψ φ y
  rw [he]
  exact Real.fourier_mul_convolution_eq ψ.integrable φ.integrable _

theorem inverseRadianFourier_normalizedConvolution (ψ φ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
        (homogeneousSchwartzConvolution ψ φ : E → ℂ)) y =
      inverseRadianFourier ψ y * inverseRadianFourier φ y := by
  rw [inverseRadianFourier_smul]
  simp only [Pi.smul_apply, smul_eq_mul, inverseRadianFourier,
    radianFourierIntegral_schwartzConvolution]
  ring

theorem homogeneousYProduct_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYProduct a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk
        (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
          homogeneousSchwartzConvolution ψ φ) := by
  simp only [homogeneousYProduct, smul_apply,
    homogeneousYConvolution_on_Schwartz, map_smul]

/-- Multiplication on Y agrees everywhere with multiplication of the represented functions. -/
theorem homogeneousYProduct_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousYProduct a k ha ha1 hk f g) y =
      homogeneousPhysicalCLM a k ha ha1 hk f y * homogeneousPhysicalCLM a k ha ha1 hk g y := by
  let P := homogeneousPhysicalCLM a k ha ha1 hk
  let B := homogeneousYProduct a k ha ha1 hk
  have hev : Continuous (fun h : C₀(E, ℂ) => h y) :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hleft : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P (B p.1 p.2) y) :=
    (hev.comp P.continuous).comp ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hright : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P p.1 y * P p.2 y) :=
    ((hev.comp P.continuous).comp continuous_fst).mul
      ((hev.comp P.continuous).comp continuous_snd)
  have he := ((homogeneousFrequencyEmbedding_dense a k ha ha1 hk).prodMap
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)).equalizer hleft hright (by
      funext p
      rcases p with ⟨ψ, φ⟩
      change homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousYProduct a k ha ha1 hk
          (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
          (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) y =
        homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) y *
          homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk φ) y
      rw [homogeneousYProduct_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
        homogeneousPhysicalCLM_rawSchwartz, homogeneousPhysicalCLM_rawSchwartz]
      exact inverseRadianFourier_normalizedConvolution ψ φ y)
  exact congrFun he (f, g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation on the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

theorem homogeneousConjugation_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ ≤ ‖f‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le
    (f := (((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).comp
      homogeneousSchwartzConjugation).toLinearMap)
    (e := ((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk) 1
    (fun χ => by
      change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation χ)‖ ≤
        1 * ‖homogeneousFrequencyEmbedding a k ha ha1 hk χ‖
      rw [one_mul]
      exact (homogeneousSchwartzConjugation_norm a k ha ha1 hk χ).le) f
  simpa only [homogeneousConjugation, one_mul] using h

@[simp] theorem homogeneousConjugation_norm (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ = ‖f‖ := by
  apply le_antisymm (homogeneousConjugation_norm_le a k ha ha1 hk f)
  simpa only [homogeneousConjugation_involutive] using
    homogeneousConjugation_norm_le a k ha ha1 hk (homogeneousConjugation a k ha ha1 hk f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power nonlinearity on the whole-space homogeneous algebra -/

open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOddPower_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m f) y =
      oddPowerNonlinearity m (homogeneousPhysicalCLM a k ha ha1 hk f y) := by
  induction m with
  | zero => simp [homogeneousOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [homogeneousOddPower, homogeneousYProduct_physical,
      homogeneousConjugation_physical, ih, oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

theorem contDiff_homogeneousOddPower (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) :
    ContDiff ℝ ⊤ (homogeneousOddPower a k ha ha1 hk m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    exact ((homogeneousRealProduct a k ha ha1 hk).contDiff.comp
      (((homogeneousRealProduct a k ha ha1 hk).contDiff.comp ih).clm_apply
        (homogeneousConjugation a k ha ha1 hk).contDiff)).clm_apply contDiff_id

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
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

theorem homogeneousOddPower_fderiv_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q v) y =
      oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  let L := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
  have hL (f : HomogeneousY a k) : L f = homogeneousPhysicalCLM a k ha ha1 hk f y := rfl
  have hN := ((contDiff_homogeneousOddPower a k ha ha1 hk m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) q).hasFDerivAt
  have hleft := L.hasFDerivAt.comp q hN
  have hright := (hasFDerivAt_oddPowerNonlinearity m (L q)).comp q L.hasFDerivAt
  have heq : (fun f : HomogeneousY a k => L (homogeneousOddPower a k ha ha1 hk m f)) =
      (fun f : HomogeneousY a k => oddPowerNonlinearity m (L f)) := by
    funext f
    simpa only [hL] using homogeneousOddPower_physical a k ha ha1 hk m f y
  have hderiv : L.comp (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q) =
      (oddPowerDerivative m (L q)).comp L := by
    apply hleft.unique
    simpa only [Function.comp_def, ← heq] using hright
  have h := congrArg (fun T : HomogeneousY a k →L[ℝ] ℂ => T v) hderiv
  simpa only [ContinuousLinearMap.comp_apply, hL] using h

theorem homogeneousLinearizedPotential_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousLinearizedPotential a k ha ha1 hk m q v) y =
      -Complex.I * oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  simp only [homogeneousLinearizedPotential, smul_apply, map_smul,
    ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, homogeneousOddPower_fderiv_physical]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicSeries
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousDyadicPiece_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) (n : ℕ) :
    ‖homogeneousDyadicPiece a k ha ha1 hk v n‖ ≤ C * (2 ^ (-a) : ℝ) ^ n := by
  have h := homogeneousDilation_norm_le a k ((2 : ℝ) ^ n) ha ha1 hk
    (one_le_pow₀ (by norm_num)) (v n)
  rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans_eq (mul_comm _ _))

theorem summable_homogeneousDyadicPiece (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    Summable (homogeneousDyadicPiece a k ha ha1 hk v) := by
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact ((summable_geometric_of_norm_lt_one hr).mul_left C).of_norm_bounded
    (homogeneousDyadicPiece_norm_le a k ha ha1 hk v C hC)

theorem homogeneousDyadicSeries_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    ‖∑' n, homogeneousDyadicPiece a k ha ha1 hk v n‖ ≤ C / (1 - 2 ^ (-a)) := by
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simpa only [div_eq_mul_inv] using tsum_of_norm_bounded
    ((hasSum_geometric_of_norm_lt_one hr).mul_left C)
    (homogeneousDyadicPiece_norm_le a k ha ha1 hk v C hC)

theorem homogeneousDyadicSeries_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk
      (∑' n, homogeneousDyadicPiece a k ha ha1 hk v n) y =
      ∑' n, (((2 : ℝ) ^ n) ^ (-2 * a) : ℝ) *
        homogeneousPhysicalCLM a k ha ha1 hk (v n) (((2 : ℝ) ^ n)⁻¹ • y) := by
  have hsum := (homogeneousPointEvaluation a k ha ha1 hk y).map_tsum
    (summable_homogeneousDyadicPiece a k ha ha1 hk v C hC)
  change homogeneousPhysicalCLM a k ha ha1 hk
    (∑' n, homogeneousDyadicPiece a k ha ha1 hk v n) y =
      ∑' n, homogeneousPhysicalCLM a k ha ha1 hk (homogeneousDyadicPiece a k ha ha1 hk v n) y at hsum
  rw [hsum]
  apply tsum_congr
  intro n
  exact homogeneousDilation_physical a k ((2 : ℝ) ^ n) ha ha1 hk
    (one_le_pow₀ (by norm_num)) (v n) y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymbolBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite Schwartz-jet control for normalized profile pieces

Continuity of the actual Schwartz-to-Y embedding reduces the remaining
annular estimate to finitely many weighted physical derivatives.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_homogeneousSymbolJet_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ‖homogeneousSchwartzEmbedding a k ha ha1 hk ψ‖ ≤ C * D := by
  let T := (homogeneousSchwartzEmbedding a k ha ha1 hk).restrictScalars ℝ
  let q : Seminorm ℝ 𝓢(E, ℂ) := (normSeminorm ℝ (HomogeneousY a k)).comp T.toLinearMap
  have hq : Continuous q := T.continuous.norm
  obtain ⟨S, C, _, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E ℂ) q hq
  let N := S.sup (fun p : ℕ × ℕ => max p.1 p.2)
  refine ⟨N, C, C.coe_nonneg, ?_⟩
  intro ψ D hD hjet
  have hsemi : ∀ p ∈ S, schwartzSeminormFamily ℝ E ℂ p ψ ≤ D := by
    intro p hp
    have hpN : max p.1 p.2 ≤ N := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp
    have hi : p.1 ≤ N := (le_max_left _ _).trans hpN
    have hn : p.2 ≤ N := (le_max_right _ _).trans hpN
    apply SchwartzMap.seminorm_le_bound ℝ p.1 p.2 ψ hD
    intro x
    have hweight : ‖x‖ ^ p.1 ≤ (1 + ‖x‖) ^ N := by
      calc
        _ ≤ (1 + ‖x‖) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hi
    exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (hjet p.2 hn x)
  have hsup : S.sup (schwartzSeminormFamily ℝ E ℂ) ψ ≤ D := by
    exact Seminorm.finset_sup_apply_le hD hsemi
  have hb := hC ψ
  change ‖homogeneousSchwartzEmbedding a k ha ha1 hk ψ‖ ≤ (C : ℝ) * _ at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)

/-- Uniform jets of the normalized annuli suffice for the dyadic Y reconstruction. -/
theorem exists_homogeneous_from_schwartz_annuli (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : ℕ → 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ j n, n ≤ N → ∀ x : E,
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ j) x‖ ≤ D) →
      ∃ q : HomogeneousY a k,
        (∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y =
          ∑' j, (((2 : ℝ) ^ j) ^ (-2 * a) : ℝ) * ψ j (((2 : ℝ) ^ j)⁻¹ • y)) ∧
        ‖q‖ ≤ C * D / (1 - 2 ^ (-a)) := by
  obtain ⟨N, C, hC, hCb⟩ := exists_homogeneousSymbolJet_bound a k ha ha1 hk
  refine ⟨N, C, hC, ?_⟩
  intro ψ D hD hjet
  let v : ℕ → HomogeneousY a k := fun j => homogeneousSchwartzEmbedding a k ha ha1 hk (ψ j)
  have hv : ∀ j, ‖v j‖ ≤ C * D := fun j => hCb (ψ j) D hD (hjet j)
  refine ⟨∑' j, homogeneousDyadicPiece a k ha ha1 hk v j, ?_,
    homogeneousDyadicSeries_norm_le a k ha ha1 hk v (C * D) hv⟩
  intro y
  rw [homogeneousDyadicSeries_physical a k ha ha1 hk v (C * D) hv]
  apply tsum_congr
  intro j
  rw [show v j = homogeneousSchwartzEmbedding a k ha ha1 hk (ψ j) from rfl,
    homogeneousPhysicalCLM_Schwartz]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem normalizedPhysicalProfile_jet_norm (a R : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ =
      R ^ (2 * a) * R ^ n * ‖iteratedFDeriv ℝ n Q (R • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun x : E => Q (R • x)) :=
    hQ.comp (contDiff_id.const_smul R)
  unfold normalizedPhysicalProfile
  rw [iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt)]
  rw [iteratedFDeriv_comp_const_smul R (hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg hR.le n)]
  ring

theorem normalizedPhysicalProfile_symbol_bound (a R D : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) (hx : x ≠ 0)
    (hD : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * ‖x‖ ^ (-2 * a - (n : ℝ)) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcancel : R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ)) =
      ‖x‖ ^ (-2 * a - (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le hxp.le, ← Real.rpow_natCast]
    calc
      _ = (R ^ (2 * a) * R ^ (n : ℝ) * R ^ (-2 * a - (n : ℝ))) *
          ‖x‖ ^ (-2 * a - (n : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hR]
        have he : 2 * a + (n : ℝ) + (-2 * a - (n : ℝ)) = 0 := by ring
        rw [he, Real.rpow_zero, one_mul]
  rw [normalizedPhysicalProfile_jet_norm a R hR Q hQ n x]
  calc
    _ ≤ R ^ (2 * a) * R ^ n * (D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hR.le n))
    _ = D * (R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ))) := by ring
    _ = _ := by rw [hcancel]

theorem normalizedPhysicalProfile_annulus_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (N n : ℕ) (hn : n ≤ N) (x : E) (hx : (1 / 2 : ℝ) ≤ ‖x‖)
    (hsymbol : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
  have hxp : 0 < ‖x‖ := by linarith
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hp : ‖x‖ ^ (-2 * a - (n : ℝ)) ≤ (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (-2 * a - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx
          (by have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith)
  exact (normalizedPhysicalProfile_symbol_bound a R D hR Q hQ n x
    (norm_pos_iff.mp hxp) hsymbol).trans (mul_le_mul_of_nonneg_left hp hD)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Schwartz estimates for normalized annular profile pieces -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusPiece_rescale (a R : ℝ) (hR : 0 < R) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    (R ^ (-2 * a) : ℝ) * homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) =
      κ (R⁻¹ • y) * Q y := by
  have hy : R • (R⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hc : R ^ (-2 * a) * R ^ (2 * a) = 1 := by
    rw [← Real.rpow_add hR]
    have he : -2 * a + 2 * a = 0 := by ring
    rw [he, Real.rpow_zero]
  rw [homogeneousAnnulusPiece_apply, hy]
  change (↑(R ^ (-2 * a)) : ℂ) * (κ (R⁻¹ • y) *
    ((↑(R ^ (2 * a)) : ℂ) * Q y)) = _
  calc
    _ = ((↑(R ^ (-2 * a)) : ℂ) * (↑(R ^ (2 * a)) : ℂ)) *
        (κ (R⁻¹ • y) * Q y) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, hc]; simp

theorem homogeneousAnnulusCutoffConstant_nonneg (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusCutoffConstant κ N := by
  unfold homogeneousAnnulusCutoffConstant
  positivity

theorem homogeneousAnnulusJetConstant_nonneg (a : ℝ) (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusJetConstant a κ N := by
  unfold homogeneousAnnulusJetConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg κ N)) (Real.rpow_nonneg (by norm_num) _)

theorem homogeneousAnnulusPiece_jet_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ)
    (hsymbol : ∀ n ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n
      (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
      homogeneousAnnulusJetConstant a κ N * D := by
  let B := D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ))
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg (by norm_num) _)
  by_cases hx : x ∈ tsupport (κ : E → ℂ)
  · have hxann := hκann x hx
    have hxs : x ≠ 0 := norm_pos_iff.mp (by linarith [hxann.1])
    have hj (j : ℕ) (hjN : j ≤ N) :
        ‖iteratedFDeriv ℝ j (normalizedPhysicalProfile a R Q) x‖ ≤ B := by
      apply normalizedPhysicalProfile_annulus_bound a R D ha hR hD Q hQ N j hjN x hxann.1
      exact hsymbol j hjN (R • x) (smul_ne_zero hR.ne' hxs)
    have hprod : ‖iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) * B := by
      change ‖iteratedFDeriv ℝ n
        (fun y => κ y * normalizedPhysicalProfile a R Q y) x‖ ≤ _
      refine (norm_iteratedFDeriv_mul_le κ.smooth'
        (normalizedPhysicalProfile_contDiff a R Q hQ) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _hi
      have hiN : n - i ≤ N := (Nat.sub_le n i).trans hn
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ κ i x)
          (Nat.cast_nonneg _))
        (hj (n - i) hiN) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    have hsum : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) ≤
        homogeneousAnnulusCutoffConstant κ N := by
      unfold homogeneousAnnulusCutoffConstant
      exact Finset.single_le_sum
        (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ)
        (fun j _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hweight : (1 + ‖x‖) ^ N ≤ (3 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [hxann.2]) _
    calc
      _ ≤ 3 ^ N * (homogeneousAnnulusCutoffConstant κ N * B) :=
        mul_le_mul hweight (hprod.trans (mul_le_mul_of_nonneg_right hsum hB))
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold homogeneousAnnulusJetConstant B; ring
  · have hzero : iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x = 0 := by
      by_contra hne
      have hm : x ∈ tsupport (fun y => κ y * normalizedPhysicalProfile a R Q y) :=
        support_iteratedFDeriv_subset n hne
      exact hx (tsupport_mul_subset_left hm)
    rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform expanding-torus algebra -/

namespace DefocusingNLS

/-- The uniform algebra product agrees with the product of represented functions. -/
theorem expandingTorusFunction_product (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingTorusFunction a k L (expandingProduct a k L ha ha1 hk hL f g) =
      expandingTorusFunction a k L f * expandingTorusFunction a k L g := by
  ext x
  simp only [ContinuousMap.mul_apply, expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingProduct_coefficient]
  exact (tsum_fourier_product (expandingFourierCoefficient a k L f)
    (expandingFourierCoefficient a k L g)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g) x).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power map on the expanding-torus norm -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem expandingTorusFunction_conjugate (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fourierConjugate f) x =
      conj (expandingTorusFunction a k L f x) := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingTorusFunction_apply a k L ha ha1 hk hL, Complex.conj_tsum,
    ← (Equiv.neg frequencyLattice).tsum_eq
      (fun n => expandingFourierCoefficient a k L (fourierConjugate f) n * torusCharacter n x)]
  simp only [Equiv.neg_apply, expandingFourierCoefficient_conjugate, neg_neg,
    torusCharacter_neg, map_mul]

theorem expandingOddPower_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (expandingOddPower a k L ha ha1 hk hL m f) x =
      oddPowerNonlinearity m (expandingTorusFunction a k L f x) := by
  induction m with
  | zero => simp [expandingOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [expandingOddPower, expandingTorusFunction_product a k L ha ha1 hk hL,
      ContinuousMap.mul_apply, expandingTorusFunction_conjugate a k L ha ha1 hk hL, ih]
    simp only [oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem expandingScaleTransfer_norm_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) :
    ‖expandingScaleTransfer a k L M ha hk hL hLM‖ ≤ (M / L) ^ a := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) a)
  exact expandingTransferVector_norm_le a k L M ha hk hL hLM

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier sampling in the exact expanding-torus space

The sampled coefficients carry the physical volume factor `(2πL)⁻¹²`.
Their exact `Y_L` vectors have norms bounded independently of `L ≥ 1`.
-/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_coefficient (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schwartzTorusSample a k L ha1 hk hL K) n =
      schwartzLatticeCoefficient L K n := by
  change (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
      ((expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (expandingSobolevWeight_pos a k L hL n).ne']
  simp

theorem schwartzTorusSample_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (schwartzTorusSample a k L ha1 hk hL K) x =
      ∑' n, schwartzLatticeCoefficient L K n * torusCharacter n x := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [schwartzTorusSample_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingDilation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem schwartzTorusSample_homogeneousDilation_norm_le (a k R L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hR : 1 ≤ R) (hRL : R ≤ L) (K : 𝓢(E, ℂ)) :
    ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
        (homogeneousFourierDilation a R (by linarith) K)‖ ≤
      R ^ (-a) * ‖schwartzTorusSample a k (L / R) ha1 hk
        ((le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hRL)) K‖ := by
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hratio : L / (L / R) = R := by field_simp
  have hp : R ^ (-2 * a) * R ^ a = R ^ (-a) := by
    rw [← Real.rpow_add hRp]
    congr 1
    ring
  rw [schwartzTorusSample_homogeneousDilation a k R L ha ha1 hk hR hRL,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hRp.le _)]
  calc
    _ ≤ R ^ (-2 * a) * ((L / (L / R)) ^ a *
        ‖schwartzTorusSample a k (L / R) ha1 hk hLR K‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hRp.le _)
      exact (expandingScaleTransfer a k (L / R) L ha hk hLR
        (div_le_self hLp.le hR)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right
            (expandingScaleTransfer_norm_le a k (L / R) L ha hk hLR
              (div_le_self hLp.le hR)) (norm_nonneg _))
    _ = _ := by rw [hratio, ← mul_assoc, hp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzScaledCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets after a slowly varying cutoff

On normalized annuli the extra cutoff is χ(δ x), with 0 < δ ≤ 1.  Its
derivatives cost no inverse scale, so the same finite jet bound is uniform in δ.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzCutoffJetConstant_nonneg (χ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ schwartzCutoffJetConstant χ N := by
  unfold schwartzCutoffJetConstant
  positivity

theorem schwartzScaledCutoff_jet_bound (δ D : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 0 ≤ D) (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ))
    (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      schwartzCutoffJetConstant χ N * D := by
  have hχ (j : ℕ) : ‖iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j χ := by
    have hd : iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x =
        δ ^ j • iteratedFDeriv ℝ j χ (δ • x) := by
      simpa only using! congrFun
        (iteratedFDeriv_comp_const_smul δ (χ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) x
    rw [hd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hδ j)]
    calc
      _ ≤ 1 * SchwartzMap.seminorm ℝ 0 j χ :=
        mul_le_mul (pow_le_one₀ hδ.le hδ1)
          (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ j (δ • x))
          (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  have hp : ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
    exact norm_iteratedFDeriv_mul_le ψ.smooth'
      (χ.smooth'.comp (contDiff_id.const_smul δ)) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hsum : (∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) ≤
      schwartzCutoffJetConstant χ N := by
    unfold schwartzCutoffJetConstant
    exact Finset.single_le_sum (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (j - i) χ)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  calc
    _ ≤ (1 + ‖x‖) ^ N * (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ i ψ x‖) *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D *
        SchwartzMap.seminorm ℝ 0 (n - i) χ := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hjet i hiN x) (Nat.cast_nonneg _))
        (hχ (n - i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD)
    _ = (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) * D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform samples of cutoff profile annuli

This combines actual symbol jets, a cutoff varying at scale L, and the exact
radius-R sampling law.  All constants are independent of 1 ≤ R ≤ L.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfileAnnulus_physical (a R L : ℝ) (hR : 0 < R) (hL : 0 < L)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    schwartzPhysicalDilation a R hR (cutoffProfileAnnulus a R L χ κ hκ Q hQ) y =
      κ (R⁻¹ • y) * Q y * χ (L⁻¹ • y) := by
  have harg : (R / L) • (R⁻¹ • y) = L⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [schwartzPhysicalDilation_apply]
  change (R ^ (-2 * a) : ℝ) *
    (homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) *
      χ ((R / L) • (R⁻¹ • y))) = _
  rw [harg, ← mul_assoc, homogeneousAnnulusPiece_rescale a R hR]

theorem exists_cutoffProfileAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (R L : ℝ) (hR : 1 ≤ R) (hRL : R ≤ L),
        ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
          (radianFourierKernel (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * R ^ (-a) := by
  obtain ⟨N, C, hC, hbound⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * schwartzCutoffJetConstant χ N * homogeneousAnnulusJetConstant a κ N,
    mul_nonneg (mul_nonneg hC (schwartzCutoffJetConstant_nonneg χ N))
      (homogeneousAnnulusJetConstant_nonneg a κ N), ?_⟩
  intro Q hQ D hD hsymbol R L hR hRL
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hδp : 0 < R / L := div_pos hRp hLp
  have hδ1 : R / L ≤ 1 := (div_le_one hLp).mpr hRL
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤
        schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D) := by
    intro n hn x
    exact schwartzScaledCutoff_jet_bound (R / L) (homogeneousAnnulusJetConstant a κ N * D)
      hδp hδ1 (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD)
      χ (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  have hj := hbound (cutoffProfileAnnulus a R L χ κ hκ Q hQ)
    (schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D))
    (mul_nonneg (schwartzCutoffJetConstant_nonneg χ N)
      (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD))
    hjet (L / R) hLR
  rw [radianFourierKernel_schwartzPhysicalDilation]
  exact (schwartzTorusSample_homogeneousDilation_norm_le a k R L ha ha1 hk hR hRL
    (radianFourierKernel (cutoffProfileAnnulus a R L χ κ hκ Q hQ))).trans
      ((mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hRp.le _)).trans_eq (by ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.profileCoreSchwartz_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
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

theorem homogeneousCoreCutoff_one (x : E) (hx : ‖x‖ ≤ 1 / 2) :
    homogeneousCoreCutoff x = 1 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.one_of_mem_closedBall]
  · simp
  · simpa [homogeneousCoreBump, Metric.mem_closedBall, dist_zero_right] using hx

theorem homogeneousCoreCutoff_zero (x : E) (hx : 1 ≤ ‖x‖) :
    homogeneousCoreCutoff x = 0 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.zero_of_le_dist]
  · simp
  · simpa [homogeneousCoreBump, dist_zero_right] using hx

theorem homogeneousAnnulusCutoff_support :
    ∀ x ∈ tsupport (homogeneousAnnulusCutoff : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  constructor
  · by_contra h
    change ¬ (1 / 2 : ℝ) ≤ ‖x‖ at h
    have hs : ‖x‖ ≤ 1 / 2 := (lt_of_not_ge h).le
    have hs' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [norm_nonneg x]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_one x hs, sub_self])
  · by_contra h
    change ¬ ‖x‖ ≤ (2 : ℝ) at h
    have hs : 1 ≤ ‖x‖ := by linarith [lt_of_not_ge h]
    have hs' : 1 ≤ ‖(1 / 2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [lt_of_not_ge h]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_zero ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_zero x hs, sub_self])

theorem homogeneousCoreCutoff_dyadic_tendsto_one (y : E) :
    Tendsto (fun n : ℕ => homogeneousCoreCutoff (((2 : ℝ) ^ n)⁻¹ • y)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ • y) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [inv_pow, zero_smul] using hp.smul_const y
  have hc := homogeneousCoreCutoff.continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, homogeneousCoreCutoff_one 0 (by simp)] using hc

theorem homogeneousAnnulusCutoff_dyadic_eventually_zero (y : E) :
    ∀ᶠ n : ℕ in atTop, homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y) = 0 := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ • y) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [inv_pow, zero_smul] using hp.smul_const y
  have he : ∀ᶠ x : E in 𝓝 0, homogeneousAnnulusCutoff x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hslt : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hs : ‖x‖ ≤ 1 / 2 := hslt.le
    have hs' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [norm_nonneg x]
    rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one ((1 / 2 : ℝ) • x) hs',
      homogeneousCoreCutoff_one x hs, sub_self]
  exact ht.eventually he

theorem homogeneousAnnulusCutoff_dyadic_sum (y : E) :
    HasSum (fun n : ℕ => homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y))
      (1 - homogeneousCoreCutoff y) := by
  have hz := homogeneousAnnulusCutoff_dyadic_eventually_zero y
  have hs : Summable (fun n : ℕ =>
      ‖homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y)‖) := by
    apply Summable.of_norm_bounded_eventually_nat (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    filter_upwards [hz] with n hn
    simp [hn]
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  have hpartial (n : ℕ) :
      ∑ j ∈ Finset.range n, homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) =
        homogeneousCoreCutoff (((2 : ℝ) ^ n)⁻¹ • y) - homogeneousCoreCutoff y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, homogeneousAnnulusCutoff_apply]
      have he : (1 / 2 : ℝ) • (((2 : ℝ) ^ n)⁻¹ • y) = ((2 : ℝ) ^ (n + 1))⁻¹ • y := by
        rw [smul_smul, pow_succ, mul_inv_rev]
        norm_num
      rw [he]
      ring
  simp_rw [hpartial]
  exact (homogeneousCoreCutoff_dyadic_tendsto_one y).sub_const _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCoreSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling of the fixed compact core of a profile -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_schwartz_weightedJet_bound (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ N, ∀ x : E,
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D := by
  let D : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E ℂ) ψ
  refine ⟨D, by dsimp [D] <;> positivity, ?_⟩
  intro n hn x
  simpa only [D, schwartzSeminormFamily] using!
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (N, N)) (k := N) (n := n) le_rfl hn ψ x

theorem exists_schwartzCore_sampling_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖schwartzTorusSample a k L ha1 hk hL
        (radianFourierKernel (schwartzScaledCutoff L⁻¹ χ ψ hψ))‖ ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  obtain ⟨D, hD, hjet⟩ := exists_schwartz_weightedJet_bound ψ N
  let B := schwartzCutoffJetConstant χ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg χ N
  refine ⟨C * (B * D), mul_nonneg hC (mul_nonneg hB hD), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  exact hb (schwartzScaledCutoff L⁻¹ χ ψ hψ) (B * D) (mul_nonneg hB hD)
    (fun n hn x => schwartzScaledCutoff_jet_bound L⁻¹ D (inv_pos.mpr hLp)
      ((inv_le_one₀ hLp).mpr hL) hD χ ψ hψ N hjet n hn x) L hL

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDyadicCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical dyadic assembly of a cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusCutoff_zero_core (y : E) (hy : ‖y‖ ≤ 1 / 2) :
    homogeneousAnnulusCutoff y = 0 := by
  have hh : ‖(1 / 2 : ℝ) • y‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [norm_nonneg y]
  rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one _ hh,
    homogeneousCoreCutoff_one _ hy, sub_self]

theorem homogeneousAnnulusCutoff_partial_sum (N : ℕ) (y : E) :
    ∑ j ∈ Finset.range N, homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) =
      homogeneousCoreCutoff (((2 : ℝ) ^ N)⁻¹ • y) - homogeneousCoreCutoff y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, homogeneousAnnulusCutoff_apply]
    have he : (1 / 2 : ℝ) • (((2 : ℝ) ^ N)⁻¹ • y) = ((2 : ℝ) ^ (N + 1))⁻¹ • y := by
      rw [smul_smul, pow_succ, mul_inv_rev]
      norm_num
    rw [he]
    ring

theorem cutoffProfileAnnulus_zero_of_large_radius (a R L : ℝ)
    (hL : 0 < L) (hRL : 2 * L ≤ R)
    (χ : 𝓢(E, ℂ)) (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    schwartzPhysicalDilation a R (by linarith)
      (cutoffProfileAnnulus a R L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ) = 0 := by
  have hRp : 0 < R := by linarith
  ext y
  rw [cutoffProfileAnnulus_physical a R L hRp hL]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖R⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp)]
      apply (inv_mul_le_iff₀ hRp).mpr
      linarith [lt_of_not_ge hy]
    simp [homogeneousAnnulusCutoff_zero_core _ hn]

theorem cutoffProfileSchwartz_dyadic_assembly (a L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ) (hN : 2 * L ≤ (2 : ℝ) ^ N) :
    cutoffProfileSchwartz L hL χ hχ Q hQ =
      schwartzScaledCutoff L⁻¹ χ (profileCoreSchwartz Q hQ)
        (profileCoreSchwartz_hasCompactSupport Q hQ) +
      ∑ j ∈ Finset.range N, schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
        (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
          homogeneousAnnulusCutoff_hasCompactSupport Q hQ) := by
  ext y
  simp only [cutoffProfileSchwartz_apply, add_apply, schwartzScaledCutoff_apply,
    profileCoreSchwartz_apply, sum_apply]
  simp_rw [cutoffProfileAnnulus_physical a ((2 : ℝ) ^ _) L (by positivity) hL]
  rw [← Finset.sum_mul, ← Finset.sum_mul, homogeneousAnnulusCutoff_partial_sum]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖((2 : ℝ) ^ N)⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mpr
      linarith [lt_of_not_ge hy]
    rw [homogeneousCoreCutoff_one _ hn]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffFiniteJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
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

theorem exists_oddPower_finiteJet_bound (m N : ℕ) (B : ℝ) (_hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℂ), ContDiff ℝ ∞ f → ∀ x : E,
      (∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ B) →
      ∀ n ≤ N, ‖iteratedFDeriv ℝ n (fun y => oddPowerNonlinearity m (f y)) x‖ ≤ C := by
  let M : ℂ → ℝ := fun z => ∑ i ∈ Finset.range (N + 1),
    ‖iteratedFDeriv ℝ i (oddPowerNonlinearity m) z‖
  have hM : Continuous M := by
    apply continuous_finsetSum
    intro i _
    exact ((contDiff_oddPowerNonlinearity m).continuous_iteratedFDeriv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    hM.continuousOn
  let A := max C₀ 0
  let D := max B 1
  let C := ∑ n ∈ Finset.range (N + 1), (n.factorial : ℝ) * A * D ^ n
  have hA : 0 ≤ A := le_max_right _ _
  have hD : 1 ≤ D := le_max_right _ _
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  refine ⟨C, hC, ?_⟩
  intro f hf x hx n hn
  have hxB : ‖f x‖ ≤ B := by simpa only [norm_iteratedFDeriv_zero] using hx 0 (Nat.zero_le _)
  have hxball : f x ∈ Metric.closedBall (0 : ℂ) B := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxB
  have houter (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (oddPowerNonlinearity m) (f x)‖ ≤ A := by
    have hiM : ‖iteratedFDeriv ℝ i (oddPowerNonlinearity m) (f x)‖ ≤ M (f x) :=
      Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (oddPowerNonlinearity m) (f x)‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))
    exact hiM.trans ((le_abs_self _).trans ((hC₀ (f x) hxball).trans (le_max_left _ _)))
  have hinner (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i := by
    exact (hx i (hin.trans hn)).trans ((le_max_left B 1).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ hD hi))
  have hodd : ContDiff ℝ ∞ (oddPowerNonlinearity m) :=
    (contDiff_oddPowerNonlinearity m).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hcomp := norm_iteratedFDeriv_comp_le hodd
    hf (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞) x houter hinner
  have hsum : (n.factorial : ℝ) * A * D ^ n ≤ C :=
    Finset.single_le_sum (f := fun j => (j.factorial : ℝ) * A * D ^ j) (fun j _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hcomp.trans hsum

theorem annularCoefficientProduct_jet_bound (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (N : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hjet : ∀ x ∈ tsupport (κ : E → ℂ), ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i f x‖ ≤ B) (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (annularCoefficientProduct κ hκ f hf) x‖ ≤
      3 ^ N * homogeneousAnnulusCutoffConstant κ N * B := by
  by_cases hx : x ∈ tsupport (κ : E → ℂ)
  · have hp : ‖iteratedFDeriv ℝ n (annularCoefficientProduct κ hκ f hf) x‖ ≤
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) * B := by
      refine (norm_iteratedFDeriv_mul_le κ.smooth' hf x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ κ i x)
          (Nat.cast_nonneg _))
        (hjet x hx (n - i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    have hs : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) ≤
        homogeneousAnnulusCutoffConstant κ N := by
      exact Finset.single_le_sum (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ)
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hw : (1 + ‖x‖) ^ N ≤ (3 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [(hκann x hx).2]) _
    calc
      _ ≤ 3 ^ N * (homogeneousAnnulusCutoffConstant κ N * B) :=
        mul_le_mul hw (hp.trans (mul_le_mul_of_nonneg_right hs hB))
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hz : iteratedFDeriv ℝ n (annularCoefficientProduct κ hκ f hf) x = 0 := by
      by_contra hne
      have hm : x ∈ tsupport (fun y => κ y * f y) := support_iteratedFDeriv_subset n hne
      exact hx (tsupport_mul_subset_left hm)
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity)
      (homogeneousAnnulusCutoffConstant_nonneg κ N)) hB

theorem norm_iteratedFDeriv_directional_le (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (v : E) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  simpa only [norm_iteratedFDeriv_fderiv] using
    norm_iteratedFDeriv_clm_apply_const hdf.contDiffAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem oddPowerNonlinearity_profile_scaling (a L : ℝ) (m : ℕ)
    (hL : 0 < L) (ha : 2 * a * (m : ℝ) = 1) (z : ℂ) :
    oddPowerNonlinearity m ((L ^ (2 * a) : ℝ) * z) =
      (L ^ (2 + 2 * a) : ℝ) * oddPowerNonlinearity m z := by
  rw [oddPowerNonlinearity_real_mul]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
  congr 1
  push_cast
  nlinarith

theorem cutoffResidual_scaling (a L : ℝ) (m : ℕ) (hL : 0 < L)
    (ha : 2 * a * (m : ℝ) = 1) (χ : E → ℝ) (Q : E → ℂ) (x : E) :
    cutoffResidual m L χ Q (L • x) =
      (L ^ (-2 - 2 * a) : ℝ) * normalizedCutoffResidual a L m χ Q x := by
  have harg : L⁻¹ • (L • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]
  have h₁ : L ^ (-2 - 2 * a) * L ^ (2 * a + 1) = L⁻¹ := by
    rw [← Real.rpow_add hL]
    convert Real.rpow_neg_one L using 1 <;> first | (with_reducible_and_instances rfl) | (congr 1; ring)
  have h₂ : L ^ (-2 - 2 * a) * L ^ (2 * a) = L⁻¹ ^ (2 : ℕ) := by
    rw [← Real.rpow_add hL]
    have he : -2 - 2 * a + 2 * a = -(2 : ℝ) := by ring
    rw [he, Real.rpow_neg hL.le, Real.rpow_two, inv_pow]
  have h₃ : L ^ (-2 - 2 * a) * L ^ (2 + 2 * a) = 1 := by
    rw [← Real.rpow_add hL]
    have he : -2 - 2 * a + (2 + 2 * a) = 0 := by ring
    rw [he, Real.rpow_zero]
  have hc₁ : ((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 * a + 1) : ℝ) = (L⁻¹ : ℝ) := by
    exact_mod_cast h₁
  have hc₂ : ((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 * a) : ℝ) = (L⁻¹ ^ (2 : ℕ) : ℝ) := by
    exact_mod_cast h₂
  have hc₃ : ((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 + 2 * a) : ℝ) = 1 := by
    exact_mod_cast h₃
  have hsum : (∑ j : Fin 12,
      (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
        ((L ^ (2 * a + 1) : ℝ) * fderiv ℝ Q (L • x) ((EuclideanSpace.basisFun (Fin 12) ℝ) j))) =
      (L ^ (2 * a + 1) : ℝ) * (∑ j : Fin 12,
        (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
          fderiv ℝ Q (L • x) ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold cutoffResidual normalizedCutoffResidual
  rw [harg, oddPowerNonlinearity_profile_scaling a L m hL ha, hsum]
  symm
  calc
    _ = 2 * (((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 * a + 1) : ℝ)) *
        (∑ j : Fin 12, (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
          fderiv ℝ Q (L • x) ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) +
      (((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 * a) : ℝ)) * (Δ χ x : ℂ) * Q (L • x) +
      (((L ^ (-2 - 2 * a) : ℝ) : ℂ) * (L ^ (2 + 2 * a) : ℝ)) *
        ((χ x - χ x ^ (2 * m + 1) : ℝ) : ℂ) * oddPowerNonlinearity m (Q (L • x)) := by ring
    _ = _ := by rw [hc₁, hc₂, hc₃]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets of the normalized cutoff residual -/

open scoped SchwartzMap Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem weightedJet_add (ψ φ : 𝓢(E, ℂ)) (N n : ℕ) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ + φ) x‖ ≤
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ +
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n φ x‖ := by
  have h : iteratedFDeriv ℝ n (ψ + φ) x =
      iteratedFDeriv ℝ n ψ x + iteratedFDeriv ℝ n φ x := by
    exact iteratedFDeriv_add_apply (ψ.smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (φ.smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  rw [h, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

private theorem weightedJet_sum {ι : Type*} (s : Finset ι) (ψ : ι → 𝓢(E, ℂ))
    (N n : ℕ) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (∑ j ∈ s, ψ j : 𝓢(E, ℂ)) x‖ ≤
      ∑ j ∈ s, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ j) x‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (weightedJet_add (ψ i) (∑ j ∈ s, ψ j) N n x).trans (add_le_add le_rfl ih)

private theorem weightedJet_two_smul (ψ : 𝓢(E, ℂ)) (N n : ℕ) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ((2 : ℂ) • ψ) x‖ =
      2 * ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖) := by
  have h : iteratedFDeriv ℝ n ((2 : ℂ) • ψ) x =
      (2 : ℂ) • iteratedFDeriv ℝ n ψ x :=
    iteratedFDeriv_const_smul_apply (ψ.smooth'.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  rw [h, norm_smul]
  norm_num
  ring

private theorem weightedJet_assembly (P : Fin 12 → 𝓢(E, ℂ)) (R S : 𝓢(E, ℂ))
    (N n : ℕ) (x : E) (G : Fin 12 → ℝ) (H K : ℝ)
    (hP : ∀ j, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (P j) x‖ ≤ G j)
    (hR : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n R x‖ ≤ H)
    (hS : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n S x‖ ≤ K) :
    (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (((2 : ℂ) • ∑ j, P j) + R + S : 𝓢(E, ℂ)) x‖ ≤
        2 * (∑ j, G j) + H + K := by
  calc
    _ ≤ ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ((2 : ℂ) • ∑ j, P j) x‖ +
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n R x‖) +
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n S x‖ :=
      (weightedJet_add _ S N n x).trans (add_le_add (weightedJet_add _ R N n x) le_rfl)
    _ ≤ 2 * (∑ j, G j) + H + K := by
      rw [weightedJet_two_smul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        ((weightedJet_sum Finset.univ P N n x).trans (Finset.sum_le_sum fun j _ => hP j))
        (by norm_num)) hR) hS

section Residual

variable (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
  (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
  (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)

attribute [local irreducible] cutoffGradientCoefficient cutoffLaplacianCoefficient
  cutoffPowerCoefficient annularCoefficientProduct

theorem exists_normalizedCutoffResidual_uniform_jets (a : ℝ) (ha : 0 < a) (m N : ℕ)
    (D : ℝ) (hD : 0 ≤ D) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n ≤ N + 1, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ n ≤ N, ∀ x : E,
      (1 + ‖x‖) ^ N *
        ‖iteratedFDeriv ℝ n (normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L m Q hQ) x‖ ≤ C := by
  let B := D * (1 / 2 : ℝ) ^ (-2 * a - ((N + 1 : ℕ) : ℝ))
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg (by norm_num) _)
  obtain ⟨A, hA, hAjet⟩ := exists_oddPower_finiteJet_bound m N B hB
  let G (j : Fin 12) := 3 ^ N * homogeneousAnnulusCutoffConstant (cutoffGradientCoefficient χ j) N * B
  let H := 3 ^ N * homogeneousAnnulusCutoffConstant (cutoffLaplacianCoefficient χ) N * B
  let K := 3 ^ N * homogeneousAnnulusCutoffConstant (cutoffPowerCoefficient χ hχ m) N * A
  have hG : ∀ j, 0 ≤ G j := fun j => mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg _ _)) hB
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg _ _)) hB
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg _ _)) hA
  have hsumG : 0 ≤ ∑ j, G j := Finset.sum_nonneg fun j _ => hG j
  refine ⟨2 * (∑ j, G j) + H + K,
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hsumG) hH) hK, ?_⟩
  intro L hL n hn x
  let f := normalizedPhysicalProfile a L Q
  have hf := normalizedPhysicalProfile_contDiff a L Q hQ
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hLp : 0 < L := by linarith
  have hjets (y : E) (hy : (1 / 2 : ℝ) ≤ ‖y‖) (i : ℕ) (hi : i ≤ N + 1) :
      ‖iteratedFDeriv ℝ i f y‖ ≤ B := by
    apply normalizedPhysicalProfile_annulus_bound a L D ha hLp hD Q hQ (N + 1) i hi y hy
    apply hsymbol i hi
    exact smul_ne_zero hLp.ne' (norm_pos_iff.mp (by linarith))
  let P (j : Fin 12) := annularCoefficientProduct
    (cutoffGradientCoefficient χ j) (gradient_compact χ hχone hχzero j)
    (fun y => fderiv ℝ f y ((EuclideanSpace.basisFun (Fin 12) ℝ) j))
    (hdf.clm_apply contDiff_const)
  let R := annularCoefficientProduct (cutoffLaplacianCoefficient χ) (laplacian_compact χ hχone hχzero) f hf
  let S := annularCoefficientProduct (cutoffPowerCoefficient χ hχ m) (power_compact χ hχ hχone hχzero m)
    (fun y => oddPowerNonlinearity m (f y))
    (((contDiff_oddPowerNonlinearity m).of_le (show (∞ : ℕ∞ω) ≤ ⊤ by simp)).comp hf)
  have hP (j : Fin 12) : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (P j) x‖ ≤ G j := by
    apply annularCoefficientProduct_jet_bound _ _ (cutoffGradientCoefficient_annulus χ hχone hχzero j)
      _ _ N B hB _ n hn x
    intro y hy i hi
    have h := norm_iteratedFDeriv_directional_le f hf ((EuclideanSpace.basisFun (Fin 12) ℝ) j) i y
    simpa only [OrthonormalBasis.norm_eq_one, one_mul] using
      h.trans (mul_le_mul_of_nonneg_left (hjets y
        ((cutoffGradientCoefficient_annulus χ hχone hχzero j y hy).1) (i + 1) (by omega)) (norm_nonneg _))
  have hR : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n R x‖ ≤ H := by
    apply annularCoefficientProduct_jet_bound _ _ (cutoffLaplacianCoefficient_annulus χ hχone hχzero)
      _ _ N B hB _ n hn x
    intro y hy i hi
    exact hjets y ((cutoffLaplacianCoefficient_annulus χ hχone hχzero y hy).1) i (by omega)
  have hS : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n S x‖ ≤ K := by
    apply annularCoefficientProduct_jet_bound _ _ (cutoffPowerCoefficient_annulus χ hχ m hχone hχzero)
      _ _ N A hA _ n hn x
    intro y hy i hi
    exact hAjet f hf y (fun j hj => hjets y
      ((cutoffPowerCoefficient_annulus χ hχ m hχone hχzero y hy).1) j (by omega)) i hi
  exact weightedJet_assembly P R S N n x G H K hP hR hS

end Residual
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffResidualSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact cutoff residual has expanding-torus norm O(L^(-2-a)) -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffResidualSchwartz_apply (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (a L : ℝ) (hL : 0 < L) (m : ℕ) (ha : 2 * a * (m : ℝ) = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    cutoffResidualSchwartz χ hχ hχone hχzero a L hL m Q hQ y =
      cutoffResidual m L χ Q y := by
  have harg : L • (L⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hs := cutoffResidual_scaling a L m hL ha χ Q (L⁻¹ • y)
  rw [harg] at hs
  rw [cutoffResidualSchwartz, smul_apply, schwartzPhysicalDilation_apply,
    normalizedCutoffResidualSchwartz_apply χ hχ hχone hχzero a L m hL Q hQ]
  rw [hs, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hL]
  congr 2
  ring_nf

theorem exists_cutoffResidual_sampling_bound (a k : ℝ) (ha : 0 < a)
    (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (χ : 𝓢(E, ℝ))
    (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q), ∀ D : ℝ, 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (cutoffResidualSchwartz χ hχ hχone hχzero a L (lt_of_lt_of_le zero_lt_one hL) m Q hQ))‖ ≤
            C * L ^ (-2 - a) := by
  obtain ⟨N, J, hJ, hsampling⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N + 1, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨B, hB, hjets⟩ := exists_normalizedCutoffResidual_uniform_jets χ hχ hχone hχzero
    a ha m N D hD Q hQ hsymbol
  refine ⟨J * B, mul_nonneg hJ hB, ?_⟩
  intro L hL
  let ψ := normalizedCutoffResidualSchwartz χ hχ hχone hχzero a L m Q hQ
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hbase : ‖schwartzTorusSample a k 1 ha1 hk (by norm_num) (radianFourierKernel ψ)‖ ≤ J * B :=
    hsampling ψ B hB (hjets L hL) 1 (by norm_num)
  have hd := schwartzTorusSample_homogeneousDilation_norm_le a k L L ha ha1 hk hL le_rfl
    (radianFourierKernel ψ)
  simp only [div_self hLp.ne'] at hd
  have hscale : ‖schwartzTorusSample a k L ha1 hk hL
      (radianFourierKernel (schwartzPhysicalDilation a L hLp ψ))‖ ≤ L ^ (-a) * (J * B) := by
    rw [radianFourierKernel_schwartzPhysicalDilation]
    exact hd.trans (mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hLp.le _))
  change ‖physicalSchwartzTorusSamplingLinear a k L ha1 hk hL
    (((L ^ (-2 : ℝ) : ℝ) : ℂ) • schwartzPhysicalDilation a L hLp ψ)‖ ≤ _
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _)]
  calc
    _ ≤ L ^ (-2 : ℝ) * (L ^ (-a) * (J * B)) :=
      mul_le_mul_of_nonneg_left hscale (Real.rpow_nonneg hLp.le _)
    _ = (J * B) * L ^ (-2 - a) := by
      rw [← mul_assoc, ← Real.rpow_add hLp]
      ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_CompactFamilyIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation of a compact physical family before Fourier sampling -/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- A fixed compact support supplies the integrable local derivative bound. -/
theorem hasDerivAt_compactFamily_integral (F Fd : ℝ → E → ℂ)
    (hF : Continuous (Function.uncurry F)) (hFd : Continuous (Function.uncurry Fd))
    (K : Set E) (hK : IsCompact K)
    (hzero : ∀ t x, x ∉ K → F t x = 0)
    (hdzero : ∀ t x, x ∉ K → Fd t x = 0)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (Fd t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, F s x) (∫ x, Fd t x) t := by
  have hc (s : ℝ) : Continuous (F s) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hdc (s : ℝ) : Continuous (Fd s) :=
    hFd.comp (continuous_const.prodMk continuous_id)
  have hsupp (s : ℝ) : HasCompactSupport (F s) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (hzero s x hxK)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hFd.continuousOn : ContinuousOn (Function.uncurry Fd) (Icc (t - 1) (t + 1) ×ˢ K))
  let C : ℝ := max B 0
  let bound : E → ℝ := K.indicator (fun _ => C)
  have hb : Integrable bound :=
    (integrableOn_const (μ := (volume : Measure E)) hK.measure_lt_top.ne).integrable_indicator
      hK.measurableSet
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := Fd) (bound := bound)
    (Ioo_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    ((hc t).integrable_of_hasCompactSupport (hsupp t))
    (hdc t).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      intro s hs
      by_cases hx : x ∈ K
      · rw [show bound x = C by simp [bound, hx]]
        exact (hB (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left _ _)
      · rw [hdzero s x hx]
        simp [bound, hx])
    hb (Eventually.of_forall fun x => fun s _ => hd s x)).2

/-- The same local argument differentiates the physical Fourier transform. -/
theorem hasDerivAt_compactFamily_fourier (F Fd : ℝ → E → ℂ)
    (hF : Continuous (Function.uncurry F)) (hFd : Continuous (Function.uncurry Fd))
    (K : Set E) (hK : IsCompact K)
    (hzero : ∀ t x, x ∉ K → F t x = 0)
    (hdzero : ∀ t x, x ∉ K → Fd t x = 0)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (Fd t x) t) (t : ℝ) (ξ : E) :
    HasDerivAt (fun s => radianFourierIntegral (F s) ξ)
      (radianFourierIntegral (Fd t) ξ) t := by
  let e : E → ℂ := fun x => Complex.exp ((-inner ℝ x ξ : ℝ) * Complex.I)
  have he : Continuous e := by fun_prop
  exact hasDerivAt_compactFamily_integral
    (fun s x => e x * F s x) (fun s x => e x * Fd s x)
    ((he.comp continuous_snd).mul hF) ((he.comp continuous_snd).mul hFd)
    K hK (fun s x hx => by rw [hzero s x hx, mul_zero])
    (fun s x hx => by rw [hdzero s x hx, mul_zero])
    (fun s x => (hd s x).const_mul (e x)) t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDerivativeBounds
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale-uniform derivatives of the actual expanding-torus nonlinearity -/

open Set Metric

namespace DefocusingNLS

/-- The derivative is Lipschitz on each ball, uniformly in the torus radius. -/
theorem exists_expandingOddPower_derivative_lipschitz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f g : FourierL2),
      ‖f‖ ≤ R → ‖g‖ ≤ R →
      ‖fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) f -
        fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) g‖ ≤ C * ‖f - g‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_expandingOddPower_two_jet_bound a k ha ha1 hk m R hR
  refine ⟨C, hC, ?_⟩
  intro L hL f g hf hg
  have hdiff : Differentiable ℝ (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m)) :=
    (contDiff_infty_iff_fderiv.mp ((contDiff_expandingOddPower a k L ha ha1 hk hL m).of_le
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  apply (convex_closedBall (0 : FourierL2) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hdiff x)
  · intro x hx
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact hCb L hL x (by simpa using hx) 2 le_rfl
  · simpa using hg
  · simpa using hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeStep
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact free step on expanding tori

This is the normalized-coordinate form of manuscript (lin:free-flow),
including the amplitude and the change from `Y_L` to `Y_(L exp(s/2))`.
-/

namespace DefocusingNLS

theorem expandingRadius_add (L s t : ℝ) :
    expandingRadius (expandingRadius L s) t = expandingRadius L (s + t) := by
  unfold expandingRadius
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem expandingFreeAmplitude_add (a b s t : ℝ) :
    expandingFreeAmplitude a b (s + t) =
      expandingFreeAmplitude a b s * expandingFreeAmplitude a b t := by
  unfold expandingFreeAmplitude
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem expandingFreeTime_add (L s t : ℝ) (hL : 1 ≤ L) :
    expandingFreeTime L (s + t) =
      expandingFreeTime L s + expandingFreeTime (expandingRadius L s) t := by
  have hR : expandingRadius L s ^ (-2 : ℝ) = L ^ (-2 : ℝ) * Real.exp (-s) := by
    unfold expandingRadius
    rw [Real.mul_rpow (by linarith : 0 ≤ L) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  unfold expandingFreeTime
  rw [hR, neg_add, Real.exp_add]
  ring

theorem expandingFourierCoefficient_schrodingerFlow (a k L t : ℝ)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schrodingerFlow t f) n =
      schrodingerMultiplier t n * expandingFourierCoefficient a k L f n := by
  simp only [expandingFourierCoefficient, schrodingerFlow_apply]
  ring

/-- The physical coefficients have exactly the phase in the manuscript's free formula. -/
theorem expandingFreeStep_coefficient (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L s)
        (expandingFreeStep a b k L s ha hk hL hs f) n =
      expandingFreeAmplitude a b s * schrodingerMultiplier (expandingFreeTime L s) n *
        expandingFourierCoefficient a k L f n := by
  rw [expandingFreeStep_apply, expandingFourierCoefficient_smul,
    expandingScaleTransfer_coefficient, expandingFourierCoefficient_schrodingerFlow, mul_assoc]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inhomogeneous propagation in the exact expanding Sobolev norms

The forcing at time `τ` is represented in `Y_(L exp(τ/2))`.  Its free transport
therefore lands in the same final space `Y_(L exp(t/2))` for every `τ ∈ [0,t]`.
The estimate keeps the exact exponential kernel and is uniform in `L ≥ 1`.
-/

open MeasureTheory Set

namespace DefocusingNLS

/-- Every forcing time is transported into the prescribed final expanding torus. -/
theorem expandingDuhamel_destination (L t τ : ℝ) :
    expandingRadius (expandingRadius L τ) (t - τ) = expandingRadius L t := by
  rw [expandingRadius_add]
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelFamily
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint scale and forcing continuity of the finite-slab Duhamel operator

The operator has a uniform finite-slab bound and is strongly continuous in
the starting radius.  These two properties give joint continuity in the
radius and the forcing path, without operator-norm continuity of the free
Schrödinger propagator.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem expandingDuhamelSlab_norm_le (a b k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    ‖expandingDuhamelSlab a b k L M ha hk hL hM‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro f
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg f))).2
  intro t
  apply (expandingDuhamel_norm_le_mul a b k L ha hk hL t ‖f‖ t.2.1
    (expandingForcingExtension M hM f)
    (continuous_expandingForcingExtension M hM f).continuousOn
    (fun τ _ => ContinuousMap.norm_coe_le_norm f _)).trans
  exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg f)

theorem continuous_expandingDuhamelSlab_strong (a b k M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) M, FourierL2)) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} => expandingDuhamelSlab a b k L.1 M ha hk L.2 hM f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let p : {L : ℝ // 1 ≤ L} × Icc (0 : ℝ) M → ExpandingFreeParameters :=
    fun z => (z.1, ⟨z.2.1, z.2.2.1⟩)
  have hp : Continuous p :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  exact (continuous_expandingDuhamel a b k ha hk _
    (continuous_expandingForcingExtension M hM f)).comp hp

theorem continuous_expandingDuhamelSlab (a b k M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hM : 0 ≤ M) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × C(Icc (0 : ℝ) M, FourierL2) =>
      expandingDuhamelSlab a b k p.1.1 M ha hk p.1.2 hM p.2) :=
  continuous_operator_apply_of_uniform_bound
    (fun L : {L : ℝ // 1 ≤ L} => expandingDuhamelSlab a b k L.1 M ha hk L.2 hM) M
    (fun L => expandingDuhamelSlab_norm_le a b k L.1 M ha hk L.2 hM)
    (continuous_expandingDuhamelSlab_strong a b k M ha hk hM)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTaylorRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The quadratic remainder with constants uniform on expanding tori -/

open Set Metric

namespace DefocusingNLS

theorem hasFDerivAt_expandingNonlinearRemainder (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q v : FourierL2) :
    HasFDerivAt (expandingNonlinearRemainder a k L ha ha1 hk hL m q)
      (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) (q + v) -
        fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q) v := by
  have hN := ((contDiff_expandingOddPower a k L ha ha1 hk hL m).differentiable
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (q + v)).hasFDerivAt
  have hshift : HasFDerivAt (fun z : FourierL2 => q + z)
      (ContinuousLinearMap.id ℝ FourierL2) v := (hasFDerivAt_id v).const_add q
  have h := ((hN.comp v hshift).sub_const (expandingOddPower a k L ha ha1 hk hL m q)).sub
    (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q).hasFDerivAt
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (ext z <;> rfl)

/-- One quadratic Lipschitz constant works on every torus with `L ≥ 1`. -/
theorem exists_expandingNonlinearRemainder_lipschitz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (q v w : FourierL2),
      ‖q‖ ≤ R → ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖expandingNonlinearRemainder a k L ha ha1 hk hL m q v -
        expandingNonlinearRemainder a k L ha ha1 hk hL m q w‖ ≤
          C * (‖v‖ + ‖w‖) * ‖v - w‖ := by
  obtain ⟨C, hC, hCb⟩ := exists_expandingOddPower_derivative_lipschitz
    a k ha ha1 hk m (R + 1) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro L hL q v w hq hv hw
  let d := max ‖v‖ ‖w‖
  have hd : d ≤ 1 := max_le hv hw
  have hdb : ∀ z ∈ closedBall (0 : FourierL2) d,
      ‖fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) (q + z) -
        fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q‖ ≤ C * d := by
    intro z hz
    have hzn : ‖z‖ ≤ d := by simpa using hz
    have hqz : ‖q + z‖ ≤ R + 1 := (norm_add_le q z).trans (by linarith)
    have h := hCb L hL (q + z) q hqz (by linarith)
    simp only [add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hzn hC)
  have hm := (convex_closedBall (0 : FourierL2) d).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hasFDerivAt_expandingNonlinearRemainder a k L ha ha1 hk hL m q z).hasFDerivWithinAt)
    hdb (show w ∈ closedBall (0 : FourierL2) d by simp [d])
    (show v ∈ closedBall (0 : FourierL2) d by simp [d])
  have hd' : d ≤ ‖v‖ + ‖w‖ := max_le
    (le_add_of_nonneg_right (norm_nonneg w)) (le_add_of_nonneg_left (norm_nonneg v))
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd' hC) (norm_nonneg (v - w)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileResponse
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite-slab response to forcing in the actual linearized equation

An exponential time weight bounds the response on an arbitrary fixed slab.
The constants are independent of the initial torus radius and use the
actual odd-power derivative along the given bounded profile.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingMild_finiteSlab_residual_bound (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hF : ∀ t x y, ‖F (t, x) - F (t, y)‖ ≤ K * ‖x - y‖)
    (u v : C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ t : Icc (0 : ℝ) T, u t =
      expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u))
    (hv : ∀ t : Icc (0 : ℝ) T,
      Real.exp (-(K + 1) * t) *
        ‖v t - expandingPicard a b k L T ha hk hL hT F u₀ v t‖ ≤ ε) :
    dist u v ≤ Real.exp ((K + 1) * T) * ((K + 1) * ε) := by
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let P := expandingBieleckiPicard a b k L T η ha hk hL hT F u₀
  let u' := expandingTimeWeight T (-η) u
  let v' := expandingTimeWeight T (-η) v
  have hKη : K / η < 1 := (div_lt_one hη).2 (by dsimp [η] <;> linarith)
  have hP : ContractingWith ⟨K / η, div_nonneg hK hη.le⟩ P :=
    ⟨hKη, LipschitzWith.of_dist_le_mul
      (expandingBieleckiPicard_dist_le a b k L T η ha hk hL hT hη F u₀ K hK hF)⟩
  have huP : Function.IsFixedPt P u' :=
    expandingBielecki_isFixedPt a b k L T η ha hk hL hT F u₀ u hu
  have hvP : dist v' (P v') ≤ ε := by
    apply (ContinuousMap.dist_le hε).2
    intro t
    change dist (Real.exp (-η * t) • v t)
      (Real.exp (-η * t) •
        expandingPicard a b k L T ha hk hL hT F u₀
          (expandingTimeWeight T η (expandingTimeWeight T (-η) v)) t) ≤ ε
    rw [expandingTimeWeight_cancel, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hv t
  have hd := (hP.dist_le_of_fixedPoint v' huP).trans
    (div_le_div_of_nonneg_right hvP (sub_nonneg.mpr hKη.le))
  change dist v' u' ≤ ε / (1 - K / η) at hd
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
    _ ≤ Real.exp (η * T) * (ε * η) :=
      mul_le_mul_of_nonneg_left (by simpa only [dist_comm] using hd) (Real.exp_pos _).le
    _ = _ := by dsimp [η] <;> ring

/-- Bounded forcing in the actual profile linearization has a response bound
on every finite slab, uniformly in the starting radius. -/
theorem exists_expandingProfile_response_bound (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
      (q g : C(Icc (0 : ℝ) T, FourierL2)) (u₀ : FourierL2)
      (G : ℝ), 0 ≤ G → (∀ t, ‖q t‖ ≤ R) → (∀ t, ‖g t‖ ≤ G) →
      ∀ u v : C(Icc (0 : ℝ) T, FourierL2),
      (∀ t : Icc (0 : ℝ) T, u t =
        expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
          expandingDuhamel a b k L ha hk hL t
            (expandingReactionHistory T hT
              (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q g) u)) →
      (∀ t : Icc (0 : ℝ) T, v t =
        expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
          expandingDuhamel a b k L ha hk hL t
            (expandingReactionHistory T hT
              (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0) v)) →
      dist u v ≤ Real.exp ((K + 1) * T) * G := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingProfileReaction_lipschitz a k ha ha1 hk m R hR
  refine ⟨K, hK, ?_⟩
  intro L T hL hT q g u₀ G hG hq hg u v hu hv
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let F := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q g
  let F₀ := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0
  let r₀ := expandingReactionHistory T hT F₀ v
  let r := fun τ : ℝ => g (projIcc 0 T hT τ)
  have hr₀ : Continuous r₀ := continuous_expandingReactionHistory T hT F₀ v
  have hr : Continuous r := g.continuous.comp continuous_projIcc
  have hsplit : expandingReactionHistory T hT F v = fun τ => r₀ τ + r τ := by
    funext τ
    change (-Complex.I • _ + g (projIcc 0 T hT τ)) =
      (-Complex.I • _ + 0) + g (projIcc 0 T hT τ)
    rw [add_zero]
  have hdef (t : Icc (0 : ℝ) T) :
      expandingPicard a b k L T ha hk hL hT F u₀ v t =
        v t + expandingDuhamel a b k L ha hk hL t r := by
    change expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F v) = _
    rw [hsplit, expandingDuhamel_add a b k L ha hk hL t r₀ r
      hr₀.continuousOn hr.continuousOn, ← add_assoc, ← hv t]
  have hdef_bound (t : Icc (0 : ℝ) T) :
      Real.exp (-(K + 1) * t) *
        ‖v t - expandingPicard a b k L T ha hk hL hT F u₀ v t‖ ≤ G / η := by
    rw [hdef]
    rw [show v t - (v t + expandingDuhamel a b k L ha hk hL t r) =
      -expandingDuhamel a b k L ha hk hL t r by abel, norm_neg]
    have hb := expandingDuhamel_weighted_norm_le a b k L η t G ha hk hL hη t.2.1 hG r
      (fun τ hτ => (hg _).trans (le_mul_of_one_le_right hG
        (Real.one_le_exp_iff.mpr (mul_nonneg hη.le hτ.1))))
    exact hb
  have hb := expandingMild_finiteSlab_residual_bound a b k L T ha hk hL hT F u₀ K (G / η)
    hK (div_nonneg hG hη.le) (hbound T (expandingRadiusCurve L T hL) q g hq)
    u v hu hdef_bound
  have he : (K + 1) * (G / η) = G := by
    change η * (G / η) = G
    exact mul_div_cancel₀ G hη.ne'
  rwa [he] at hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightedLocal
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem expandingBieleckiPicard_pair_dist_le (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (hη : 0 < η)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K : ℝ) (hK : 0 ≤ K) (u v : C(Icc (0 : ℝ) T, FourierL2))
    (hF : ∀ t,
      ‖F (t, expandingTimeWeight T η u t) - F (t, expandingTimeWeight T η v t)‖ ≤
        K * ‖expandingTimeWeight T η u t - expandingTimeWeight T η v t‖) :
    dist (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ u)
      (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ v) ≤ K / η * dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (div_nonneg hK hη.le) dist_nonneg)).2
  intro t
  let ru := expandingBieleckiHistory T η hT F u
  let rv := expandingBieleckiHistory T η hT F v
  have hru : Continuous ru := continuous_expandingBieleckiHistory T η hT F u
  have hrv : Continuous rv := continuous_expandingBieleckiHistory T η hT F v
  have hbound : ∀ τ ∈ Icc (0 : ℝ) t, ‖ru τ - rv τ‖ ≤ (K * dist u v) * Real.exp (η * τ) := by
    intro τ hτ
    let τ' : Icc (0 : ℝ) T := ⟨τ, hτ.1, hτ.2.trans t.2.2⟩
    have hτT : τ ∈ Icc 0 T := τ'.2
    have hnorm : ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
        expandingTimeWeight T η v (projIcc 0 T hT τ)‖ ≤
        Real.exp (η * τ) * dist u v := by
      rw [projIcc_of_mem _ hτT]
      change ‖Real.exp (η * τ) • u τ' - Real.exp (η * τ) • v τ'‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := u) (g := v) τ')
        (Real.exp_pos _).le
    change ‖F (projIcc 0 T hT τ, _) - F (projIcc 0 T hT τ, _)‖ ≤ _
    calc
      _ ≤ K * ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
          expandingTimeWeight T η v (projIcc 0 T hT τ)‖ := hF _
      _ ≤ K * (Real.exp (η * τ) * dist u v) := mul_le_mul_of_nonneg_left hnorm hK
      _ = _ := by ring
  have hb := expandingDuhamel_weighted_norm_le a b k L η t (K * dist u v)
    ha hk hL hη t.2.1 (mul_nonneg hK dist_nonneg) (fun τ => ru τ - rv τ) hbound
  change dist
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t ru))
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t rv)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    ← expandingDuhamel_sub a b k L ha hk hL t ru rv hru.continuousOn hrv.continuousOn]
  exact hb.trans_eq (by ring)

theorem expandingBieleckiPicard_zero_bound (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (hη : 0 < η)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (ε : ℝ) (hε : 0 ≤ ε) (hF : ∀ t, ‖F (t, 0)‖ ≤ ε) :
    ‖expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ 0‖ ≤ ‖u₀‖ + ε / η := by
  apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (div_nonneg hε hη.le))).2
  intro t
  change ‖Real.exp (-η * t) •
    (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t
        (expandingReactionHistory T hT F (expandingTimeWeight T η 0)))‖ ≤ _
  rw [expandingTimeWeight_zero, smul_add]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left
      (expandingFreeStep_norm_bound a b k L t ha hk hL t.2.1 u₀) (Real.exp_pos _).le).trans
    have hfree : Real.exp (-a * (t : ℝ) / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    have hweight : Real.exp (-η * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
    exact (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) hfree) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_left (norm_nonneg _) hweight)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply expandingDuhamel_weighted_norm_le a b k L η t ε ha hk hL hη t.2.1 hε
    intro τ hτ
    change ‖F (projIcc 0 T hT τ, 0)‖ ≤ _
    exact (hF _).trans (le_mul_of_one_le_right hε
      (Real.one_le_exp_iff.mpr (mul_nonneg hη.le hτ.1)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFiniteLocalExistence
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local nonlinear existence on an arbitrary fixed similarity slab

Only a Lipschitz bound on a fixed state ball is used.  Small initial data
and small forcing keep the exponentially weighted fixed point in that ball.
-/

open Set Metric

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem exists_expandingMild_local_finiteSlab (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K ρ R ε : ℝ) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hF : ∀ t x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F (t, x) - F (t, y)‖ ≤ K * ‖x - y‖)
    (hzero : ∀ t, ‖F (t, 0)‖ ≤ ε)
    (hball : Real.exp ((K + 1) * T) * ρ ≤ R)
    (hdata : (K + 1) * ‖u₀‖ + ε ≤ ρ) :
    ∃ u : C(Icc (0 : ℝ) T, FourierL2),
      u = expandingPicard a b k L T ha hk hL hT F u₀ u ∧
      ‖u‖ ≤ Real.exp ((K + 1) * T) * ((K + 1) * ‖u₀‖ + ε) ∧
      ‖u‖ ≤ R := by
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  have hKη : K / η < 1 := (div_lt_one hη).2 (by dsimp [η] <;> linarith)
  let P := expandingBieleckiPicard a b k L T η ha hk hL hT F u₀
  have hstate (z : C(Icc (0 : ℝ) T, FourierL2)) (hz : z ∈ closedBall 0 ρ)
      (t : Icc (0 : ℝ) T) : ‖expandingTimeWeight T η z t‖ ≤ R := by
    have hzn : ‖z‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hz
    have hzt : ‖z t‖ ≤ ρ := (ContinuousMap.norm_coe_le_norm z t).trans hzn
    change ‖Real.exp (η * t) • z t‖ ≤ R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hη.le)) hzt
      (norm_nonneg _) (Real.exp_pos _).le).trans hball
  have hpair (z w : C(Icc (0 : ℝ) T, FourierL2))
      (hz : z ∈ closedBall 0 ρ) (hw : w ∈ closedBall 0 ρ) :
      dist (P z) (P w) ≤ K / η * dist z w :=
    expandingBieleckiPicard_pair_dist_le a b k L T η ha hk hL hT hη F u₀ K hK z w
      (fun t => hF t _ _ (hstate z hz t) (hstate w hw t))
  have h0 : (0 : C(Icc (0 : ℝ) T, FourierL2)) ∈ closedBall 0 ρ := by simpa using hρ
  have hP0 : ‖P 0‖ ≤ ‖u₀‖ + ε / η :=
    expandingBieleckiPicard_zero_bound a b k L T η ha hk hL hT hη F u₀ ε hε hzero
  have hdata' : ‖u₀‖ + ε / η ≤ ρ / η := by
    apply (le_div_iff₀ hη).mpr
    rw [add_mul, div_mul_cancel₀ _ hη.ne']
    nlinarith [hdata]
  have hidentity : K / η * ρ + ρ / η = ρ := by
    calc
      _ = (K + 1) * ρ / η := by ring
      _ = ρ := mul_div_cancel_left₀ ρ hη.ne'
  have hmap : MapsTo P (closedBall 0 ρ) (closedBall 0 ρ) := by
    intro z hz
    change dist (P z) 0 ≤ ρ
    calc
      dist (P z) 0 ≤ dist (P z) (P 0) + dist (P 0) 0 := dist_triangle _ _ _
      _ ≤ K / η * dist z 0 + (‖u₀‖ + ε / η) := add_le_add (hpair z 0 hz h0) hP0
      _ ≤ K / η * ρ + ρ / η := add_le_add
        (mul_le_mul_of_nonneg_left hz (div_nonneg hK hη.le)) hdata'
      _ = ρ := hidentity
  have hcontract : ContractingWith ⟨K / η, div_nonneg hK hη.le⟩
      (hmap.restrict P (closedBall 0 ρ) (closedBall 0 ρ)) := by
    refine ⟨hKη, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    exact hpair z.1 w.1 z.2 w.2
  obtain ⟨z, hz, hfix, _⟩ := hcontract.exists_fixedPoint'
    isClosed_closedBall.isComplete hmap h0 (edist_ne_top _ _)
  have hzbound : ‖z‖ ≤ η * ‖u₀‖ + ε := by
    have hi : ‖z‖ ≤ K / η * ‖z‖ + (‖u₀‖ + ε / η) := by
      calc
        ‖z‖ = dist (P z) 0 := by rw [hfix, dist_zero_right]
        _ ≤ dist (P z) (P 0) + dist (P 0) 0 := dist_triangle _ _ _
        _ ≤ K / η * dist z 0 + (‖u₀‖ + ε / η) := add_le_add (hpair z 0 hz h0) hP0
        _ = _ := by rw [dist_zero_right]
    have hm := mul_le_mul_of_nonneg_right hi hη.le
    have he : (K / η * ‖z‖ + (‖u₀‖ + ε / η)) * η = K * ‖z‖ + η * ‖u₀‖ + ε := by
      calc
        _ = (K / η * η) * ‖z‖ + η * ‖u₀‖ + ε / η * η := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hη.ne', div_mul_cancel₀ _ hη.ne']
    rw [he] at hm
    dsimp [η] at hm ⊢
    nlinarith
  let u := expandingTimeWeight T η z
  have hu : u = expandingPicard a b k L T ha hk hL hT F u₀ u := by
    have he := congrArg (expandingTimeWeight T η) hfix
    simpa only [P, expandingBieleckiPicard, expandingTimeWeight_cancel, u] using he.symm
  have hu_bound : ‖u‖ ≤ Real.exp (η * T) * (η * ‖u₀‖ + ε) := by
    have he := expandingTimeWeight_dist_le T η hη.le z 0
    simp only [expandingTimeWeight_zero, dist_zero_right] at he
    exact he.trans (mul_le_mul_of_nonneg_left hzbound (Real.exp_pos _).le)
  refine ⟨u, hu, hu_bound, ?_⟩
  exact hu_bound.trans ((mul_le_mul_of_nonneg_left hdata (Real.exp_pos _).le).trans hball)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLocalDependence
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite-step dependence using only the two actual trajectories

The odd-power reaction need not be globally Lipschitz.  A uniform bound on
its difference along the two solutions gives the required finite-step
Lipschitz estimate for their initial data.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingBieleckiPicard_initial_dist_le (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (hη : 0 ≤ η)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ v₀ : FourierL2)
    (z : C(Icc (0 : ℝ) T, FourierL2)) :
    dist (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ z)
      (expandingBieleckiPicard a b k L T η ha hk hL hT F v₀ z) ≤ dist u₀ v₀ := by
  apply (ContinuousMap.dist_le dist_nonneg).2
  intro t
  change dist (Real.exp (-η * t) •
      (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ + _))
    (Real.exp (-η * t) •
      (expandingFreeStep a b k L t ha hk hL t.2.1 v₀ + _)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, ← map_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hb := expandingFreeStep_norm_bound a b k L t ha hk hL t.2.1 (u₀ - v₀)
  have hfree : Real.exp (-a * (t : ℝ) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  have hweight : Real.exp (-η * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  rw [dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_of_le_one_left (norm_nonneg _) hfree)) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (norm_nonneg _) hweight)

theorem expandingMild_finiteSlab_local_data_bound (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ v₀ : FourierL2)
    (K : ℝ) (hK : 0 ≤ K) (u v : C(Icc (0 : ℝ) T, FourierL2))
    (hF : ∀ t, ‖F (t, u t) - F (t, v t)‖ ≤ K * ‖u t - v t‖)
    (hu : u = expandingPicard a b k L T ha hk hL hT F u₀ u)
    (hv : v = expandingPicard a b k L T ha hk hL hT F v₀ v) :
    dist u v ≤ Real.exp ((K + 1) * T) * ((K + 1) * dist u₀ v₀) := by
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let u' := expandingTimeWeight T (-η) u
  let v' := expandingTimeWeight T (-η) v
  let P := expandingBieleckiPicard a b k L T η ha hk hL hT F u₀
  let Q := expandingBieleckiPicard a b k L T η ha hk hL hT F v₀
  have huP : P u' = u' := by
    apply expandingBielecki_isFixedPt a b k L T η ha hk hL hT F u₀ u
    intro t
    exact congrArg (fun w : C(Icc (0 : ℝ) T, FourierL2) => w t) hu
  have hvQ : Q v' = v' := by
    apply expandingBielecki_isFixedPt a b k L T η ha hk hL hT F v₀ v
    intro t
    exact congrArg (fun w : C(Icc (0 : ℝ) T, FourierL2) => w t) hv
  have hp := expandingBieleckiPicard_pair_dist_le a b k L T η ha hk hL hT hη F u₀ K hK u' v'
    (by simpa only [u', v', expandingTimeWeight_cancel] using hF)
  have hq := expandingBieleckiPicard_initial_dist_le a b k L T η ha hk hL hT hη.le F u₀ v₀ v'
  have hi : dist u' v' ≤ K / η * dist u' v' + dist u₀ v₀ := by
    calc
      dist u' v' = dist (P u') (Q v') := by rw [huP, hvQ]
      _ ≤ dist (P u') (P v') + dist (P v') (Q v') := dist_triangle _ _ _
      _ ≤ _ := add_le_add hp hq
  have hd : dist u' v' ≤ η * dist u₀ v₀ := by
    have hm := mul_le_mul_of_nonneg_right hi hη.le
    have he : (K / η * dist u' v' + dist u₀ v₀) * η =
        K * dist u' v' + η * dist u₀ v₀ := by
      calc
        _ = (K / η * η) * dist u' v' + η * dist u₀ v₀ := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hη.ne']
    rw [he] at hm
    dsimp [η] at hm ⊢
    nlinarith
  have he := expandingTimeWeight_dist_le T η hη.le u' v'
  have hout : dist u v ≤ Real.exp (η * T) * dist u' v' := by
    simpa only [u', v', expandingTimeWeight_cancel] using he
  exact hout.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeDuhamel
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier-mode variation of constants on the moving torus

The normalized Hilbert-space Duhamel construction has the exact physical
Fourier integrating factor.  The Fourier modes refer to fixed `y/L_s`, as
in the manuscript's interpretation of the expanding-torus equation.
-/

open Set MeasureTheory

namespace DefocusingNLS

theorem expandingFreeMode_ne_zero (a b L s : ℝ) (n : frequencyLattice) :
    expandingFreeMode a b L s n ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)

theorem expandingFreeMode_add (a b L s t : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b L (s + t) n =
      expandingFreeMode a b L s n * expandingFreeMode a b (expandingRadius L s) t n := by
  unfold expandingFreeMode
  rw [expandingFreeAmplitude_add, expandingFreeTime_add L s t hL, schrodingerMultiplier_add]
  ring

theorem expandingFreeMode_kernel (a b L s τ : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingFreeMode a b (expandingRadius L τ) (s - τ) n =
      expandingFreeMode a b L s n * (expandingFreeMode a b L τ n)⁻¹ := by
  have h := expandingFreeMode_add a b L τ (s - τ) hL n
  rw [add_sub_cancel] at h
  apply (eq_mul_inv_iff_mul_eq₀ (expandingFreeMode_ne_zero a b L τ n)).2
  rw [mul_comm, ← h]

/-- The physical Fourier coefficient of Duhamel is its scalar variation of constants. -/
theorem expandingDuhamel_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (r : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n * ∫ τ in Icc 0 t,
        (expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n := by
  let E := expandingCoefficientCLM a k (expandingRadius L t) n
  have hI := integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr
  calc
    _ = ∫ τ in Icc 0 t, E (expandingDuhamelIntegrand a b k L ha hk hL t r τ) :=
      (E.integral_comp_comm hI).symm
    _ = ∫ τ in Icc 0 t, expandingFreeMode a b L t n *
        ((expandingFreeMode a b L τ n)⁻¹ *
          expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      change expandingFourierCoefficient a k (expandingRadius L t)
        (expandingDuhamelIntegrand a b k L ha hk hL t r τ) n = _
      rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
      have h := expandingFreeStep_coefficient a b k (expandingRadius L τ) (t - τ)
        ha hk (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ) n
      rw [expandingDuhamel_destination] at h
      rw [h]
      change expandingFreeMode a b (expandingRadius L τ) (t - τ) n * _ = _
      rw [expandingFreeMode_kernel a b L t τ hL n, mul_assoc]
    _ = _ := integral_const_mul _ _

/-- Every continuous mild trajectory satisfies the exact modewise integral equation. -/
theorem expandingMild_coefficient (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t))
    (u₀ : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
      (expandingFreeStep a b k L t ha hk hL ht u₀ +
        expandingDuhamel a b k L ha hk hL t r) n =
      expandingFreeMode a b L t n *
        (expandingFourierCoefficient a k L u₀ n + ∫ τ in Icc 0 t,
          (expandingFreeMode a b L τ n)⁻¹ *
            expandingFourierCoefficient a k (expandingRadius L τ) (r τ) n) := by
  rw [← expandingCoefficientCLM_apply, map_add, expandingCoefficientCLM_apply,
    expandingCoefficientCLM_apply, expandingDuhamel_coefficient a b k L t ha hk hL r hr n,
    expandingFreeStep_coefficient a b k L t ha hk hL ht u₀ n]
  change expandingFreeMode a b L t n * _ + expandingFreeMode a b L t n * _ = _
  exact (mul_add _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual Fourier-mode equation on an expanding torus

At fixed normalized torus position, each physical coefficient solves the
Schrödinger equation with the expected frequency factor `L_s⁻² |n|²`.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_expandingFreeTime (L s : ℝ) :
    HasDerivAt (expandingFreeTime L) (L ^ (-2 : ℝ) * Real.exp (-s)) s := by
  have h := ((hasDerivAt_const s (1 : ℝ)).sub
    (((hasDerivAt_id s).neg).exp)).const_mul (L ^ (-2 : ℝ))
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp
    ring

theorem hasDerivAt_expandingFreeAmplitude (a b s : ℝ) :
    HasDerivAt (expandingFreeAmplitude a b)
      ((-(a : ℂ) + Complex.I * b) * expandingFreeAmplitude a b s) s := by
  let C : ℂ := -(a : ℂ) + Complex.I * b
  have h : HasDerivAt (fun t : ℝ => Complex.exp (C * (t : ℂ)))
      (Complex.exp (C * (s : ℂ)) * C) s := by
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id (s : ℂ)).const_mul C).cexp).comp_ofReal
  have heq : (fun t : ℝ => Complex.exp (C * (t : ℂ))) = expandingFreeAmplitude a b := by
    funext t
    unfold expandingFreeAmplitude
    congr 1
    dsimp [C]
    push_cast
    ring
  rw [heq] at h
  apply h.congr_deriv
  have hs : Complex.exp (C * (s : ℂ)) = expandingFreeAmplitude a b s := congrFun heq s
  rw [hs]
  exact mul_comm _ _

theorem hasDerivAt_expandingFreeMode (a b L s : ℝ) (n : frequencyLattice) :
    HasDerivAt (fun t => expandingFreeMode a b L t n)
      (expandingModeRate a b L s n * expandingFreeMode a b L s n) s := by
  have hp := (hasDerivAt_schrodingerMultiplier_mul n 1 (expandingFreeTime L s)).scomp s
    (hasDerivAt_expandingFreeTime L s)
  simp only [mul_one] at hp
  have h := (hasDerivAt_expandingFreeAmplitude a b s).mul hp
  refine h.congr_deriv (Eq.symm ?_)
  · unfold expandingModeRate expandingFreeMode
    simp only [Complex.real_smul, Function.comp_def]
    push_cast
    ring

theorem continuous_expandingFreeMode (a b L : ℝ) (n : frequencyLattice) :
    Continuous (fun t => expandingFreeMode a b L t n) :=
  continuous_iff_continuousAt.mpr (fun t =>
    (hasDerivAt_expandingFreeMode a b L t n).continuousAt)

/-- Physical coefficient evaluation is jointly continuous in the radius and vector. -/
theorem continuous_expandingFourierCoefficient (a k : ℝ) (n : frequencyLattice) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingFourierCoefficient a k p.1.1 p.2 n) := by
  have hL : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hl : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (2 * a)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hh : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 => p.1.1 ^ (12 - 2 * k)) :=
    hL.rpow_const (fun p => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one p.1.2)))
  have hw : Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingSobolevWeight a k p.1.1 n) := by
    unfold expandingSobolevWeight expandingSobolevWeightSq
    exact continuous_const.mul (Real.continuous_sqrt.comp
      ((hl.mul continuous_const).add (hh.mul continuous_const)))
  exact (Complex.continuous_ofReal.comp
    (hw.inv₀ (fun p => (expandingSobolevWeight_pos a k p.1.1 p.1.2 n).ne'))).mul
    ((lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n).continuous.comp continuous_snd)

theorem continuousOn_expandingPhysicalCoefficient (a k L T : ℝ) (hL : 1 ≤ L)
    (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 T)) (n : frequencyLattice) :
    ContinuousOn (fun t => expandingFourierCoefficient a k (expandingRadius L t) (r t) n)
      (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_expandingFourierCoefficient a k n).comp
    ((expandingRadiusCurve L T hL).continuous.prodMk hr.domRestrict)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeConverse
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical moving-mode equation implies the mild equation -/

open Set MeasureTheory

namespace DefocusingNLS

theorem hasDerivAt_expandingMode_interaction (a b L t : ℝ) (n : frequencyLattice)
    (c r : ℝ → ℂ)
    (hc : HasDerivAt c (expandingModeRate a b L t n * c t + r t) t) :
    HasDerivAt (fun s => (expandingFreeMode a b L s n)⁻¹ * c s)
      ((expandingFreeMode a b L t n)⁻¹ * r t) t := by
  have h := ((hasDerivAt_expandingFreeMode a b L t n).inv
    (expandingFreeMode_ne_zero a b L t n)).mul hc
  apply h.congr_deriv
  change -(expandingModeRate a b L t n * expandingFreeMode a b L t n) /
      expandingFreeMode a b L t n ^ 2 * c t +
      (expandingFreeMode a b L t n)⁻¹ * (expandingModeRate a b L t n * c t + r t) =
    (expandingFreeMode a b L t n)⁻¹ * r t
  field_simp [expandingFreeMode_ne_zero a b L t n]
  ring

theorem expandingMode_variation_of_constants (a b L T : ℝ) (n : frequencyLattice)
    (c r : ℝ → ℂ) (hc : ContinuousOn c (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, HasDerivAt c (expandingModeRate a b L t n * c t + r t) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    c t = expandingFreeMode a b L t n *
      (c 0 + ∫ s in Icc 0 t, (expandingFreeMode a b L s n)⁻¹ * r s) := by
  have hinv : Continuous (fun s => (expandingFreeMode a b L s n)⁻¹) :=
    (continuous_expandingFreeMode a b L n).inv₀ (expandingFreeMode_ne_zero a b L · n)
  have hcont : ContinuousOn (fun s => (expandingFreeMode a b L s n)⁻¹ * c s) (Icc 0 t) :=
    hinv.continuousOn.mul (hc.mono (Icc_subset_Icc le_rfl ht.2))
  have hint : IntervalIntegrable (fun s => (expandingFreeMode a b L s n)⁻¹ * r s)
      volume 0 t :=
    (hinv.continuousOn.mul (hr.mono (Icc_subset_Icc le_rfl ht.2))).intervalIntegrable_of_Icc ht.1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont
    (fun s hs => hasDerivAt_expandingMode_interaction a b L s n c r
      (hode s ⟨hs.1, hs.2.trans_le ht.2⟩)) hint
  have hzero : expandingFreeMode a b L 0 n = 1 := by
    simp [expandingFreeMode, expandingFreeAmplitude, expandingFreeTime,
      schrodingerMultiplier]
  rw [hzero, inv_one, one_mul, intervalIntegral.integral_of_le ht.1,
    ← integral_Icc_eq_integral_Ioc] at he
  have hF := expandingFreeMode_ne_zero a b L t n
  calc
    c t = expandingFreeMode a b L t n * ((expandingFreeMode a b L t n)⁻¹ * c t) := by
      rw [← mul_assoc, mul_inv_cancel₀ hF, one_mul]
    _ = _ := by congr 1; exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

/-- Equality of all physical coefficients identifies the actual vector path.
Only continuity at the slab endpoints is required there. -/
theorem expandingMild_of_mode_equation (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u r : ℝ → FourierL2) (hu : ContinuousOn u (Icc 0 T)) (hr : ContinuousOn r (Icc 0 T))
    (hode : ∀ t ∈ Ioo 0 T, ∀ n : frequencyLattice,
      HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
        (expandingModeRate a b L t n *
          expandingFourierCoefficient a k (expandingRadius L t) (u t) n +
          expandingFourierCoefficient a k (expandingRadius L t) (r t) n) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    u t = expandingFreeStep a b k L t ha hk hL ht.1 (u 0) +
      expandingDuhamel a b k L ha hk hL t r := by
  ext n
  have hR : 1 ≤ expandingRadius L t := hL.trans (expandingRadius_ge L t hL ht.1)
  rw [← weight_mul_expandingFourierCoefficient a k (expandingRadius L t) hR (u t) n,
    ← weight_mul_expandingFourierCoefficient a k (expandingRadius L t) hR
      (expandingFreeStep a b k L t ha hk hL ht.1 (u 0) +
        expandingDuhamel a b k L ha hk hL t r) n]
  congr 1
  rw [expandingMild_coefficient a b k L t ha hk hL ht.1 r
    (hr.mono (Icc_subset_Icc le_rfl ht.2)) (u 0) n]
  have he := expandingMode_variation_of_constants a b L T n
    (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
    (fun s => expandingFourierCoefficient a k (expandingRadius L s) (r s) n)
    (continuousOn_expandingPhysicalCoefficient a k L T hL u hu n)
    (continuousOn_expandingPhysicalCoefficient a k L T hL r hr n)
    (fun s hs => hode s hs n) t ht
  have hR0 : expandingRadius L 0 = L := by simp [expandingRadius]
  simpa only [hR0] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationReaction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem expandingPerturbationSource_apply (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q g v : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    expandingPerturbationSource a k L T ha ha1 hk hL m q g v t =
      (-Complex.I) • expandingNonlinearRemainder a k (expandingRadiusCurve L T hL t).1
        ha ha1 hk (expandingRadiusCurve L T hL t).2 m (q t) (v t) - g t := by
  change (-Complex.I) • (_ - _) - g t - ((-Complex.I) • _ + 0) = _
  simp only [expandingNonlinearRemainder, smul_sub, add_zero]
  abel

theorem expandingPerturbationReaction_split (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q g v : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, v t) =
      expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q
        (expandingPerturbationSource a k L T ha ha1 hk hL m q g v) (t, v t) := by
  let A : FourierL2 := expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, v t)
  let D : FourierL2 := (-Complex.I) •
    fderiv ℝ (expandingOddPower a k (expandingRadiusCurve L T hL t).1 ha ha1 hk
      (expandingRadiusCurve L T hL t).2 m) (q t) (v t)
  change A = D + (A - (D + 0))
  abel

theorem exists_expandingPerturbationSource_lipschitz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L T : ℝ) (hL : 1 ≤ L)
      (q g v w : C(Icc (0 : ℝ) T, FourierL2)) (d : ℝ),
      0 ≤ d → d ≤ 1 → (∀ t, ‖q t‖ ≤ R) → (∀ t, ‖v t‖ ≤ d) →
      (∀ t, ‖w t‖ ≤ d) → ∀ t,
      ‖expandingPerturbationSource a k L T ha ha1 hk hL m q g v t -
        expandingPerturbationSource a k L T ha ha1 hk hL m q g w t‖ ≤
        (2 * C * d) * dist v w := by
  obtain ⟨C, hC, hb⟩ := exists_expandingNonlinearRemainder_lipschitz a k ha ha1 hk m R hR
  refine ⟨C, hC, ?_⟩
  intro L T hL q g v w d hd hd1 hq hv hw t
  rw [expandingPerturbationSource_apply, expandingPerturbationSource_apply,
    sub_sub_sub_cancel_right, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc
    _ ≤ C * (‖v t‖ + ‖w t‖) * ‖v t - w t‖ :=
      hb _ (expandingRadiusCurve L T hL t).2 _ _ _ (hq t) ((hv t).trans hd1) ((hw t).trans hd1)
    _ ≤ (2 * C * d) * dist v w := by
      apply mul_le_mul
      · nlinarith [mul_le_mul_of_nonneg_left (add_le_add (hv t) (hw t)) hC]
      · simpa only [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := v) (g := w) t
      · exact norm_nonneg _
      · positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearStepError
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Quadratic deviation from the actual linearized evolution

On a fixed finite slab, a bounded nonlinear perturbation differs from its
linearized evolution by the quadratic Taylor term and the profile defect.
This is the quantitative comparison part of the manuscript's `nl:step`.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingPerturbation_linear_mild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ)
    (q g v : C(Icc (0 : ℝ) T, FourierL2)) (v₀ : FourierL2)
    (hv : v = expandingPicard a b k L T ha hk hL hT
      (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v₀ v) :
    ∀ t : Icc (0 : ℝ) T, v t =
      expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q
              (expandingPerturbationSource a k L T ha ha1 hk hL m q g v)) v) := by
  have he : expandingReactionHistory T hT
      (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v =
      expandingReactionHistory T hT
        (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q
          (expandingPerturbationSource a k L T ha ha1 hk hL m q g v)) v := by
    funext τ
    exact expandingPerturbationReaction_split a k L T ha ha1 hk hL m q g v
      (projIcc 0 T hT τ)
  intro t
  have h := congrArg (fun w : C(Icc (0 : ℝ) T, FourierL2) => w t) hv
  change v t = expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
    expandingDuhamel a b k L ha hk hL t
      (expandingReactionHistory T hT
        (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v) at h
  rwa [he] at h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingResidualStability
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Short-slab stability from the actual nonlinear mild defect

The Lipschitz estimate is required only along the two bounded trajectories.
No global Lipschitz hypothesis is imposed on the odd-power polynomial.
-/

open Set Metric

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem exists_expandingOddPower_lipschitz_on_ball (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f g : FourierL2),
      ‖f‖ ≤ R → ‖g‖ ≤ R →
      ‖expandingOddPower a k L ha ha1 hk hL m f -
        expandingOddPower a k L ha ha1 hk hL m g‖ ≤ K * ‖f - g‖ := by
  obtain ⟨K, hK, hb⟩ := exists_expandingOddPower_two_jet_bound a k ha ha1 hk m R hR
  refine ⟨K, hK, ?_⟩
  intro L hL f g hf hg
  apply (convex_closedBall (0 : FourierL2) R).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (contDiff_expandingOddPower a k L ha ha1 hk hL m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x)
  · intro x hx
    rw [← norm_iteratedFDeriv_one]
    exact hb L hL x (by simpa using hx) 1 (by omega)
  · simpa using hg
  · simpa using hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationExistence
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem exists_expandingPerturbationReaction_local_lipschitz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L T : ℝ) (hL : 1 ≤ L)
      (q g : C(Icc (0 : ℝ) T, FourierL2)), (∀ t, ‖q t‖ ≤ R) →
      ∀ t x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, x) -
        expandingPerturbationReaction a k L T ha ha1 hk hL m q g (t, y)‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK, hb⟩ := exists_expandingOddPower_lipschitz_on_ball a k ha ha1 hk m
    (R + 1) (by linarith)
  refine ⟨K, hK, ?_⟩
  intro L T hL q g hq t x y hx hy
  change ‖((-Complex.I) • (_ - _) - g t) - ((-Complex.I) • (_ - _) - g t)‖ ≤ _
  rw [sub_sub_sub_cancel_right, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h := hb (expandingRadiusCurve L T hL t).1 (expandingRadiusCurve L T hL t).2
    (q t + x) (q t + y) ((norm_add_le _ _).trans (add_le_add (hq t) hx))
    ((norm_add_le _ _).trans (add_le_add (hq t) hy))
  simpa only [add_sub_add_left_eq_sub] using h

/-- The step length may be fixed arbitrarily. Smallness depends on that
length and the fixed profile bound, not on the starting torus radius. -/
theorem exists_expandingPerturbation_finiteSlab (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (hT : 0 ≤ T)
      (q g : C(Icc (0 : ℝ) T, FourierL2)) (v₀ : FourierL2) (G : ℝ),
      0 ≤ G → (∀ t, ‖q t‖ ≤ R) → (∀ t, ‖g t‖ ≤ G) →
      (K + 1) * ‖v₀‖ + G ≤ Real.exp (-(K + 1) * T) →
      ∃ v : C(Icc (0 : ℝ) T, FourierL2),
        v = expandingPicard a b k L T ha hk hL hT
          (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v₀ v ∧
        ‖v‖ ≤ Real.exp ((K + 1) * T) * ((K + 1) * ‖v₀‖ + G) ∧ ‖v‖ ≤ 1 := by
  obtain ⟨K, hK, hlip⟩ := exists_expandingPerturbationReaction_local_lipschitz
    a k ha ha1 hk m R hR
  refine ⟨K, hK, ?_⟩
  intro L T hL hT q g v₀ G hG hq hg hsmall
  apply exists_expandingMild_local_finiteSlab a b k L T ha hk hL hT
    (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v₀ K
    (Real.exp (-(K + 1) * T)) 1 G hK (Real.exp_pos _).le hG
    (hlip L T hL q g hq) _ _ hsmall
  · intro t
    rw [expandingPerturbationReaction_zero, norm_neg]
    exact hg t
  · rw [← Real.exp_add, show (K + 1) * T + -(K + 1) * T = 0 by ring, Real.exp_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPicardContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint continuity of the actual moving-scale Picard operator

The reaction is allowed to vary with the parameter in the topology of joint
point evaluation.  Compactness of the time slab turns this into continuity
of its forcing history.  Together with the strongly continuous free family
and the uniformly bounded Duhamel operator this gives the required path
continuity without an operator-norm assertion for Schrödinger evolution.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem continuous_expandingReactionSlab
    {P : Type*} [TopologicalSpace P] (T : ℝ)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2)) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingReactionSlab T (F z.1) z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hF.comp ((continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_eval.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))

theorem continuous_expandingFreeSlab (a b k T : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun z : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingFreeSlab a b k z.1.1 T ha hk z.1.2 z.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let p : ({L : ℝ // 1 ≤ L} × FourierL2) × Icc (0 : ℝ) T →
      ExpandingFreeParameters × FourierL2 :=
    fun z => ((z.1.1, ⟨z.2.1, z.2.2.1⟩), z.1.2)
  have hp : Continuous p :=
    (((continuous_fst.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_fst))
  exact (continuous_expandingFreeFamily_uncurry a b k ha hk).comp hp

theorem expandingPicard_eq_slab (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingPicard a b k L T ha hk hL hT F u₀ u =
      expandingFreeSlab a b k L T ha hk hL u₀ +
        expandingDuhamelSlab a b k L T ha hk hL hT (expandingReactionSlab T F u) := by
  apply ContinuousMap.ext
  intro t
  change expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u) =
    expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t
        (expandingForcingExtension T hT (expandingReactionSlab T F u))
  rfl

theorem continuous_expandingPicard_family
    {P : Type*} [TopologicalSpace P] (a b k T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingPicard a b k (L z.1).1 T ha hk (L z.1).2 hT (F z.1) (u₀ z.1) z.2) := by
  simp only [expandingPicard_eq_slab]
  exact ((continuous_expandingFreeSlab a b k T ha hk).comp
    ((hL.comp continuous_fst).prodMk (hu₀.comp continuous_fst))).add
    ((continuous_expandingDuhamelSlab a b k T ha hk hT).comp
      ((hL.comp continuous_fst).prodMk (continuous_expandingReactionSlab T F hF)))

theorem continuous_expandingTimeWeight (T η : ℝ) :
    Continuous (expandingTimeWeight T η) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul continuous_eval

theorem continuous_expandingBieleckiPicard_family
    {P : Type*} [TopologicalSpace P] (a b k T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun z : P × C(Icc (0 : ℝ) T, FourierL2) =>
      expandingBieleckiPicard a b k (L z.1).1 T η ha hk (L z.1).2 hT
        (F z.1) (u₀ z.1) z.2) :=
  (continuous_expandingTimeWeight T (-η)).comp
    ((continuous_expandingPicard_family a b k T ha hk hT L hL F hF u₀ hu₀).comp
      (continuous_fst.prodMk ((continuous_expandingTimeWeight T η).comp continuous_snd)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSolutionContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of bounded actual mild-solution families

The local polynomial Lipschitz estimate is used only along the actual two
solutions.  Exponential weighting gives a uniform pair contraction, so
continuity follows from continuity of the Picard map at a fixed path.  No
globally Lipschitz extension of the reaction is introduced.
-/

open Set Filter Topology

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep expandingDuhamel expandingPicard
  expandingBieleckiPicard expandingTimeWeight

theorem continuous_fixed_family_of_pair_contraction
    {P X : Type*} [TopologicalSpace P] [PseudoMetricSpace X]
    (T : P → X → X) (z : P → X)
    (hT : ∀ x, Continuous (fun p => T p x))
    (hz : ∀ p, T p (z p) = z p)
    (hpair : ∀ p q, dist (T p (z p)) (T p (z q)) ≤ (1 / 2 : ℝ) * dist (z p) (z q)) :
    Continuous z := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ q in 𝓝 p, dist (T q (z p)) (T p (z p)) < ε / 2 :=
    (hT (z p)).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [he] with q hq
  have ht := dist_triangle (T q (z q)) (T q (z p)) (T p (z p))
  rw [hz q, hz p] at ht
  have hp := hpair q p
  rw [hz q] at hp
  rw [hz p] at hq
  linarith

theorem continuous_expandingMild_family
    {P : Type*} [TopologicalSpace P] (a b k T K : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀)
    (u : P → C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ p, u p = expandingPicard a b k (L p).1 T ha hk (L p).2 hT
      (F p) (u₀ p) (u p))
    (hlocal : ∀ p q t,
      ‖F p (t, u p t) - F p (t, u q t)‖ ≤ K * ‖u p t - u q t‖) :
    Continuous u := by
  let η := 2 * K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  let z : P → C(Icc (0 : ℝ) T, FourierL2) :=
    fun p => expandingTimeWeight T (-η) (u p)
  let A : P → C(Icc (0 : ℝ) T, FourierL2) → C(Icc (0 : ℝ) T, FourierL2) :=
    fun p => expandingBieleckiPicard a b k (L p).1 T η ha hk (L p).2 hT (F p) (u₀ p)
  have hA : ∀ x, Continuous (fun p => A p x) := by
    intro x
    dsimp only [A]
    exact (continuous_expandingBieleckiPicard_family a b k T η ha hk hT L hL F hF
      u₀ hu₀).comp (continuous_id.prodMk continuous_const)
  have hfix : ∀ p, A p (z p) = z p := by
    intro p
    dsimp only [A, z]
    rw [expandingBieleckiPicard]
    rw [expandingTimeWeight_cancel, ← hu p]
  have hpair : ∀ p q, dist (A p (z p)) (A p (z q)) ≤
      (1 / 2 : ℝ) * dist (z p) (z q) := by
    intro p q
    have hb := expandingBieleckiPicard_pair_dist_le a b k (L p).1 T η ha hk (L p).2
      hT hη (F p) (u₀ p) K hK (z p) (z q) (by
        intro t
        simpa only [z, expandingTimeWeight_cancel] using hlocal p q t)
    exact hb.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hη).mpr (by dsimp [η] <;> linarith)) dist_nonneg)
  have hz : Continuous z := continuous_fixed_family_of_pair_contraction A z hA hfix hpair
  have hc := (continuous_expandingTimeWeight T η).comp hz
  simpa only [Function.comp_def, z, expandingTimeWeight_cancel] using hc

theorem continuous_expandingMild_bounded_family
    {P : Type*} [TopologicalSpace P] (a b k T R K : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (F : P → C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (hF : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => F z.1 z.2))
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀)
    (u : P → C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ p, u p = expandingPicard a b k (L p).1 T ha hk (L p).2 hT
      (F p) (u₀ p) (u p))
    (hub : ∀ p t, ‖u p t‖ ≤ R)
    (hlocal : ∀ p t x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F p (t, x) - F p (t, y)‖ ≤ K * ‖x - y‖) :
    Continuous u :=
  continuous_expandingMild_family a b k T K ha hk hT hK L hL F hF u₀ hu₀ u hu
    (fun p q t => hlocal p t (u p t) (u q t) (hub p t) (hub q t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of the actual nonlinear perturbation with varying scale

The profile, residual and initial perturbation may all vary continuously.
Every bounded family solving the actual local polynomial equation is then
continuous in the finite-slab norm.  This applies to the small solutions
already constructed by the uniform nonlinear step theorem.
-/

open Set

namespace DefocusingNLS

theorem continuous_expandingRadiusCurve_family
    {P : Type*} [TopologicalSpace P] (T : ℝ)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L) :
    Continuous (fun z : P × Icc (0 : ℝ) T =>
      expandingRadiusCurve (L z.1).1 T (L z.1).2 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (hL.comp continuous_fst)).mul
    (Real.continuous_exp.comp ((continuous_subtype_val.comp continuous_snd).div_const 2))

theorem continuous_expandingPerturbationReaction_family
    {P : Type*} [TopologicalSpace P] (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q) (hg : Continuous g) :
    Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingPerturbationReaction a k (L z.1).1 T ha ha1 hk (L z.1).2 m
        (q z.1) (g z.1) z.2) := by
  have hl : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingRadiusCurve (L z.1).1 T (L z.1).2 z.2.1) :=
    (continuous_expandingRadiusCurve_family T L hL).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hqv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => q z.1 z.2.1) :=
    continuous_eval.comp ((hq.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hgv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => g z.1 z.2.1) :=
    continuous_eval.comp ((hg.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  exact ((((continuous_expandingOddPower_scale a k ha ha1 hk m).comp
    (hl.prodMk (hqv.add (continuous_snd.comp continuous_snd)))).sub
    ((continuous_expandingOddPower_scale a k ha ha1 hk m).comp (hl.prodMk hqv))).const_smul
      (-Complex.I : ℂ)).sub hgv

theorem continuous_expandingPerturbation_family
    {P : Type*} [TopologicalSpace P] (a b k T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hR : 0 ≤ R)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q) (hg : Continuous g)
    (hqbound : ∀ p t, ‖q p t‖ ≤ R)
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀)
    (u : P → C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ p, u p = expandingPicard a b k (L p).1 T ha hk (L p).2 hT
      (expandingPerturbationReaction a k (L p).1 T ha ha1 hk (L p).2 m (q p) (g p))
      (u₀ p) (u p))
    (hub : ∀ p, ‖u p‖ ≤ 1) :
    Continuous u := by
  obtain ⟨K, hK, hlip⟩ := exists_expandingPerturbationReaction_local_lipschitz
    a k ha ha1 hk m R hR
  apply continuous_expandingMild_bounded_family a b k T 1 K ha hk hT hK L hL
    (fun p => expandingPerturbationReaction a k (L p).1 T ha ha1 hk (L p).2 m (q p) (g p))
    (continuous_expandingPerturbationReaction_family a k T ha ha1 hk m L hL q g hq hg)
    u₀ hu₀ u hu
  · intro p t
    exact (ContinuousMap.norm_coe_le_norm (u p) t).trans (hub p)
  · intro p
    exact hlip (L p).1 T (L p).2 (q p) (g p) (hqbound p)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPerturbationEquation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The nonlinear perturbation equation is the actual Schrödinger mild equation

Subtracting a forced profile gives exactly the reaction used in the nonlinear
step estimates.  Conversely, adding that profile to a perturbation solution
reconstructs an unforced nonlinear mild solution.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingPerturbation_add_mild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ)
    (q g v : C(Icc (0 : ℝ) T, FourierL2)) (q₀ v₀ : FourierL2)
    (hq : ∀ t : Icc (0 : ℝ) T, q t =
      expandingFreeStep a b k L t ha hk hL t.2.1 q₀ +
        expandingDuhamel a b k L ha hk hL t (fun τ =>
          expandingReactionHistory T hT
            (expandingNonlinearReaction a k L T ha ha1 hk hL m) q τ +
              g (projIcc 0 T hT τ)))
    (hv : v = expandingPicard a b k L T ha hk hL hT
      (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v₀ v) :
    q + v = expandingPicard a b k L T ha hk hL hT
      (expandingNonlinearReaction a k L T ha ha1 hk hL m) (q₀ + v₀) (q + v) := by
  let N := expandingNonlinearReaction a k L T ha ha1 hk hL m
  let P := expandingPerturbationReaction a k L T ha ha1 hk hL m q g
  let r := fun τ => expandingReactionHistory T hT N q τ + g (projIcc 0 T hT τ)
  let f := expandingReactionHistory T hT P v
  have hr : Continuous r := (continuous_expandingReactionHistory T hT N q).add
    (g.continuous.comp continuous_projIcc)
  have hf : Continuous f := continuous_expandingReactionHistory T hT P v
  have he : expandingReactionHistory T hT N (q + v) = fun τ => r τ + f τ := by
    funext τ
    let s := projIcc 0 T hT τ
    let H : FourierL2 → FourierL2 := expandingOddPower a k
      (expandingRadiusCurve L T hL s).1 ha ha1 hk (expandingRadiusCurve L T hL s).2 m
    change (-Complex.I) • H (q s + v s) = ((-Complex.I) • H (q s) + g s) +
      ((-Complex.I) • (H (q s + v s) - H (q s)) - g s)
    simp only [smul_sub]
    abel
  apply ContinuousMap.ext
  intro t
  have hv' := congrArg (fun w : C(Icc (0 : ℝ) T, FourierL2) => w t) hv
  change v t = expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
    expandingDuhamel a b k L ha hk hL t f at hv'
  change q t + v t = expandingFreeStep a b k L t ha hk hL t.2.1 (q₀ + v₀) +
    expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT N (q + v))
  rw [hq t, hv', map_add, he, expandingDuhamel_add a b k L ha hk hL t r f
    hr.continuousOn hf.continuousOn]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint scale and data continuity of the actual profile propagator

The potential is the derivative of the actual odd-power map.  Its strong
joint continuity and uniform boundedness suffice on a finite slab; the
Schrödinger group is never required to be continuous in operator norm.
-/

open Set

namespace DefocusingNLS

theorem continuous_expandingProfileReaction_family
    {P : Type*} [TopologicalSpace P] (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q) (hg : Continuous g) :
    Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingProfileReaction a k T ha ha1 hk m
        (expandingRadiusCurve (L z.1).1 T (L z.1).2) (q z.1) (g z.1) z.2) := by
  have hl : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) =>
      expandingRadiusCurve (L z.1).1 T (L z.1).2 z.2.1) :=
    (continuous_expandingRadiusCurve_family T L hL).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hqv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => q z.1 z.2.1) :=
    continuous_eval.comp ((hq.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have hgv : Continuous (fun z : P × ((Icc (0 : ℝ) T) × FourierL2) => g z.1 z.2.1) :=
    continuous_eval.comp ((hg.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  exact (((continuous_expandingLinearization_scale a k ha ha1 hk m).comp
    (hl.prodMk (hqv.prodMk (continuous_snd.comp continuous_snd)))).const_smul
      (-Complex.I : ℂ)).add hgv

theorem continuous_expandingProfileTrajectory_family
    {P : Type*} [TopologicalSpace P] (a b k T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hR : 0 ≤ R)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q)
    (hqbound : ∀ p t, ‖q p t‖ ≤ R)
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀) :
    Continuous (fun p => expandingProfileTrajectory a b k (L p).1 T ha ha1 hk
      (L p).2 hT m R hR (q p) (hqbound p) (u₀ p)) := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingProfileReaction_lipschitz a k ha ha1 hk m R hR
  let u := fun p => expandingProfileTrajectory a b k (L p).1 T ha ha1 hk
    (L p).2 hT m R hR (q p) (hqbound p) (u₀ p)
  apply continuous_expandingMild_family a b k T K ha hk hT hK L hL
    (fun p => expandingProfileReaction a k T ha ha1 hk m
      (expandingRadiusCurve (L p).1 T (L p).2) (q p) 0)
    (continuous_expandingProfileReaction_family a k T ha ha1 hk m L hL q (fun _ => 0)
      hq continuous_const) u₀ hu₀ u
  · intro p
    apply ContinuousMap.ext
    intro t
    exact expandingProfileTrajectory_eq a b k (L p).1 T ha ha1 hk (L p).2 hT m R hR
      (q p) (hqbound p) (u₀ p) t
  · intro p j t
    exact hbound T (expandingRadiusCurve (L p).1 T (L p).2) (q p) 0 (hqbound p)
      t (u p t) (u j t)

theorem continuous_expandingStepRemainder_family
    {P : Type*} [TopologicalSpace P] (a b k T R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (hR : 0 ≤ R)
    (L : P → {L : ℝ // 1 ≤ L}) (hL : Continuous L)
    (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (hq : Continuous q) (hg : Continuous g)
    (hqbound : ∀ p t, ‖q p t‖ ≤ R)
    (u₀ : P → FourierL2) (hu₀ : Continuous u₀)
    (u : P → C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ p, u p = expandingPicard a b k (L p).1 T ha hk (L p).2 hT
      (expandingPerturbationReaction a k (L p).1 T ha ha1 hk (L p).2 m (q p) (g p))
      (u₀ p) (u p)) (hub : ∀ p, ‖u p‖ ≤ 1) :
    Continuous (fun p => u p ⟨T, hT, le_rfl⟩ -
      expandingProfileTrajectory a b k (L p).1 T ha ha1 hk (L p).2 hT m R hR
        (q p) (hqbound p) (u₀ p) ⟨T, hT, le_rfl⟩) :=
  (continuous_eval_const _ |>.comp
    (continuous_expandingPerturbation_family a b k T R ha ha1 hk hT m hR L hL q g
      hq hg hqbound u₀ hu₀ u hu hub)).sub
    (continuous_eval_const _ |>.comp
      (continuous_expandingProfileTrajectory_family a b k T R ha ha1 hk hT m hR
        L hL q hq hqbound u₀ hu₀))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfileDifference
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differences in the actual profile-linearized evolution

Subtracting two forced linearized trajectories preserves the linearized
equation, with the difference of their initial data and forcing.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

theorem expandingProfileTrajectory_sub (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R) (q : C(Icc (0 : ℝ) T, FourierL2))
    (hq : ∀ t, ‖q t‖ ≤ R) (u₀ v₀ : FourierL2) :
    expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq (u₀ - v₀) =
      expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq u₀ -
        expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq v₀ := by
  have hn : expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq (-v₀) =
      -expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq v₀ := by
    simpa only [neg_one_smul] using
      expandingProfileTrajectory_smul a b k L T ha ha1 hk hL hT m R hR q hq (-1) v₀
  simpa only [sub_eq_add_neg, hn] using
    expandingProfileTrajectory_add a b k L T ha ha1 hk hL hT m R hR q hq u₀ (-v₀)

theorem expandingProfile_mild_sub (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ)
    (q g h u v : C(Icc (0 : ℝ) T, FourierL2)) (u₀ v₀ : FourierL2)
    (hu : ∀ t : Icc (0 : ℝ) T, u t =
      expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q g) u))
    (hv : ∀ t : Icc (0 : ℝ) T, v t =
      expandingFreeStep a b k L t ha hk hL t.2.1 v₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q h) v)) :
    ∀ t : Icc (0 : ℝ) T, (u - v) t =
      expandingFreeStep a b k L t ha hk hL t.2.1 (u₀ - v₀) +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q (g - h))
            (u - v)) := by
  let F := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q g
  let G := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q h
  let H := expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q (g - h)
  let r := expandingReactionHistory T hT F u
  let s := expandingReactionHistory T hT G v
  have hr : Continuous r := continuous_expandingReactionHistory T hT F u
  have hs : Continuous s := continuous_expandingReactionHistory T hT G v
  have he : expandingReactionHistory T hT H (u - v) = fun τ => r τ - s τ := by
    funext τ
    let t := projIcc 0 T hT τ
    let D : FourierL2 →L[ℝ] FourierL2 :=
      fderiv ℝ (expandingOddPower a k (expandingRadiusCurve L T hL t).1
        ha ha1 hk (expandingRadiusCurve L T hL t).2 m) (q t)
    change (-Complex.I) • D (u t - v t) + (g t - h t) =
      ((-Complex.I) • D (u t) + g t) - ((-Complex.I) • D (v t) + h t)
    rw [map_sub, smul_sub]
    abel
  intro t
  change u t - v t = expandingFreeStep a b k L t ha hk hL t.2.1 (u₀ - v₀) +
    expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT H (u - v))
  rw [hu t, hv t, he, expandingDuhamel_sub a b k L ha hk hL t r s
    hr.continuousOn hs.continuousOn, map_sub]
  abel

/-- The nonlinear difference is a forced trajectory of the actual profile
linearization; the common profile defect cancels from its source. -/
theorem expandingPerturbation_difference_linear_mild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ)
    (q g u v : C(Icc (0 : ℝ) T, FourierL2)) (u₀ v₀ : FourierL2)
    (hu : u = expandingPicard a b k L T ha hk hL hT
      (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) u₀ u)
    (hv : v = expandingPicard a b k L T ha hk hL hT
      (expandingPerturbationReaction a k L T ha ha1 hk hL m q g) v₀ v) :
    ∀ t : Icc (0 : ℝ) T, (u - v) t =
      expandingFreeStep a b k L t ha hk hL t.2.1 (u₀ - v₀) +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q
              (expandingPerturbationSource a k L T ha ha1 hk hL m q g u -
                expandingPerturbationSource a k L T ha ha1 hk hL m q g v)) (u - v)) :=
  expandingProfile_mild_sub a b k L T ha ha1 hk hL hT m q
    (expandingPerturbationSource a k L T ha ha1 hk hL m q g u)
    (expandingPerturbationSource a k L T ha ha1 hk hL m q g v) u v u₀ v₀
    (expandingPerturbation_linear_mild a b k L T ha ha1 hk hL hT m q g u u₀ hu)
    (expandingPerturbation_linear_mild a b k L T ha ha1 hk hL hT m q g v v₀ hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStepExistence
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform small-data radius for a fixed nonlinear step

Both the initial perturbation and the profile forcing may be chosen in a
single ball independent of the expanding torus radius. The resulting path
bound is linear in their sizes.
-/

open Set

namespace DefocusingNLS

theorem exists_expandingPerturbation_step_radius (a b k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hM : 0 ≤ M)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ δ A : ℝ, 0 < δ ∧ 0 < A ∧ A * δ ≤ 1 / 4 ∧
      ∀ (L : ℝ) (hL : 1 ≤ L) (q g : C(Icc (0 : ℝ) M, FourierL2)) (G : ℝ),
      0 ≤ G → G ≤ δ → (∀ t, ‖q t‖ ≤ R) → (∀ t, ‖g t‖ ≤ G) →
      ∀ v₀ : FourierL2, ‖v₀‖ ≤ δ →
      ∃ v : C(Icc (0 : ℝ) M, FourierL2),
        v = expandingPicard a b k L M ha hk hL hM
          (expandingPerturbationReaction a k L M ha ha1 hk hL m q g) v₀ v ∧
        ‖v‖ ≤ A * (‖v₀‖ + G) ∧ ‖v‖ ≤ 1 / 2 := by
  obtain ⟨K, hK, hexists⟩ := exists_expandingPerturbation_finiteSlab a b k ha ha1 hk m R hR
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  have hη1 : 1 ≤ η := by dsimp [η] <;> linarith
  let E := Real.exp (η * M)
  have hE : 0 < E := Real.exp_pos _
  let δ := Real.exp (-η * M) / (4 * η)
  let A := E * η
  have hδ : 0 < δ := div_pos (Real.exp_pos _) (by positivity)
  have hA : 0 < A := mul_pos hE hη
  have hcancel : E * Real.exp (-η * M) = 1 := by
    dsimp [E]
    rw [← Real.exp_add, show η * M + -η * M = 0 by ring, Real.exp_zero]
  have hAδ : A * δ = 1 / 4 := by
    dsimp [A, δ]
    calc
      E * η * (Real.exp (-η * M) / (4 * η)) =
          (E * Real.exp (-η * M)) / 4 := by field_simp [hη.ne']
      _ = 1 / 4 := by rw [hcancel]
  have hδid : 2 * η * δ = Real.exp (-η * M) / 2 := by
    dsimp [δ]
    field_simp [hη.ne']
    ring
  refine ⟨δ, A, hδ, hA, hAδ.le, ?_⟩
  intro L hL q g G hG hGδ hq hg v₀ hv₀
  have hsmall : η * ‖v₀‖ + G ≤ Real.exp (-η * M) := by
    calc
      η * ‖v₀‖ + G ≤ η * δ + δ := add_le_add
        (mul_le_mul_of_nonneg_left hv₀ hη.le) hGδ
      _ ≤ 2 * η * δ := by nlinarith [mul_le_mul_of_nonneg_right hη1 hδ.le]
      _ = Real.exp (-η * M) / 2 := hδid
      _ ≤ Real.exp (-η * M) := by linarith [Real.exp_pos (-η * M)]
  obtain ⟨v, hv, hvbound, _⟩ := hexists L M hL hM q g v₀ G hG hq hg hsmall
  have hlinear : ‖v‖ ≤ A * (‖v₀‖ + G) := by
    apply hvbound.trans
    change E * (η * ‖v₀‖ + G) ≤ E * η * (‖v₀‖ + G)
    nlinarith [mul_nonneg (mul_nonneg hE.le (sub_nonneg.mpr hη1)) hG]
  have hhalf : ‖v‖ ≤ 1 / 2 := by
    calc
      ‖v‖ ≤ A * (‖v₀‖ + G) := hlinear
      _ ≤ A * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hv₀ hGδ) hA.le
      _ = 1 / 2 := by nlinarith [hAδ]
  exact ⟨v, hv, hlinear, hhalf⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStepLipschitz
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Lipschitz remainder after a fixed nonlinear step

Subtracting the homogeneous linearized difference leaves only the difference
of the quadratic sources.  The resulting constant depends on the fixed step
length and profile bound, and is uniform in the starting torus radius.
-/

open Set

namespace DefocusingNLS

theorem exists_expandingNonlinearStep_difference_error (a b k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hM : 0 ≤ M)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L)
      (q g u v w : C(Icc (0 : ℝ) M, FourierL2)) (u₀ v₀ : FourierL2) (d : ℝ),
      0 ≤ d → d ≤ 1 → (∀ t, ‖q t‖ ≤ R) → (∀ t, ‖u t‖ ≤ d) → (∀ t, ‖v t‖ ≤ d) →
      u = expandingPicard a b k L M ha hk hL hM
        (expandingPerturbationReaction a k L M ha ha1 hk hL m q g) u₀ u →
      v = expandingPicard a b k L M ha hk hL hM
        (expandingPerturbationReaction a k L M ha ha1 hk hL m q g) v₀ v →
      (∀ t : Icc (0 : ℝ) M, w t =
        expandingFreeStep a b k L t ha hk hL t.2.1 (u₀ - v₀) +
          expandingDuhamel a b k L ha hk hL t
            (expandingReactionHistory M hM
              (expandingProfileReaction a k M ha ha1 hk m (expandingRadiusCurve L M hL) q 0) w)) →
      dist (u - v) w ≤ C * d * dist u₀ v₀ := by
  obtain ⟨A, hA, hresponse⟩ := exists_expandingProfile_response_bound a b k ha ha1 hk m R hR
  obtain ⟨B, hB, hreaction⟩ := exists_expandingPerturbationReaction_local_lipschitz
    a k ha ha1 hk m R hR
  obtain ⟨D, hD, hsource⟩ := exists_expandingPerturbationSource_lipschitz a k ha ha1 hk m R hR
  let C := Real.exp ((A + 1) * M) * (2 * D) * (Real.exp ((B + 1) * M) * (B + 1))
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  intro L hL q g u v w u₀ v₀ d hd hd1 hq hu_bound hv_bound hu hv hw
  let F := expandingPerturbationReaction a k L M ha ha1 hk hL m q g
  have hdist : dist u v ≤ Real.exp ((B + 1) * M) * ((B + 1) * dist u₀ v₀) :=
    expandingMild_finiteSlab_local_data_bound a b k L M ha hk hL hM F u₀ v₀ B hB u v
      (fun t => hreaction L M hL q g hq t (u t) (v t)
        ((hu_bound t).trans hd1) ((hv_bound t).trans hd1)) hu hv
  let r := expandingPerturbationSource a k L M ha ha1 hk hL m q g u -
    expandingPerturbationSource a k L M ha ha1 hk hL m q g v
  let G := (2 * D * d) * dist u v
  have hG : 0 ≤ G := by dsimp [G] <;> positivity
  have hr : ∀ t, ‖r t‖ ≤ G := by
    intro t
    exact hsource L M hL q g u v d hd hd1 hq hu_bound hv_bound t
  have hp := hresponse L M hL hM q r (u₀ - v₀) G hG hq hr (u - v) w
    (expandingPerturbation_difference_linear_mild a b k L M ha ha1 hk hL hM m
      q g u v u₀ v₀ hu hv) hw
  calc
    dist (u - v) w ≤ Real.exp ((A + 1) * M) * G := hp
    _ ≤ Real.exp ((A + 1) * M) *
        ((2 * D * d) * (Real.exp ((B + 1) * M) * ((B + 1) * dist u₀ v₀))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hdist (by positivity)) (Real.exp_pos _).le
    _ = C * d * dist u₀ v₀ := by dsimp [C] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStepMap
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonlinear endpoint map and its small Lipschitz remainder

For a bounded profile and small forcing, this constructs the nonlinear
step map on one uniform initial-data ball. Its linear part is the actual
profile-linearized evolution, with the quantitative remainder estimates
required in the manuscript's nonlinear iteration.
-/

open Set

namespace DefocusingNLS

theorem exists_expandingNonlinear_stepMap (a b k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hM : 0 ≤ M)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (L : ℝ) (hL : 1 ≤ L)
      (q g : C(Icc (0 : ℝ) M, FourierL2)) (G : ℝ),
      0 ≤ G → G ≤ δ → (hq : ∀ t, ‖q t‖ ≤ R) → (∀ t, ‖g t‖ ≤ G) →
      ∃ (V : {f : FourierL2 // ‖f‖ ≤ δ} → C(Icc (0 : ℝ) M, FourierL2))
        (h : {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2),
        (∀ f, V f = expandingPicard a b k L M ha hk hL hM
          (expandingPerturbationReaction a k L M ha ha1 hk hL m q g) f.1 (V f)) ∧
        (∀ f, ‖V f‖ ≤ C * (‖f.1‖ + G)) ∧
        (∀ f, V f ⟨M, hM, le_rfl⟩ =
          expandingProfileTrajectory a b k L M ha ha1 hk hL hM m R hR q hq f.1
            ⟨M, hM, le_rfl⟩ + h f) ∧
        (∀ z, z.1 = 0 → ‖h z‖ ≤ C * G) ∧
        (∀ (d : ℝ), 0 < d → d ≤ δ → ∀ f j,
          ‖f.1‖ ≤ d → ‖j.1‖ ≤ d → ‖h f - h j‖ ≤ C * (d + G) * ‖f.1 - j.1‖) := by
  obtain ⟨δ, A, hδ, hA, hAδ, hexists⟩ :=
    exists_expandingPerturbation_step_radius a b k M ha ha1 hk hM m R hR
  obtain ⟨B, hB, herror⟩ := exists_expandingNonlinearStep_difference_error
    a b k M ha ha1 hk hM m R hR
  let C := A + B * A
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hAC : A ≤ C := by dsimp [C] <;> nlinarith [mul_nonneg hB hA.le]
  have hBC : B * A ≤ C := by dsimp [C] <;> linarith
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro L hL q g G hG hGδ hq hg
  choose V hV hV_bound hV_half using
    (fun f : {f : FourierL2 // ‖f‖ ≤ δ} => hexists L hL q g G hG hGδ hq hg f.1 f.2)
  let S := expandingProfileTrajectory a b k L M ha ha1 hk hL hM m R hR q hq
  let h : {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2 :=
    fun f => V f ⟨M, hM, le_rfl⟩ - S f.1 ⟨M, hM, le_rfl⟩
  refine ⟨V, h, hV, ?_, ?_, ?_, ?_⟩
  · intro f
    exact (hV_bound f).trans (mul_le_mul_of_nonneg_right hAC (by positivity))
  · intro f
    dsimp [h, S]
    abel
  · intro z hz0
    have hz : S z.1 = 0 := by
      rw [hz0]
      exact expandingProfileTrajectory_zero a b k L M ha ha1 hk hL hM m R hR q hq
    change ‖V z ⟨M, hM, le_rfl⟩ - S z.1 ⟨M, hM, le_rfl⟩‖ ≤ C * G
    rw [hz]
    simp only [ContinuousMap.zero_apply, sub_zero]
    apply (ContinuousMap.norm_coe_le_norm (V z) _).trans
    exact (hV_bound z).trans (by
      simpa only [hz0, norm_zero, zero_add] using
        mul_le_mul_of_nonneg_right hAC hG)
  · intro d hd hdδ f j hf hj
    let D := A * (d + G)
    have hD : 0 ≤ D := by dsimp [D] <;> positivity
    have hD1 : D ≤ 1 := by
      have hl := mul_le_mul_of_nonneg_left (add_le_add hdδ hGδ) hA.le
      dsimp [D]
      nlinarith
    have hf_bound : ∀ t, ‖V f t‖ ≤ D := by
      intro t
      exact (ContinuousMap.norm_coe_le_norm (V f) t).trans
        ((hV_bound f).trans (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) hA.le))
    have hj_bound : ∀ t, ‖V j t‖ ≤ D := by
      intro t
      exact (ContinuousMap.norm_coe_le_norm (V j) t).trans
        ((hV_bound j).trans (mul_le_mul_of_nonneg_left (add_le_add hj le_rfl) hA.le))
    have hb := herror L hL q g (V f) (V j) (S (f.1 - j.1)) f.1 j.1 D hD hD1
      hq hf_bound hj_bound (hV f) (hV j)
      (expandingProfileTrajectory_eq a b k L M ha ha1 hk hL hM m R hR q hq (f.1 - j.1))
    have he : h f - h j = (V f - V j) ⟨M, hM, le_rfl⟩ -
        S (f.1 - j.1) ⟨M, hM, le_rfl⟩ := by
      dsimp [h, S]
      rw [expandingProfileTrajectory_sub]
      simp only [ContinuousMap.sub_apply]
      abel
    rw [he, ← dist_eq_norm]
    apply (ContinuousMap.dist_apply_le_dist (f := V f - V j) (g := S (f.1 - j.1)) _).trans
    apply hb.trans
    rw [dist_eq_norm]
    dsimp [D]
    calc
      B * (A * (d + G)) * ‖f.1 - j.1‖ = (B * A) * ((d + G) * ‖f.1 - j.1‖) := by ring
      _ ≤ C * ((d + G) * ‖f.1 - j.1‖) := mul_le_mul_of_nonneg_right hBC
        (mul_nonneg (add_nonneg hd.le hG) (norm_nonneg (f.1 - j.1)))
      _ = C * (d + G) * ‖f.1 - j.1‖ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingStepMapContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous nonlinear endpoint map with its quantitative remainder

This combines the exact nonlinear-step estimates and parameter continuity
for the same selected trajectories.  Shrinking the input ball keeps every
selected trajectory inside the fixed state ball used by the local theory.
-/

open Set

universe u

namespace DefocusingNLS

attribute [local irreducible] expandingPicard expandingPerturbationReaction
  expandingProfileTrajectory

theorem exists_expandingNonlinear_stepMap_continuous
    (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (P : Type u) [TopologicalSpace P], ∀
      (L : P → {L : ℝ // 1 ≤ L}) (q g : P → C(Icc (0 : ℝ) T, FourierL2)) (G : P → ℝ),
      Continuous L → Continuous q → Continuous g → (∀ p, 0 ≤ G p) → (∀ p, G p ≤ δ) →
      (hq : ∀ p t, ‖q p t‖ ≤ R) → (∀ p t, ‖g p t‖ ≤ G p) →
      ∃ (V : P × {f : FourierL2 // ‖f‖ ≤ δ} → C(Icc (0 : ℝ) T, FourierL2))
        (h : P × {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2),
        Continuous V ∧ Continuous h ∧
        (∀ z, V z = expandingPicard a b k (L z.1).1 T ha hk (L z.1).2 hT
          (expandingPerturbationReaction a k (L z.1).1 T ha ha1 hk (L z.1).2 m
            (q z.1) (g z.1)) z.2.1 (V z)) ∧
        (∀ z, ‖V z‖ ≤ C * (‖z.2.1‖ + G z.1)) ∧
        (∀ z, V z ⟨T, hT, le_rfl⟩ =
          expandingProfileTrajectory a b k (L z.1).1 T ha ha1 hk (L z.1).2 hT
            m R hR (q z.1) (hq z.1) z.2.1 ⟨T, hT, le_rfl⟩ + h z) ∧
        (∀ z, z.2.1 = 0 → ‖h z‖ ≤ C * G z.1) ∧
        (∀ d : ℝ, 0 < d → d ≤ δ → ∀ p f j, ‖f.1‖ ≤ d → ‖j.1‖ ≤ d →
          ‖h (p, f) - h (p, j)‖ ≤ C * (d + G p) * ‖f.1 - j.1‖) := by
  obtain ⟨δ₀, C, hδ₀, hC, hstep⟩ :=
    exists_expandingNonlinear_stepMap a b k T ha ha1 hk hT m R hR
  let δ := min δ₀ (1 / (4 * C))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have hCδ : C * δ ≤ 1 / 4 := by
    calc
      C * δ ≤ C * (1 / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 4 := by field_simp [hC.ne']
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro P inst L q g G hL hq hg hG hGδ hqb hgb
  choose V₀ h₀ hV₀ hVbound₀ hEnd₀ hZero₀ hLip₀ using
    (fun p => hstep (L p).1 (L p).2 (q p) (g p) (G p) (hG p)
      ((hGδ p).trans hδle) (hqb p) (hgb p))
  let lift : {f : FourierL2 // ‖f‖ ≤ δ} → {f : FourierL2 // ‖f‖ ≤ δ₀} :=
    fun f => ⟨f.1, f.2.trans hδle⟩
  let V : P × {f : FourierL2 // ‖f‖ ≤ δ} → C(Icc (0 : ℝ) T, FourierL2) :=
    fun z => V₀ z.1 (lift z.2)
  let h : P × {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2 :=
    fun z => h₀ z.1 (lift z.2)
  have hV z : V z = expandingPicard a b k (L z.1).1 T ha hk (L z.1).2 hT
      (expandingPerturbationReaction a k (L z.1).1 T ha ha1 hk (L z.1).2 m
        (q z.1) (g z.1)) z.2.1 (V z) := hV₀ z.1 (lift z.2)
  have hVbound z : ‖V z‖ ≤ C * (‖z.2.1‖ + G z.1) := hVbound₀ z.1 (lift z.2)
  have hsmall z : ‖V z‖ ≤ 1 := by
    apply (hVbound z).trans
    have he := mul_le_mul_of_nonneg_left (add_le_add z.2.2 (hGδ z.1)) hC.le
    nlinarith
  have hu₀ : Continuous (fun z : P × {f : FourierL2 // ‖f‖ ≤ δ} => z.2.1) :=
    continuous_subtype_val.comp continuous_snd
  have hcV : Continuous V := continuous_expandingPerturbation_family
    (P := P × {f : FourierL2 // ‖f‖ ≤ δ}) a b k T R
    ha ha1 hk hT m hR (fun z => L z.1) (hL.comp continuous_fst)
    (fun z => q z.1) (fun z => g z.1) (hq.comp continuous_fst) (hg.comp continuous_fst)
    (fun z => hqb z.1) (fun z => z.2.1) hu₀ V hV hsmall
  have he (z : P × {f : FourierL2 // ‖f‖ ≤ δ}) : h z = V z ⟨T, hT, le_rfl⟩ -
      expandingProfileTrajectory a b k (L z.1).1 T ha ha1 hk (L z.1).2 hT m R hR
        (q z.1) (hqb z.1) z.2.1 ⟨T, hT, le_rfl⟩ := by
    have hz := hEnd₀ z.1 (lift z.2)
    change V z ⟨T, hT, le_rfl⟩ = _ + h z at hz
    rw [hz]
    abel
  have hch : Continuous h := by
    have hc := continuous_expandingStepRemainder_family
      (P := P × {f : FourierL2 // ‖f‖ ≤ δ}) a b k T R ha ha1 hk hT m hR
      (fun z => L z.1) (hL.comp continuous_fst) (fun z => q z.1) (fun z => g z.1)
      (hq.comp continuous_fst) (hg.comp continuous_fst) (fun z => hqb z.1)
      (fun z => z.2.1) hu₀ V hV hsmall
    exact (funext he) ▸ hc
  refine ⟨V, h, hcV, hch, hV, hVbound, ?_, ?_, ?_⟩
  · intro z
    exact hEnd₀ z.1 (lift z.2)
  · intro z hz
    exact hZero₀ z.1 (lift z.2) hz
  · intro d hd hdδ p f j hf hj
    exact hLip₀ p d hd (hdδ.trans hδle) (lift f) (lift j) hf hj

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalInjective
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

/-- Equality of inverse Fourier transforms determines integrable Fourier data. -/
theorem inverseRadianFourier_injective_ae {f g : E → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (h : inverseRadianFourier f = inverseRadianFourier g) : f =ᵐ[volume] g := by
  have hz : f - g =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_inverseRadian_zero (hf.sub hg)
    intro y
    have he : inverseRadianFourier (f - g) =
        inverseRadianFourier f - inverseRadianFourier g := by
      have hn := inverseRadianFourier_smul (-1) g
      have ha := inverseRadianFourier_add hf (hg.smul (-1 : ℂ))
      simpa only [neg_one_smul, sub_eq_add_neg] using ha.trans
        (congrArg (fun F => inverseRadianFourier f + F) hn)
    rw [he, h, sub_self]
    rfl
  filter_upwards [hz] with ξ hξ
  exact sub_eq_zero.mp hξ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

theorem homogeneousComplexCoordinates_first (z : H × H) :
    homogeneousComplexReal a k ha ha1 hk z +
      Complex.I • homogeneousComplexImag a k ha ha1 hk z = z.1 := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply, smul_smul]
  have hc : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    norm_num [div_eq_mul_inv, ← mul_assoc]
  rw [hc]
  match_scalars <;> norm_num

theorem homogeneousComplexCoordinates_second (z : H × H) :
    J (homogeneousComplexReal a k ha ha1 hk z) +
      Complex.I • J (homogeneousComplexImag a k ha ha1 hk z) = z.2 := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply,
    homogeneousConjugation_complex_smul, map_add, map_sub, homogeneousConjugation_involutive]
  simp only [smul_smul]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  match_scalars <;>
    simp only [map_div₀, map_neg, Complex.conj_I, map_one, htwo] <;> ring_nf <;> norm_num

theorem homogeneousComplexImag_norm_le (z : H × H) :
    ‖homogeneousComplexImag a k ha ha1 hk z‖ ≤ ‖z‖ := by
  rw [homogeneousComplexImag_apply, norm_smul]
  have hc : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hc]
  have he := norm_sub_le z.1 (J z.2)
  rw [homogeneousConjugation_norm] at he
  nlinarith [norm_fst_le z, norm_snd_le z]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

theorem homogeneousComplexification_imag (T : H →L[ℝ] H) (z : H × H) :
    Y (homogeneousComplexification a k ha ha1 hk T z) = T (Y z) := by
  simp only [homogeneousComplexImag_apply, homogeneousComplexification_apply,
    homogeneousConjugation_complex_smul, map_add, homogeneousConjugation_involutive,
    Complex.conj_I, smul_add, smul_sub, smul_smul]
  match_scalars
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

@[simp] theorem homogeneousComplexification_id :
    homogeneousComplexification a k ha ha1 hk (ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℂ (H × H) := by
  apply ContinuousLinearMap.ext
  intro z
  change (X z + Complex.I • Y z, J (X z) + Complex.I • J (Y z)) = z
  apply Prod.ext
  · exact homogeneousComplexCoordinates_first a k ha ha1 hk z
  · exact homogeneousComplexCoordinates_second a k ha ha1 hk z

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamelRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact whole-space restart and real linearity of the Duhamel operator -/

open MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

/-- Splitting the integral gives restart at every real pair of times. -/
theorem homogeneousDuhamel_restart (a b k s t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    homogeneousDuhamel a b k ha ha1 hk (s + t) r =
      homogeneousFreeOperator a b k t ha ha1 hk (homogeneousDuhamel a b k ha ha1 hk s r) +
        homogeneousDuhamel a b k ha ha1 hk t (fun u => r (s + u)) := by
  let F := fun τ => homogeneousFreeOperator a b k (s + t - τ) ha ha1 hk (r τ)
  have hc : Continuous F := continuous_homogeneousKernel a b k (s + t) ha ha1 hk r hr
  have hfirst : (∫ τ in 0..s, F τ) =
      homogeneousFreeOperator a b k t ha ha1 hk (homogeneousDuhamel a b k ha ha1 hk s r) := by
    rw [homogeneousDuhamel, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_homogeneousKernel a b k s ha ha1 hk r hr).intervalIntegrable 0 s)]
    apply intervalIntegral.integral_congr
    intro τ _
    change homogeneousFreeOperator a b k (s + t - τ) ha ha1 hk (r τ) =
      homogeneousFreeOperator a b k t ha ha1 hk
        (homogeneousFreeOperator a b k (s - τ) ha ha1 hk (r τ))
    rw [← homogeneousFreeOperator_add]
    congr 2
    ring
  have hsecond : (∫ τ in s..s + t, F τ) =
      homogeneousDuhamel a b k ha ha1 hk t (fun u => r (s + u)) := by
    have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := t) F s
    simp only [add_zero] at hshift
    rw [← hshift, homogeneousDuhamel]
    apply intervalIntegral.integral_congr
    intro τ _
    change homogeneousFreeOperator a b k (s + t - (s + τ)) ha ha1 hk (r (s + τ)) = _
    congr 2
    ring
  rw [homogeneousDuhamel, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s + t)), hfirst, hsecond]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedFlow
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem continuous_homogeneousLinearizedPropagator_apply :
    Continuous (fun p : Icc (0 : ℝ) T × HomogeneousY a k =>
      homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q p.2 p.1) := by
  exact continuous_eval.comp
    (((homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q).continuous.comp
      continuous_snd).prodMk continuous_fst)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restart for the actual whole-space profile linearization

Splitting the Duhamel integral proves the autonomous restart identity on
finite slabs. The same physical potential is used on both sides.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem homogeneousDuhamel_congr_on (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : 0 ≤ t)
    (r q : ℝ → HomogeneousY a k) (hrq : EqOn r q (Icc 0 t)) :
    homogeneousDuhamel a b k ha ha1 hk t r =
      homogeneousDuhamel a b k ha ha1 hk t q := by
  unfold homogeneousDuhamel
  apply intervalIntegral.integral_congr
  intro s hs
  change homogeneousFreeOperator a b k (t - s) ha ha1 hk (r s) =
    homogeneousFreeOperator a b k (t - s) ha ha1 hk (q s)
  rw [hrq (by simpa only [uIcc_of_le ht] using hs)]

theorem homogeneousLinearizedTrajectory_restrict
    (a b k S T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hS : 0 ≤ S) (hST : S ≤ T) (m : ℕ) (q u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) S) :
    homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
        ⟨t, t.2.1, t.2.2.trans hST⟩ =
      homogeneousLinearizedTrajectory a b k S ha ha1 hk hS m q u₀ t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let u := homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
  let v : C(Icc (0 : ℝ) S, HomogeneousY a k) :=
    { toFun := fun s => u ⟨s, s.2.1, s.2.2.trans hST⟩
      continuous_toFun := u.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hv : ∀ s : Icc (0 : ℝ) S,
      v s = homogeneousFreeOperator a b k s ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
    intro s
    have heq : homogeneousDuhamel a b k ha ha1 hk s
        (homogeneousPotentialHistory T (hS.trans hST) B u) =
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
      apply homogeneousDuhamel_congr_on a b k s ha ha1 hk s.2.1
      intro τ hτ
      have hτS : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτS.2.trans hST⟩
      change B (u (projIcc 0 T (hS.trans hST) τ)) = B (v (projIcc 0 S hS τ))
      rw [projIcc_of_mem _ hτT, projIcc_of_mem _ hτS]
      rfl
    exact (homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk (hS.trans hST)
      m q u₀ ⟨s, s.2.1, s.2.2.trans hST⟩).trans
        (congrArg (fun w => homogeneousFreeOperator a b k s ha ha1 hk u₀ + w) heq)
  have heq := homogeneousLinearizedTrajectory_unique a b k S ha ha1 hk hS m q u₀ v hv
  exact congrArg (fun w : C(Icc (0 : ℝ) S, HomogeneousY a k) => w t) heq

theorem homogeneousLinearizedTrajectory_restart
    (a b k S T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (m : ℕ) (q u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) T) :
    homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
        ⟨S + t, add_nonneg hS t.2.1, add_le_add le_rfl t.2.2⟩ =
      homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q
        (homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
          ⟨S, hS, le_add_of_nonneg_right hT⟩) t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let u := homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
  let v : C(Icc (0 : ℝ) T, HomogeneousY a k) :=
    { toFun := fun s => u ⟨S + s, add_nonneg hS s.2.1, add_le_add le_rfl s.2.2⟩
      continuous_toFun := u.continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _) }
  let r := homogeneousPotentialHistory (S + T) (add_nonneg hS hT) B u
  have hr : Continuous r := continuous_homogeneousPotentialHistory _ _ _ _
  have hv : ∀ s : Icc (0 : ℝ) T,
      v s = homogeneousFreeOperator a b k s ha ha1 hk
        (u ⟨S, hS, le_add_of_nonneg_right hT⟩) +
          homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
    intro s
    have hfree : homogeneousFreeOperator a b k (S + s) ha ha1 hk u₀ =
        homogeneousFreeOperator a b k s ha ha1 hk
          (homogeneousFreeOperator a b k S ha ha1 hk u₀) := by
      rw [add_comm S (s : ℝ), homogeneousFreeOperator_add]
    have hduh : homogeneousDuhamel a b k ha ha1 hk s (fun τ => r (S + τ)) =
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
      apply homogeneousDuhamel_congr_on a b k s ha ha1 hk s.2.1
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hSτ : S + τ ∈ Icc 0 (S + T) :=
        ⟨add_nonneg hS hτ.1, add_le_add le_rfl hτT.2⟩
      change B (u (projIcc 0 (S + T) (add_nonneg hS hT) (S + τ))) =
        B (v (projIcc 0 T hT τ))
      rw [projIcc_of_mem _ hSτ, projIcc_of_mem _ hτT]
      rfl
    calc
      v s = homogeneousFreeOperator a b k (S + s) ha ha1 hk u₀ +
          homogeneousDuhamel a b k ha ha1 hk (S + s) r :=
        homogeneousLinearizedTrajectory_eq a b k (S + T) ha ha1 hk
          (add_nonneg hS hT) m q u₀ _
      _ = homogeneousFreeOperator a b k s ha ha1 hk
          (homogeneousFreeOperator a b k S ha ha1 hk u₀ +
            homogeneousDuhamel a b k ha ha1 hk S r) +
          homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
        rw [hfree, homogeneousDuhamel_restart a b k S s ha ha1 hk r hr, hduh, map_add]
        abel
      _ = _ := by
        rw [← homogeneousLinearizedTrajectory_eq a b k (S + T) ha ha1 hk
          (add_nonneg hS hT) m q u₀ ⟨S, hS, le_add_of_nonneg_right hT⟩]
  have heq := homogeneousLinearizedTrajectory_unique a b k T ha ha1 hk hT m q
    (u ⟨S, hS, le_add_of_nonneg_right hT⟩) v hv
  exact congrArg (fun w : C(Icc (0 : ℝ) T, HomogeneousY a k) => w t) heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneousLinearizedStep_eq_slab (T : ℝ) (hT : 0 ≤ T)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ T) (f : HomogeneousY a k) :
    homogeneousLinearizedStep a b k ha ha1 hk m q t f =
      homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q f ⟨t, t.2, ht⟩ := by
  symm
  exact homogeneousLinearizedTrajectory_restrict a b k t T ha ha1 hk t.2 ht m q f
    ⟨t, t.2, le_rfl⟩

theorem homogeneousLinearizedStep_add (s t : ℝ≥0) :
    homogeneousLinearizedStep a b k ha ha1 hk m q (s + t) =
      (homogeneousLinearizedStep a b k ha ha1 hk m q t).comp
        (homogeneousLinearizedStep a b k ha ha1 hk m q s) := by
  apply ContinuousLinearMap.ext
  intro f
  have hr := homogeneousLinearizedTrajectory_restart a b k s t ha ha1 hk s.2 t.2 m q f
    ⟨t, t.2, le_rfl⟩
  have hs := homogeneousLinearizedTrajectory_restrict a b k s (s + t) ha ha1 hk s.2
    (le_add_of_nonneg_right t.2) m q f ⟨s, s.2, le_rfl⟩
  change homogeneousLinearizedTrajectory a b k (s + t) ha ha1 hk (add_nonneg s.2 t.2)
    m q f ⟨s + t, add_nonneg s.2 t.2, le_rfl⟩ =
      homogeneousLinearizedTrajectory a b k t ha ha1 hk t.2 m q
        (homogeneousLinearizedTrajectory a b k s ha ha1 hk s.2 m q f
          ⟨s, s.2, le_rfl⟩) ⟨t, t.2, le_rfl⟩
  exact hr.trans (congrArg (fun v => homogeneousLinearizedTrajectory a b k t ha ha1 hk
    t.2 m q v ⟨t, t.2, le_rfl⟩) hs)

theorem continuous_homogeneousLinearizedStep_apply :
    Continuous (fun p : ℝ≥0 × HomogeneousY a k =>
      homogeneousLinearizedStep a b k ha ha1 hk m q p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T : ℝ := p.1 + 1
  have hT : 0 ≤ T := by dsimp only [T] <;> positivity
  let g := fun z : ℝ≥0 × HomogeneousY a k =>
    homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q z.2
      (projIcc 0 T hT z.1)
  have hg : Continuous g :=
    (continuous_homogeneousLinearizedPropagator_apply a b k T ha ha1 hk hT m q).comp
      ((((continuous_projIcc (h := hT)).comp (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd)
  apply hg.continuousAt.congr_of_eventuallyEq
  have hp : (p.1 : ℝ) < T := by dsimp only [T] <;> linarith
  have htime : Tendsto (fun z : ℝ≥0 × HomogeneousY a k => (z.1 : ℝ)) (𝓝 p)
      (𝓝 (p.1 : ℝ)) := (continuous_subtype_val.comp continuous_fst).continuousAt
  filter_upwards [htime.eventually (gt_mem_nhds hp)] with z hz
  rw [homogeneousLinearizedStep_eq_slab a b k ha ha1 hk m q T hT z.1 hz.le]
  change _ = homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q z.2
    (projIcc 0 T hT z.1)
  congr 1
  exact (projIcc_of_mem hT ⟨z.1.2, hz.le⟩).symm

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

@[simp] theorem homogeneousComplexLinearizedStep_zero :
    homogeneousComplexLinearizedStep a b k ha ha1 hk m q 0 =
      ContinuousLinearMap.id ℂ (H × H) := by
  rw [homogeneousComplexLinearizedStep, homogeneousLinearizedStep_zero,
    homogeneousComplexification_id]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorEigenvector
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Generator eigenvectors and the contour radius

The exponential representation identifies generator eigenvectors with step
multipliers and converts their modulus into a real-part estimate.
-/

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem operator_exp_apply_of_eigenvector (G : E →L[ℂ] E) (lam : ℂ) (u : E)
    (hu : G u = lam • u) : NormedSpace.exp G u = Complex.exp lam • u := by
  have hp (n : ℕ) : (G ^ n) u = lam ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hu]
        simp only [smul_smul, pow_succ, mul_comm]
  have hs := (ContinuousLinearMap.apply ℂ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam).smul_const u
  have he : NormedSpace.exp G u = NormedSpace.exp lam • u := by
    apply HasSum.unique hs
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    ext n
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      hp, smul_smul, smul_eq_mul]
  simpa only [← Complex.exp_eq_exp_ℂ] using he

theorem real_smul_operator_exp_apply_of_eigenvector (G : E →L[ℂ] E)
    (lam : ℂ) (u : E) (hu : G u = lam • u) (t : ℝ) :
    NormedSpace.exp (t • G) u = Complex.exp ((t : ℂ) * lam) • u := by
  apply operator_exp_apply_of_eigenvector
  rw [smul_apply, hu, ← smul_assoc, Complex.real_smul]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Derivative symbols for the manuscript's radian Fourier transform -/

open scoped SchwartzMap FourierTransform RealInnerProductSpace Laplacian LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_laplacian (ψ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (Δ ψ) ξ = -((‖ξ‖ ^ 2 : ℝ) : ℂ) * radianFourierKernel ψ ξ := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin 12) ℝ)]
  change radianFourierCLM (∑ j : Fin 12,
    ∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j}
      (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j} ψ)) ξ = _
  rw [map_sum]
  simp only [sum_apply]
  change (∑ j : Fin 12, radianFourierKernel
    (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j}
      (∂_{(EuclideanSpace.basisFun (Fin 12) ℝ) j} ψ)) ξ) = _
  simp_rw [radianFourierKernel_lineDeriv]
  have hterm (j : Fin 12) :
      (inner ℝ ξ ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) * Complex.I *
        ((inner ℝ ξ ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) * Complex.I *
          radianFourierKernel ψ ξ) =
      -((inner ℝ ξ ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) ^ 2) *
        radianFourierKernel ψ ξ := by
    calc
      _ = (Complex.I ^ 2) * (inner ℝ ξ ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) ^ 2 *
          radianFourierKernel ψ ξ := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  have hs : (∑ j : Fin 12, (inner ℝ ξ ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) ^ 2) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (EuclideanSpace.basisFun (Fin 12) ℝ).sum_sq_inner_left ξ
  rw [hs]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDilationJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical Schwartz dilation and bounded scale ratios

The annulus immediately outside radius L has radius at most 2L.  Its extra
scale ratio lies in [1,2], where finite weighted jets remain uniformly bounded.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzPhysicalDilation_comp (a R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (ψ : 𝓢(E, ℂ)) :
    schwartzPhysicalDilation a R hR (schwartzPhysicalDilation a S hS ψ) =
      schwartzPhysicalDilation a (R * S) (mul_pos hR hS) ψ := by
  ext x
  simp only [schwartzPhysicalDilation_apply]
  have harg : S⁻¹ • (R⁻¹ • x) = (R * S)⁻¹ • x := by
    rw [smul_smul, mul_inv_rev]
  rw [harg, Real.mul_rpow hR.le hS.le, Complex.ofReal_mul]
  ring

theorem schwartzPhysicalDilation_jet_norm (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hR ψ) x‖ =
      R ^ (-2 * a) * (R⁻¹) ^ n * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun y : E => ψ (R⁻¹ • y)) :=
    ψ.smooth'.comp (contDiff_id.const_smul R⁻¹)
  have hf : (schwartzPhysicalDilation a R hR ψ : E → ℂ) =
      fun y => (R ^ (-2 * a) : ℝ) • ψ (R⁻¹ • y) := by
    funext y
    simp only [schwartzPhysicalDilation_apply, Complex.real_smul]
  have hd : iteratedFDeriv ℝ n (fun y : E => ψ (R⁻¹ • y)) =
      fun y => (R⁻¹) ^ n • iteratedFDeriv ℝ n ψ (R⁻¹ • y) := by
    simpa only using! iteratedFDeriv_comp_const_smul R⁻¹ (ψ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  rw [hf, iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt), hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  ring

theorem schwartzPhysicalDilation_boundedRatio_jets (a R D : ℝ)
    (ha : 0 < a) (hR : 1 ≤ R) (hR2 : R ≤ 2) (_hD : 0 ≤ D)
    (ψ : 𝓢(E, ℂ)) (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R (by linarith) ψ) x‖ ≤
        2 ^ N * D := by
  have hRp : 0 < R := by linarith
  have hc : R ^ (-2 * a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hi : (R⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity)
    ((inv_le_one₀ hRp).mpr hR)
  have hderiv : ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hRp ψ) x‖ ≤
      ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
    rw [schwartzPhysicalDilation_jet_norm]
    have hfac : R ^ (-2 * a) * (R⁻¹) ^ n ≤ 1 := by
      exact (mul_le_mul hc hi (by positivity) (by norm_num)).trans_eq (one_mul _)
    exact mul_le_of_le_one_left (norm_nonneg _) hfac
  have hnorm : ‖x‖ = R * ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
      ← mul_assoc, mul_inv_cancel₀ hRp.ne', one_mul]
  have hweight : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [hnorm]
    nlinarith [norm_nonneg (R⁻¹ • x)]
  calc
    _ ≤ (2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N) * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ :=
      mul_le_mul hweight hderiv (norm_nonneg _) (by positivity)
    _ = 2 ^ N * ((1 + ‖R⁻¹ • x‖) ^ N * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hjet n hn _) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzOuterAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outer annulus in the uniform cutoff estimate

The radius-R annulus with L ≤ R ≤ 2L is reduced to a bounded dilation at
effective period one.  This covers the final annulus in a dyadic decomposition.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_outerSchwartzDilation_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith) ψ))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro ψ D hD hjet L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  let σ := R / L
  have hσ : 1 ≤ σ := (le_div_iff₀ hLp).mpr (by simpa using hLR)
  have hσp : 0 < σ := by linarith
  have hσ2 : σ ≤ 2 := (div_le_iff₀ hLp).mpr hR2L
  let φ := schwartzPhysicalDilation a σ hσp ψ
  have hφ : ‖schwartzTorusSample a k 1 ha1 hk le_rfl (radianFourierKernel φ)‖ ≤
      C * (2 ^ N * D) :=
    hb φ (2 ^ N * D) (by positivity)
      (fun n hn x => schwartzPhysicalDilation_boundedRatio_jets a σ D ha hσ hσ2 hD
        ψ N hjet n hn x) 1 le_rfl
  have he : schwartzPhysicalDilation a R hRp ψ =
      schwartzPhysicalDilation a L hLp φ := by
    dsimp only [φ]
    rw [schwartzPhysicalDilation_comp]
    have hRσ : L * σ = R := by dsimp [σ]; field_simp
    simp only [hRσ]
  rw [he, radianFourierKernel_schwartzPhysicalDilation]
  have hs := schwartzTorusSample_homogeneousDilation_norm_le a k L L ha ha1 hk hL le_rfl
    (radianFourierKernel φ)
  simp only [div_self hLp.ne'] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hφ (Real.rpow_nonneg hLp.le _)).trans_eq
    (by ring))

theorem cutoffProfileAnnulus_outer_rescale (a R L : ℝ) (χ κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    cutoffProfileAnnulus a R L χ κ hκ Q hQ =
      schwartzScaledCutoff (R / (2 * L)) (schwartzDoubleScale χ)
        (homogeneousAnnulusPiece a R κ hκ Q hQ)
        (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) := by
  ext x
  change homogeneousAnnulusPiece a R κ hκ Q hQ x * χ ((R / L) • x) =
    homogeneousAnnulusPiece a R κ hκ Q hQ x *
      schwartzDoubleScale χ ((R / (2 * L)) • x)
  rw [schwartzDoubleScale_apply, smul_smul]
  have he : (2 : ℝ) * (R / (2 * L)) = R / L := by ring
  rw [he]

theorem exists_outerCutoffAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_outerSchwartzDilation_sampling_bound a k ha ha1 hk
  let B := schwartzCutoffJetConstant (schwartzDoubleScale χ) N
  let A := homogeneousAnnulusJetConstant a κ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg _ _
  have hA : 0 ≤ A := homogeneousAnnulusJetConstant_nonneg _ _ _
  refine ⟨N, C * B * A, mul_nonneg (mul_nonneg hC hB) hA, ?_⟩
  intro Q hQ D hD hsymbol L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  have hδp : 0 < R / (2 * L) := by positivity
  have hδ1 : R / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr hR2L
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤ B * (A * D) := by
    intro n hn x
    rw [cutoffProfileAnnulus_outer_rescale]
    exact schwartzScaledCutoff_jet_bound (R / (2 * L)) (A * D) hδp hδ1
      (mul_nonneg hA hD) (schwartzDoubleScale χ)
      (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  exact (hb (cutoffProfileAnnulus a R L χ κ hκ Q hQ) (B * (A * D))
    (mul_nonneg hB (mul_nonneg hA hD)) hjet L R hL hLR hR2L).trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzProfileSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform expanding-torus bound for the entire cutoff profile

Only finitely many symbol derivatives are required.  The proof includes the
compact core, all inner dyadic annuli, and the final outer annulus.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem outer_annulus_decay (a L R : ℝ) (ha : 0 < a)
    (hL : 0 < L) (hR : 0 < R) (hR2 : R ≤ 2 * L) :
    L ^ (-a) ≤ 2 ^ a * R ^ (-a) := by
  have hp : (R / L) ^ a ≤ (2 : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hL).mpr hR2) ha.le
  have he : (R / L) ^ a * R ^ (-a) = L ^ (-a) := by
    rw [Real.div_rpow hR.le hL.le, Real.rpow_neg hR.le, Real.rpow_neg hL.le]
    field_simp
  calc
    _ = (R / L) ^ a * R ^ (-a) := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _)

theorem exists_cutoffProfile_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ))‖ ≤ C := by
  obtain ⟨N₁, C₁, hC₁, hb₁⟩ := exists_cutoffProfileAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  obtain ⟨N₂, C₂, hC₂, hb₂⟩ := exists_outerCutoffAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  refine ⟨max N₁ N₂, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨C₀, hC₀, hcore⟩ := exists_schwartzCore_sampling_bound a k ha1 hk χ
    (profileCoreSchwartz Q hQ) (profileCoreSchwartz_hasCompactSupport Q hQ)
  let B := max C₁ (2 ^ a * C₂)
  have hB : 0 ≤ B := hC₁.trans (le_max_left _ _)
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 ^ (-a) : ℝ) := by
    have := lt_of_le_of_lt (le_abs_self (2 ^ (-a) : ℝ))
      (show |(2 ^ (-a) : ℝ)| < 1 by simpa only [Real.norm_eq_abs] using hr)
    linarith
  refine ⟨C₀ + B * D / (1 - 2 ^ (-a)), add_nonneg hC₀ (by positivity), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  let P := physicalSchwartzTorusSamplingLinear a k L ha1 hk hL
  let ψ : ℕ → 𝓢(E, ℂ) := fun j =>
    schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
      (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ)
  have hψ (j : ℕ) : ‖P (ψ j)‖ ≤ (B * D) * (2 ^ (-a) : ℝ) ^ j := by
    have hRp : 0 < (2 : ℝ) ^ j := by positivity
    have hR : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have he : ((2 : ℝ) ^ j) ^ (-a) = (2 ^ (-a) : ℝ) ^ j :=
      (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    by_cases hRL : (2 : ℝ) ^ j ≤ L
    · have h := hb₁ Q hQ D hD
        (fun n hn => hsymbol n (hn.trans (le_max_left _ _))) ((2 : ℝ) ^ j) L hR hRL
      change ‖P (ψ j)‖ ≤ C₁ * D * ((2 : ℝ) ^ j) ^ (-a) at h
      exact h.trans (by rw [he]; gcongr; exact le_max_left _ _)
    · by_cases hR2 : (2 : ℝ) ^ j ≤ 2 * L
      · have h := hb₂ Q hQ D hD
          (fun n hn => hsymbol n (hn.trans (le_max_right _ _))) L ((2 : ℝ) ^ j) hL
            (le_of_lt (lt_of_not_ge hRL)) hR2
        change ‖P (ψ j)‖ ≤ C₂ * D * L ^ (-a) at h
        calc
          _ ≤ C₂ * D * L ^ (-a) := h
          _ ≤ C₂ * D * (2 ^ a * ((2 : ℝ) ^ j) ^ (-a)) :=
            mul_le_mul_of_nonneg_left (outer_annulus_decay a L ((2 : ℝ) ^ j) ha hLp hRp hR2)
              (mul_nonneg hC₂ hD)
          _ = (2 ^ a * C₂) * D * ((2 : ℝ) ^ j) ^ (-a) := by ring
          _ ≤ B * D * ((2 : ℝ) ^ j) ^ (-a) := by gcongr; exact le_max_right _ _
          _ = _ := by rw [he]
      · have hz : ψ j = 0 := cutoffProfileAnnulus_zero_of_large_radius a ((2 : ℝ) ^ j) L
          hLp (le_of_lt (lt_of_not_ge hR2)) χ hχzero Q hQ
        rw [hz, map_zero, norm_zero]
        positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  have hs : ‖P (∑ j ∈ Finset.range J, ψ j)‖ ≤ B * D / (1 - 2 ^ (-a)) := by
    rw [map_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range J, ‖P (ψ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => hψ j)
      _ ≤ ∑' j : ℕ, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        ((summable_geometric_of_norm_lt_one hr).mul_left (B * D)).sum_le_tsum _
          (fun j _ => by positivity)
      _ = _ := by rw [((hasSum_geometric_of_norm_lt_one hr).mul_left (B * D)).tsum_eq]; rfl
  rw [cutoffProfileSchwartz_dyadic_assembly a L hLp χ hχ hχzero Q hQ J hJ.le]
  change ‖P (_ + ∑ j ∈ Finset.range J, ψ j)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hcore L hL) hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymbolMembership
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual homogeneous-space membership from physical symbol estimates

A smooth physical profile with the manuscript's `|x|^(-2a)` derivative decay
has a representative in the faithful Fourier completion.  The proof builds
the representative from a compact core and normalized dyadic annuli.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_finite_symbol_membership_order (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ N : ℕ, ∀ (Q : E → ℂ), ContDiff ℝ ∞ Q → ∀ D : ℝ, 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  obtain ⟨N, C, _hC, hCbound⟩ := exists_homogeneous_from_schwartz_annuli a k ha ha1 hk
  refine ⟨N, ?_⟩
  intro Q hQ D hD hsymbol
  let κ := homogeneousAnnulusCutoff
  let hκ := homogeneousAnnulusCutoff_hasCompactSupport
  let ψ : ℕ → 𝓢(E, ℂ) := fun j =>
    homogeneousAnnulusPiece a ((2 : ℝ) ^ j) κ hκ Q hQ
  let J := homogeneousAnnulusJetConstant a κ N
  have hJ : 0 ≤ J := homogeneousAnnulusJetConstant_nonneg a κ N
  have hjet (j n : ℕ) (hn : n ≤ N) (x : E) :
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ j) x‖ ≤ J * D :=
    homogeneousAnnulusPiece_jet_bound a ((2 : ℝ) ^ j) D ha (by positivity) hD
      κ hκ homogeneousAnnulusCutoff_support Q hQ N hsymbol n hn x
  obtain ⟨qtail, htail, _hnorm⟩ := hCbound ψ (J * D) (mul_nonneg hJ hD) hjet
  let core : 𝓢(E, ℂ) :=
    (homogeneousCoreCutoff_hasCompactSupport.mul_right (f' := Q)).toSchwartzMap
      (homogeneousCoreCutoff.smooth'.mul hQ)
  refine ⟨homogeneousSchwartzEmbedding a k ha ha1 hk core + qtail, ?_⟩
  intro y
  have ht : homogeneousPhysicalCLM a k ha ha1 hk qtail y =
      (1 - homogeneousCoreCutoff y) * Q y := by
    rw [htail]
    have he (j : ℕ) :
        (((2 : ℝ) ^ j) ^ (-2 * a) : ℝ) * ψ j (((2 : ℝ) ^ j)⁻¹ • y) =
          homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) * Q y :=
      homogeneousAnnulusPiece_rescale a ((2 : ℝ) ^ j) (by positivity) κ hκ Q hQ y
    simp_rw [he]
    exact ((homogeneousAnnulusCutoff_dyadic_sum y).mul_right (Q y)).tsum_eq
  rw [map_add]
  change homogeneousPhysicalCLM a k ha ha1 hk
    (homogeneousSchwartzEmbedding a k ha ha1 hk core) y +
      homogeneousPhysicalCLM a k ha ha1 hk qtail y = _
  rw [homogeneousPhysicalCLM_Schwartz, ht]
  change homogeneousCoreCutoff y * Q y + (1 - homogeneousCoreCutoff y) * Q y = Q y
  ring

theorem exists_homogeneous_of_symbol_decay (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  obtain ⟨N, hN⟩ := exists_finite_symbol_membership_order a k ha ha1 hk
  choose D hD hDbound using hsymbol
  let B := ∑ n ∈ Finset.range (N + 1), D n
  have hB : 0 ≤ B := Finset.sum_nonneg (fun n _ => hD n)
  apply hN Q hQ B hB
  intro n hn y hy
  have hnB : D n ≤ B :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_range.mpr (by omega))
  exact (hDbound n y hy).trans
    (mul_le_mul_of_nonneg_right hnB (Real.rpow_nonneg (norm_nonneg _) _))

/-- Only the decay at infinity needs to be supplied; smoothness controls the core. -/
theorem exists_homogeneous_of_symbol_decay_at_infinity (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  apply exists_homogeneous_of_symbol_decay a k ha ha1 hk Q hQ
  intro n
  obtain ⟨D, hD⟩ := hsymbol n
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.continuousOn)
  let B := max (max C 0) D
  have hB : 0 ≤ B := (le_max_right C 0).trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro y hy
  by_cases hlarge : 1 ≤ ‖y‖
  · exact (hD y hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hsmall : ‖y‖ ≤ 1 := (lt_of_not_ge hlarge).le
    have hyB : ‖iteratedFDeriv ℝ n Q y‖ ≤ B :=
      (hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hsmall)).trans
        ((le_max_left C 0).trans (le_max_left _ _))
    have hpow : 1 ≤ ‖y‖ ^ (-2 * a - (n : ℝ)) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have h := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) hsmall
        (show -2 * a - (n : ℝ) ≤ 0 by linarith)
      simpa using h
    exact hyB.trans (le_mul_of_one_le_right hB hpow)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The spatial product identity behind the actual cutoff defect -/

open scoped Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem second_directional_eq (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (x v : E) :
    iteratedFDeriv ℝ 2 f x ![v, v] =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  rw [iteratedFDeriv_two_apply]
  have h := iteratedFDeriv_clm_apply_const_apply hdf
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (1 : ℕ∞ω) ≤ ∞) (x := x) (u := v) (m := fun _ : Fin 1 => v)
  simpa only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using h.symm

private theorem second_directional_mul (f g : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : E) :
    iteratedFDeriv ℝ 2 (fun y => f y * g y) x ![v, v] =
      f x * iteratedFDeriv ℝ 2 g x ![v, v] +
      g x * iteratedFDeriv ℝ 2 f x ![v, v] +
      2 * (fderiv ℝ f x v * fderiv ℝ g x v) := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdg : ContDiff ℝ ∞ (fderiv ℝ g) := (contDiff_infty_iff_fderiv.mp hg).2
  have hfv : Differentiable ℝ (fun y => fderiv ℝ f y v) :=
    hdf.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) |>.clm_apply (differentiable_const _)
  have hgv : Differentiable ℝ (fun y => fderiv ℝ g y v) :=
    hdg.differentiable (by simp) |>.clm_apply (differentiable_const _)
  have hfg : (fun y => fderiv ℝ (fun z => f z * g z) y v) =
      fun y => f y * fderiv ℝ g y v + g y * fderiv ℝ f y v := by
    funext y
    rw [fderiv_fun_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have h₁ : DifferentiableAt ℝ (fun y => f y * fderiv ℝ g y v) x :=
    (hf.differentiable (by simp) x).mul (hgv x)
  have h₂ : DifferentiableAt ℝ (fun y => g y * fderiv ℝ f y v) x :=
    (hg.differentiable (by simp) x).mul (hfv x)
  rw [second_directional_eq _ (hf.mul hg), hfg,
    fderiv_fun_add h₁ h₂,
    fderiv_fun_mul (hf.differentiable (by simp) x) (hgv x),
    fderiv_fun_mul (hg.differentiable (by simp) x) (hfv x),
    second_directional_eq f hf, second_directional_eq g hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem laplacian_complex_mul (f g : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    Δ (fun y => f y * g y) x = f x * Δ g x + g x * Δ f x +
      2 * ∑ j : Fin 12, fderiv ℝ f x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) *
        fderiv ℝ g x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  simp_rw [second_directional_mul f g hf hg]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

theorem laplacian_complex_real_mul (χ : E → ℝ) (Q : E → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    Δ (fun y => (χ y : ℂ) * Q y) x = (χ x : ℂ) * Δ Q x +
      (Δ χ x : ℂ) * Q x + 2 * ∑ j : Fin 12,
        (fderiv ℝ χ x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
          fderiv ℝ Q x ((EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
  have hc : ContDiff ℝ ∞ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hl : Δ (fun y => (χ y : ℂ)) x = (Δ χ x : ℂ) :=
    (hχ.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  have hd (v : E) : fderiv ℝ (fun y => (χ y : ℂ)) x v = (fderiv ℝ χ x v : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp x (hχ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt
    exact congrArg (fun A : E →L[ℝ] ℂ => A v) h.fderiv
  rw [laplacian_complex_mul _ Q hc hQ, hl]
  simp_rw [hd]
  ring

theorem laplacian_real_dilation (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (r : ℝ) (x : E) :
    Δ (fun y => χ (r • y)) x = r ^ (2 : ℕ) * Δ χ (r • x) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  have hd : iteratedFDeriv ℝ 2 (fun y => χ (r • y)) x =
      r ^ (2 : ℕ) • iteratedFDeriv ℝ 2 χ (r • x) := by
    simpa only using! congrFun (iteratedFDeriv_comp_const_smul r
      (hχ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ∞))) x
  rw [hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_apply, smul_eq_mul]

theorem fderiv_real_dilation (χ : E → ℝ) (_hχ : Differentiable ℝ χ)
    (r : ℝ) (x v : E) :
    fderiv ℝ (fun y => χ (r • y)) x v = r * fderiv ℝ χ (r • x) v := by
  rw [fderiv_comp_smul]
  simp only [smul_apply, smul_eq_mul]

theorem cutoffResidual_spatial_identity (m : ℕ) (L : ℝ) (χ : E → ℝ) (Q : E → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    Δ (fun z => (χ (L⁻¹ • z) : ℂ) * Q z) y -
        oddPowerNonlinearity m ((χ (L⁻¹ • y) : ℂ) * Q y) =
      (χ (L⁻¹ • y) : ℂ) * (Δ Q y - oddPowerNonlinearity m (Q y)) +
        cutoffResidual m L χ Q y := by
  have hc : ContDiff ℝ ∞ (fun z : E => χ (L⁻¹ • z)) :=
    hχ.comp (contDiff_id.const_smul L⁻¹)
  rw [laplacian_complex_real_mul (fun z : E => χ (L⁻¹ • z)) Q hc hQ,
    laplacian_real_dilation χ hχ, oddPowerNonlinearity_real_mul]
  simp_rw [fderiv_real_dilation χ (hχ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)), Complex.ofReal_mul]
  have hsum : (∑ j : Fin 12, ((L⁻¹ : ℝ) : ℂ) *
      (fderiv ℝ χ (L⁻¹ • y) ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
        fderiv ℝ Q y ((EuclideanSpace.basisFun (Fin 12) ℝ) j)) =
      ((L⁻¹ : ℝ) : ℂ) * ∑ j : Fin 12,
        (fderiv ℝ χ (L⁻¹ • y) ((EuclideanSpace.basisFun (Fin 12) ℝ) j) : ℂ) *
          fderiv ℝ Q y ((EuclideanSpace.basisFun (Fin 12) ℝ) j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  unfold cutoffResidual
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Cartesian differentiation of a radial function through its squared radius. -/

open scoped ContDiff Laplacian
open Set Filter Topology
namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radial_second_directional_eq (f : E → ℂ) (x v : E)
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x ![v,v] =
      fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

theorem radialSquareLift_fderiv (q : ℝ → ℂ) (x v : E)
    (hq : DifferentiableAt ℝ q (‖x‖^2)) :
    fderiv ℝ (fun y : E => q (‖y‖^2)) x v =
      ((2 * inner ℝ x v : ℝ) : ℂ) * deriv q (‖x‖^2) := by
  have h := hq.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def] at h
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply,fderiv_eq_smul_deriv]
  ring

theorem radialSquareLift_second (q : ℝ → ℂ) (x v : E)
    (hq : ContDiffAt ℝ 2 q (‖x‖^2)) :
    iteratedFDeriv ℝ 2 (fun y : E => q (‖y‖^2)) x ![v,v] =
      ((2 * inner ℝ x v : ℝ) : ℂ)^2 * deriv (deriv q) (‖x‖^2) +
        ((2 * ‖v‖^2 : ℝ) : ℂ) * deriv q (‖x‖^2) := by
  have hq' : DifferentiableAt ℝ (deriv q) (‖x‖^2) :=
    (hq.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : (fun y : E => fderiv ℝ (fun z : E => q (‖z‖^2)) y v) =ᶠ[nhds x]
      (fun y => ((2 * inner ℝ y v : ℝ) : ℂ) * deriv q (‖y‖^2)) := by
    have hn : ContinuousAt (fun y : E => ‖y‖^2) x := (contDiff_norm_sq ℝ (n := 2)).continuous.continuousAt
    filter_upwards [hn (hq.eventually (by norm_num))] with y hy
    change ContDiffAt ℝ 2 q (‖y‖^2) at hy
    exact radialSquareLift_fderiv q y v (hy.differentiableAt (by norm_num))
  have hi := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_const v x)).const_mul 2
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hi
  have hd := hq'.hasFDerivAt.comp x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hf : ContDiffAt ℝ 2 (fun y : E => q (‖y‖^2)) x := by
    simpa only [Function.comp_def] using hq.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hm := hc.mul hd
  simp only [Function.comp_def,id_eq,Complex.ofRealCLM_apply] at hm
  change HasFDerivAt (fun y : E => ((2*inner ℝ y v : ℝ) : ℂ)*deriv q (‖y‖^2)) _ x at hm
  rw [radial_second_directional_eq _ x v hf,he.fderiv_eq,hm.fderiv]
  simp [fderivInnerCLM_apply, fderiv_eq_smul_deriv, Complex.real_smul,
    inner_self_eq_norm_sq_to_K]
  ring

theorem radialSquareLift_laplacian (q : ℝ → ℂ) (x : E)
    (hq : ContDiffAt ℝ 2 q (‖x‖^2)) :
    Δ (fun y : E => q (‖y‖^2)) x =
      ((4 * ‖x‖^2 : ℝ) : ℂ) * deriv (deriv q) (‖x‖^2) +
        24 * deriv q (‖x‖^2) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  simp_rw [radialSquareLift_second q x _ hq]
  have hb (j : Fin 12) : ‖EuclideanSpace.basisFun (Fin 12) ℝ j‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 12) ℝ).orthonormal.norm_eq_one j
  simp_rw [hb]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : (∑ j : Fin 12, ((2 * inner ℝ x (EuclideanSpace.basisFun (Fin 12) ℝ j) : ℝ) : ℂ)^2) =
      ((4 * ‖x‖^2 : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_mul, mul_pow]
    rw [← Finset.mul_sum]
    simp_rw [← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum,
      (EuclideanSpace.basisFun (Fin 12) ℝ).sum_sq_inner_left]
    norm_num
  rw [hs]
  simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialCartesianEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The stationary radial equation gives the genuine Cartesian similarity equation. -/

open scoped ContDiff Laplacian
open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialCartesian_derivatives (f : ℝ → ℂ) (x : E) (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f ‖x‖) :
    Δ (fun y : E => f ‖y‖) x = deriv (deriv f) ‖x‖ +
        ((11 / ‖x‖ : ℝ) : ℂ) * deriv f ‖x‖ ∧
      fderiv ℝ (fun y : E => f ‖y‖) x ((1/2 : ℝ) • x) =
        ((‖x‖/2 : ℝ) : ℂ) * deriv f ‖x‖ := by
  let r := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let q : ℝ → ℂ := fun s => f (Real.sqrt s)
  have hq : ContDiffAt ℝ 2 q (r^2) := by
    have hs : ContDiffAt ℝ 2 Real.sqrt (r^2) :=
      contDiffAt_id.sqrt (ne_of_gt (sq_pos_of_pos hr))
    have hf' : ContDiffAt ℝ 2 f (Real.sqrt (r^2)) := by
      simpa only [Real.sqrt_sq hr.le] using hf
    exact hf'.comp (r^2) hs

  have hF : (fun y : E => q (‖y‖^2)) = fun y => f ‖y‖ := by
    funext y
    simp only [q,Real.sqrt_sq (norm_nonneg y)]
  have he : (fun s : ℝ => q (s^2)) =ᶠ[nhds r] f := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    simp only [q,Real.sqrt_sq hs.le]
  have hd : deriv f r = ((2*r : ℝ) : ℂ) * deriv q (r^2) := by
    rw [← he.deriv_eq]
    have h := hq.differentiableAt (by norm_num) |>.hasDerivAt
    simpa [Function.comp_def,Complex.real_smul] using (h.scomp (h := fun s : ℝ => s^2) r ((hasDerivAt_id r).pow 2)).deriv
  have hdd : deriv (deriv f) r =
      ((4*r^2 : ℝ) : ℂ) * deriv (deriv q) (r^2) + 2 * deriv q (r^2) := by
    have h := iteratedDeriv_scomp_two (g := q) (f := fun s : ℝ => s^2) (x := r) hq (contDiffAt_id.pow 2)
    have hfirst : deriv (fun s : ℝ => s^2) = fun s => 2*s := by
      funext s
      simp
    have hsecond : deriv (deriv (fun s : ℝ => s^2)) r = 2 := by
      rw [hfirst]
      simpa only [mul_one,id_eq] using ((hasDerivAt_id r).const_mul 2).deriv
    simp only [iteratedDeriv_succ,iteratedDeriv_zero,Function.comp_def] at h
    rw [hsecond,hfirst] at h
    rw [← he.deriv.deriv_eq]
    rw [h]
    simp only [Complex.real_smul]
    push_cast
    ring
  have hl := radialSquareLift_laplacian q x hq
  have ht := radialSquareLift_fderiv q x ((1/2 : ℝ) • x)
    (hq.differentiableAt (by norm_num))
  rw [hF] at hl ht
  have hir : inner ℝ x ((1/2 : ℝ) • x) = r^2/2 := by
    simp [inner_smul_right,r]
    ring
  rw [hir] at ht
  constructor
  · rw [hl,hd,hdd]
    change _ = _ + ((11/r : ℝ) : ℂ)*_
    push_cast
    field_simp [hrC]
    ring
  · rw [ht,hd]
    push_cast
    ring

theorem stationarySimilarityDefect_continuous (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) : Continuous (stationarySimilarityDefect a b m Q) := by
  have hd : Continuous (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuous
  have hdd : Continuous (iteratedFDeriv ℝ 2 Q) :=
    (hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'
  have hl : Continuous (Δ Q) := by
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 12) ℝ)]
    apply continuous_finsetSum
    intro j _
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℂ
      ![EuclideanSpace.basisFun (Fin 12) ℝ j, EuclideanSpace.basisFun (Fin 12) ℝ j]).continuous.comp hdd
  have ht : Continuous (fun y : E => fderiv ℝ Q y ((1/2 : ℝ) • y)) :=
    hd.clm_apply (continuous_id.const_smul (1/2 : ℝ))
  have haQ : Continuous (fun y : E => (a : ℂ)*Q y) := continuous_const.mul hQ.continuous
  have hbQ : Continuous (fun y : E => (b : ℂ)*Q y) := continuous_const.mul hQ.continuous
  have hI : Continuous (fun y : E => Complex.I*(fderiv ℝ Q y ((1/2 : ℝ) • y)+(a : ℂ)*Q y)) :=
    continuous_const.mul (ht.add haQ)
  have hN : Continuous (fun y : E => oddPowerNonlinearity m (Q y)) :=
    (contDiff_oddPowerNonlinearity m).continuous.comp hQ.continuous
  exact ((hl.add hI).add hbQ).sub hN

theorem radialMatchedCartesian_stationary (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) :
    ∀ y : E, stationarySimilarityDefect (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
      (radialMatchedCartesian n z) y=0 := by
  let D := stationarySimilarityDefect (radialShootingA n)
    (radialShootingB (profileMatchingParameter z)) (n+radialInnerShootingThreshold)
    (radialMatchedCartesian n z)
  have hc : Continuous D := stationarySimilarityDefect_continuous _ _ _ _
    (radialMatchedCartesian_contDiff n z hX hz)
  have he : ∀ y : E, y ≠ 0 → D y=0 := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hf : ContDiffAt ℝ 2 (radialMatchedProfile n z) ‖y‖ :=
      ((radialMatchedProfile_contDiffOn n z hX hz) ‖y‖ hr).contDiffAt
        (Ioi_mem_nhds hr) |>.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    obtain ⟨hl,ht⟩ := radialCartesian_derivatives (radialMatchedProfile n z) y hy hf
    change Δ (radialMatchedCartesian n z) y = _ at hl
    change fderiv ℝ (radialMatchedCartesian n z) y ((1/2 : ℝ) • y) = _ at ht
    have h := radialMatchedProfile_stationary n z hX hz ‖y‖ hr
    dsimp only [D,stationarySimilarityDefect,radialMatchedCartesian]
    rw [hl,ht]
    exact sub_eq_zero.mpr h
  have hD : D = fun _ => 0 := Continuous.ext_on (dense_compl_singleton (0 : E))
    hc continuous_const (fun y hy => he y (by simpa using hy))
  intro y
  exact congrFun hD y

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

theorem radialMatchedCartesian_homogeneous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (k : ℝ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < k) :
    ∃ q : HomogeneousY (radialShootingA n) k, ∀ y : E,
      homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk q y = radialMatchedCartesian n z y := by
  apply exists_homogeneous_of_symbol_decay_at_infinity _ k ha ha1 hk _
    (radialMatchedCartesian_contDiff n z hX hz)
  intro j
  obtain ⟨D,_hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  exact ⟨D,hb⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constructed profile supplies the concrete uniform cutoff and residual bounds. -/

open Set
open scoped ContDiff SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCartesian_global_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  have hQ := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.continuousOn)
  refine ⟨max C D,hD.trans (le_max_right _ _),?_⟩
  intro y hy
  by_cases hlarge : 1 ≤ ‖y‖
  · exact (hb y hlarge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hsmall : ‖y‖ ≤ 1 := (lt_of_not_ge hlarge).le
    have hcore : ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤ max C D :=
      (hC y (by simpa only [Metric.mem_closedBall,dist_zero_right] using hsmall)).trans
        (le_max_left _ _)
    have hneg : -2*radialShootingA n-(j : ℝ) ≤ 0 := by
      have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have hp : 1 ≤ ‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) hsmall hneg
    exact hcore.trans (le_mul_of_one_le_right (hD.trans (le_max_right _ _)) hp)

theorem radialMatchedCartesian_finite_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
  choose D hD hb using radialMatchedCartesian_global_symbol n z hX hz
  refine ⟨∑ j ∈ Finset.range (N+1), D j,Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro j hj y hy
  exact (hb j y hy).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range.mpr (by omega)))
    (Real.rpow_nonneg (norm_nonneg _) _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSecondMomentWeight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The inverse-weight moment needed for classical second derivatives

In dimension twelve, k > 8 makes |xi|⁴ divided by the Y weight integrable.
At the origin the factor |xi|⁴ only improves the existing inverse-weight
estimate. This is the exact moment required for the physical C² bridge.
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem homogeneous_secondMoment_high_bound (a k : ℝ) (ξ : E) (hξ : ξ ≠ 0) :
    ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹ ≤
      (2 * Real.pi) ^ (12 : ℕ) * ‖ξ‖ ^ (4 - 2 * k : ℝ) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hp : 0 < ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * k) := by positivity
  have hw : ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * k) ≤
      homogeneousFourierWeight a k ξ :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  calc
    _ ≤ ‖ξ‖ ^ 4 * (((2 * Real.pi) ^ (12 : ℕ))⁻¹ * ‖ξ‖ ^ (2 * k))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hp hw) (by positivity)
    _ = (2 * Real.pi) ^ (12 : ℕ) * (‖ξ‖ ^ (4 : ℝ) * ‖ξ‖ ^ (-(2 * k))) := by
      simp only [mul_inv_rev, inv_inv, Real.rpow_neg hn.le, Real.rpow_ofNat]
      ring
    _ = _ := by rw [← Real.rpow_add hn]; congr 2

theorem integrable_homogeneousSecondMomentWeight (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Integrable (fun ξ : E => ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹) := by
  have hm : AEStronglyMeasurable
      (fun ξ : E => ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹) volume :=
    (continuous_norm.pow 4).aestronglyMeasurable.mul
      (continuous_homogeneousFourierWeight a k ha1 hk).measurable.inv.aestronglyMeasurable
  have hsmall : IntegrableOn
      (fun ξ : E => ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹) (Metric.ball 0 1) := by
    apply (integrable_homogeneousFourierWeight_inv a k ha ha1 hk).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have hn : ‖ξ‖ ≤ 1 := (by simpa only [Metric.mem_ball, dist_zero_right] using hξ : ‖ξ‖ < 1).le
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (inv_nonneg.mpr (homogeneousFourierWeight_nonneg a k ξ)))]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (homogeneousFourierWeight_nonneg a k ξ))
      (pow_le_one₀ (norm_nonneg _) hn)
  have hbase : Integrable (fun ξ : E => (1 + ‖ξ‖) ^ (4 - 2 * k : ℝ)) := by
    rw [show (4 - 2 * k : ℝ) = -(2 * k - 4) by ring]
    apply integrable_one_add_norm
    norm_num
    linarith
  have hlarge : IntegrableOn
      (fun ξ : E => ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹) (Metric.ball 0 1)ᶜ := by
    apply ((hbase.const_mul ((2 * Real.pi) ^ (12 : ℕ) * 2 ^ (2 * k - 4))).integrableOn).mono'
      hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ hξ
    have hn : 1 ≤ ‖ξ‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hξ
    have hξ0 : ξ ≠ 0 := by intro h; simp only [h, norm_zero] at hn <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (inv_nonneg.mpr (homogeneousFourierWeight_nonneg a k ξ)))]
    calc
      _ ≤ (2 * Real.pi) ^ (12 : ℕ) * ‖ξ‖ ^ (4 - 2 * k : ℝ) :=
        homogeneous_secondMoment_high_bound a k ξ hξ0
      _ ≤ (2 * Real.pi) ^ (12 : ℕ) * ((1 + ‖ξ‖) / 2) ^ (4 - 2 * k : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.div_rpow (by positivity) (by positivity)]
        rw [show (4 - 2 * k : ℝ) = -(2 * k - 4) by ring, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2),
          div_inv_eq_mul]
        ring
  simpa only [union_compl_self, integrableOn_univ] using hsmall.union hlarge

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalC2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Every actual Y vector has a classical C² physical representative -/

open MeasureTheory Filter
open scoped FourierTransform ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem integrable_homogeneousFourier_secondMoment (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) :
    Integrable (fun ξ : E => ‖ξ‖ ^ 2 * ‖u ξ‖) := by
  have hm := (continuous_homogeneousFourierWeight a k ha1 hk).measurable
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have hw : Integrable (fun ξ : E => homogeneousFourierWeight a k ξ * ‖u ξ‖ ^ 2) := by
    have hsq : Integrable (fun ξ : E => ‖u ξ‖ ^ 2) (homogeneousFourierMeasure a k) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
    have ht := (integrable_withDensity_iff_integrable_smul'
      hm.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mp hsq
    simpa only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul] using ht
  let A : E → ℝ := fun ξ => Real.sqrt (homogeneousFourierWeight a k ξ) * ‖u ξ‖
  let B : E → ℝ := fun ξ => ‖ξ‖ ^ 2 * (Real.sqrt (homogeneousFourierWeight a k ξ))⁻¹
  have hAmeas : AEStronglyMeasurable A volume := hm.sqrt.aestronglyMeasurable.mul hu.aestronglyMeasurable.norm
  have hBmeas : AEStronglyMeasurable B volume :=
    (continuous_norm.pow 2).aestronglyMeasurable.mul hm.sqrt.inv.aestronglyMeasurable
  have hAsq (ξ : E) : A ξ ^ 2 = homogeneousFourierWeight a k ξ * ‖u ξ‖ ^ 2 := by
    simp only [A, mul_pow, Real.sq_sqrt (homogeneousFourierWeight_nonneg a k ξ)]
  have hBsq (ξ : E) : B ξ ^ 2 = ‖ξ‖ ^ 4 * (homogeneousFourierWeight a k ξ)⁻¹ := by
    simp only [B, mul_pow, inv_pow, Real.sq_sqrt (homogeneousFourierWeight_nonneg a k ξ),
      ← pow_mul, Nat.reduceMul]
  have hA : MemLp A 2 volume := (memLp_two_iff_integrable_sq hAmeas).mpr (by simpa only [hAsq] using hw)
  have hB : MemLp B 2 volume := (memLp_two_iff_integrable_sq hBmeas).mpr (by
    simpa only [hBsq] using integrable_homogeneousSecondMomentWeight a k ha ha1 hk)
  apply (hA.integrable_mul hB).congr
  have hn : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  filter_upwards [hn] with ξ hξ
  have hpos := Real.sqrt_pos.mpr (homogeneousFourierWeight_pos a k ξ hξ)
  dsimp only [Pi.mul_apply, A, B]
  field_simp [ne_of_gt hpos]

theorem integrable_homogeneousFourier_moment_le_two (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (n : ℕ) (hn : n ≤ 2) : Integrable (fun ξ : E => ‖ξ‖ ^ n * ‖u ξ‖) := by
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have h₂ := integrable_homogeneousFourier_secondMoment a k ha ha1 hk u
  apply (hu.norm.add h₂).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul hu.aestronglyMeasurable.norm)
  filter_upwards [] with ξ
  change ‖‖ξ‖ ^ n * ‖u ξ‖‖ ≤ ‖u ξ‖ + ‖ξ‖ ^ 2 * ‖u ξ‖
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg (u ξ)))]
  have hp : ‖ξ‖ ^ n ≤ 1 + ‖ξ‖ ^ 2 := by
    interval_cases n
    · simp
    · simp only [pow_one]
      nlinarith [norm_nonneg ξ, sq_nonneg (‖ξ‖ - 1)]
    · simp
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq (by ring)

theorem contDiff_homogeneousPhysical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) :
    ContDiff ℝ 2 (fun x : E => homogeneousPhysicalCLM a k ha ha1 hk u x) := by
  have hF : ContDiff ℝ 2 (𝓕 (u : E → ℂ)) := by
    apply Real.contDiff_fourier
    intro n hn
    exact integrable_homogeneousFourier_moment_le_two a k ha ha1 hk u n (by exact_mod_cast hn)
  have he : (fun x : E => homogeneousPhysicalCLM a k ha ha1 hk u x) =
      (fun x : E => ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
        𝓕 (u : E → ℂ) ((2 * Real.pi)⁻¹ • (-x))) := by
    funext x
    change inverseRadianFourier (u : E → ℂ) x = _
    rw [inverseRadianFourier, radianFourierIntegral_eq_fourier]
  rw [he]
  have hs : ContDiff ℝ 2 (fun x : E => (2 * Real.pi)⁻¹ • (-x)) :=
    contDiff_const.fun_smul contDiff_id.neg
  exact contDiff_const.mul (hF.comp hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamelDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The strong initial derivative of the actual Duhamel term

Continuity of the forcing suffices at the initial time. This is the
bounded-perturbation part of the generator of the constructed evolution.
-/

open Filter Set MeasureTheory Topology

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem hasDerivAt_zero_smul_continuous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E) (hA : ContinuousAt A 0) :
    HasDerivAt (fun t => t • A t) (A 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (hA.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  simp only [zero_add, zero_smul, sub_zero, inv_smul_smul₀ ht0]

theorem hasDerivAt_homogeneousDuhamel_zero (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    HasDerivAt (fun t => homogeneousDuhamel a b k ha ha1 hk t r) (r 0) 0 := by
  let A : ℝ → HomogeneousY a k := fun t =>
    ∫ u in Icc (0 : ℝ) 1,
      homogeneousFreeOperator a b k (t - t * u) ha ha1 hk (r (t * u))
  have hc : Continuous (fun p : ℝ × ℝ =>
      homogeneousFreeOperator a b k (p.1 - p.1 * p.2) ha ha1 hk (r (p.1 * p.2))) :=
    (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
      ((continuous_fst.sub (continuous_fst.mul continuous_snd)).prodMk
        (hr.comp (continuous_fst.mul continuous_snd)))
  have hA : Continuous A :=
    continuous_parametric_integral_of_continuous hc isCompact_Icc
  have hA0 : A 0 = r 0 := by
    simp only [A, zero_mul, sub_zero, homogeneousFreeOperator_zero,
      setIntegral_const, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have hf : (fun t => t • A t) =
      (fun t => homogeneousDuhamel a b k ha ha1 hk t r) := by
    funext t
    exact (homogeneousDuhamel_eq_unitIntegral a b k ha ha1 hk t r).symm
  have h := hasDerivAt_zero_smul_continuous A hA.continuousAt
  rw [hf, hA0] at h
  exact h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorPerturbation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem continuous_homogeneousLinearizedHistory (u : HomogeneousY a k) :
    Continuous (homogeneousLinearizedHistory a b k ha ha1 hk m q u) := by
  exact (B).continuous.comp
    (((continuous_homogeneousLinearizedStep_apply a b k ha ha1 hk m q).curry_left (y := u)).comp
      continuous_real_toNNReal)

theorem homogeneousLinearizedStep_duhamel (t : ℝ≥0) (u : HomogeneousY a k) :
    S t u = homogeneousFreeOperator a b k t ha ha1 hk u +
      homogeneousDuhamel a b k ha ha1 hk t
        (homogeneousLinearizedHistory a b k ha ha1 hk m q u) := by
  have ht : (0 : ℝ) ≤ (t : ℝ) := t.2
  let v := homogeneousLinearizedTrajectory a b k t ha ha1 hk ht m q u
  have hD : homogeneousDuhamel a b k ha ha1 hk t
      (homogeneousPotentialHistory t ht B v) =
      homogeneousDuhamel a b k ha ha1 hk t
        (homogeneousLinearizedHistory a b k ha ha1 hk m q u) := by
    apply homogeneousDuhamel_congr_on a b k t ha ha1 hk ht
    intro s hs
    change B (v (projIcc (0 : ℝ) (t : ℝ) ht s)) = B (S s.toNNReal u)
    rw [projIcc_of_mem ht hs]
    congr 1
    have he := homogeneousLinearizedStep_eq_slab a b k ha ha1 hk m q
      t ht s.toNNReal (by simpa only [Real.coe_toNNReal s hs.1] using hs.2) u
    simpa only [Real.coe_toNNReal s hs.1, v] using he.symm
  calc
    S t u = v ⟨t, ht, le_rfl⟩ :=
      homogeneousLinearizedStep_eq_slab a b k ha ha1 hk m q t ht t le_rfl u
    _ = homogeneousFreeOperator a b k t ha ha1 hk u +
        homogeneousDuhamel a b k ha ha1 hk t
          (homogeneousPotentialHistory t ht B v) :=
      homogeneousLinearizedTrajectory_eq a b k t ha ha1 hk ht m q u _
    _ = _ := congrArg (fun z => homogeneousFreeOperator a b k t ha ha1 hk u + z) hD

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFourierJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian jets of the actual physical representative

Up to order two, derivatives are ordinary inverse Fourier integrals. The
restriction n ≤ 2 is exactly what k > 8 supplies in dimension twelve.
-/

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem physical_fourier_phase (ξ x : E) :
    -2 * Real.pi * ⟪ξ, (-(2 * Real.pi)⁻¹ : ℝ) • x⟫ = ⟪ξ, x⟫ := by
  rw [real_inner_smul_right]
  field_simp

private theorem physical_fourier_scalar :
    (((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I))) = Complex.I := by
  push_cast
  field_simp

theorem iteratedFDeriv_homogeneousPhysical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (n : ℕ) (hn : n ≤ 2) (x : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun z : E => homogeneousPhysicalCLM a k ha ha1 hk u z) x v =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
          (Complex.I ^ n * ((∏ j : Fin n, ⟪ξ, v j⟫ : ℝ) : ℂ)) * u ξ := by
  have hm (j : ℕ) (hj : j ≤ (2 : ℕ∞)) :
      Integrable (fun ξ : E => ‖ξ‖ ^ j * ‖u ξ‖) :=
    integrable_homogeneousFourier_moment_le_two a k ha ha1 hk u j (by exact_mod_cast hj)
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have hF2 : ContDiff ℝ 2 (𝓕 (u : E → ℂ)) := Real.contDiff_fourier hm
  have hFn : ContDiff ℝ n (𝓕 (u : E → ℂ)) := hF2.of_le (by exact_mod_cast hn)
  let r : ℝ := -(2 * Real.pi)⁻¹
  let c : ℂ := (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ)
  have hc : (fun z : E => homogeneousPhysicalCLM a k ha ha1 hk u z) =
      c • (fun z : E => 𝓕 (u : E → ℂ) (r • z)) := by
    funext z
    change inverseRadianFourier (u : E → ℂ) z = c * 𝓕 (u : E → ℂ) (r • z)
    rw [inverseRadianFourier, radianFourierIntegral_eq_fourier]
    simp only [c, r, neg_smul, smul_neg]
  have hcomp : ContDiff ℝ n (fun z : E => 𝓕 (u : E → ℂ) (r • z)) :=
    hFn.comp (contDiff_const.fun_smul contDiff_id)
  rw [hc, iteratedFDeriv_const_smul_apply hcomp.contDiffAt]
  rw [congrFun (iteratedFDeriv_comp_const_smul r hFn) x]
  rw [Real.iteratedFDeriv_fourier hm hu.aestronglyMeasurable (by exact_mod_cast hn)]
  simp only [smul_apply]
  rw [Real.fourier_continuousMultilinearMap_apply
    (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hm n (by exact_mod_cast hn))
      hu.aestronglyMeasurable)]
  rw [Real.fourier_eq']
  simp only [Complex.real_smul, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [VectorFourier.fourierPowSMulRight_apply,
    Complex.real_smul, smul_eq_mul, r, Complex.ofReal_pow]
  rw [physical_fourier_phase]
  have hpow : (((-(2 * Real.pi)⁻¹ : ℝ) : ℂ) ^ n *
      (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n) = Complex.I ^ n := by
    rw [← mul_pow, physical_fourier_scalar]
  dsimp only [c]
  push_cast
  push_cast at hpow
  have hi : (∏ j : Fin n, (((innerSL ℝ) ξ (v j) : ℝ) : ℂ)) =
      ∏ j : Fin n, ((⟪ξ, v j⟫ : ℝ) : ℂ) := rfl
  rw [hi]
  calc
    _ = (((2 * (Real.pi : ℂ)) ^ (12 : ℕ))⁻¹) *
        Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
        (((-(2 * (Real.pi : ℂ))⁻¹) ^ n * (-(2 * (Real.pi : ℂ) * Complex.I)) ^ n) *
          ∏ j : Fin n, ((⟪ξ, v j⟫ : ℝ) : ℂ)) * u ξ := by ring
    _ = _ := by rw [hpow]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalLaplacian
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The classical gradient and Laplacian of the actual Y realization -/

open MeasureTheory
open scoped RealInnerProductSpace Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem integrable_physicalSquare (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (x : E) (j : Fin 12) :
    Integrable (fun ξ : E => Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
      (-((⟪ξ, EuclideanSpace.basisFun (Fin 12) ℝ j⟫ : ℝ) : ℂ) ^ 2) * u ξ) := by
  have hu := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)).1
  have hm : AEStronglyMeasurable (fun ξ : E =>
      Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
        (-((⟪ξ, EuclideanSpace.basisFun (Fin 12) ℝ j⟫ : ℝ) : ℂ) ^ 2) * u ξ) volume := by
    apply AEStronglyMeasurable.mul _ hu.aestronglyMeasurable
    apply Continuous.aestronglyMeasurable
    fun_prop
  apply (integrable_homogeneousFourier_secondMoment a k ha ha1 hk u).mono' hm
  filter_upwards [] with ξ
  have hi : |⟪ξ, EuclideanSpace.basisFun (Fin 12) ℝ j⟫| ≤ ‖ξ‖ := by
    simpa only [(EuclideanSpace.basisFun (Fin 12) ℝ).norm_eq_one, mul_one] using
      abs_real_inner_le_norm ξ (EuclideanSpace.basisFun (Fin 12) ℝ j)
  have hs : |⟪ξ, EuclideanSpace.basisFun (Fin 12) ℝ j⟫| ^ 2 ≤ ‖ξ‖ ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
    mul_zero, zero_mul, sub_self, Real.exp_zero, one_mul]
  exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

theorem laplacian_homogeneousPhysical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) (x : E) :
    Δ (fun z : E => homogeneousPhysicalCLM a k ha ha1 hk u z) x =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
          (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ := by
  let e := EuclideanSpace.basisFun (Fin 12) ℝ
  have hj (j : Fin 12) :
      iteratedFDeriv ℝ 2 (fun z : E => homogeneousPhysicalCLM a k ha ha1 hk u z)
        x ![e j, e j] =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℂ) *
        ∫ ξ : E, Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
          (-((⟪ξ, e j⟫ : ℝ) : ℂ) ^ 2) * u ξ := by
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.I_sq, neg_one_mul, Complex.ofReal_mul, ← pow_two, Complex.ofReal_pow] using
      iteratedFDeriv_homogeneousPhysical a k ha ha1 hk u 2 (by norm_num) x ![e j, e j]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp_rw [hj]
  rw [← Finset.mul_sum]
  congr 1
  rw [← integral_finsetSum _ (fun j _ => integrable_physicalSquare a k ha ha1 hk u x j)]
  apply integral_congr_ae
  filter_upwards [] with ξ
  have hs : ∑ j : Fin 12, (⟪ξ, e j⟫ : ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_left ξ
  have hc : ∑ j : Fin 12, ((⟪ξ, e j⟫ : ℝ) : ℂ) ^ 2 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hs
  calc
    _ = Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) *
        (-(∑ j : Fin 12, ((⟪ξ, e j⟫ : ℝ) : ℂ) ^ 2)) * u ξ := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [hc]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialGaugeLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact conjugation of the similarity linearization by its stationary profile.

These are pointwise identities for the actual differential expression.  They
supply the cancellation used in `spectrum.tex`, equation (spec:real-system).
-/

open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem similarityLinearization_gauge (a b : ℝ) (m : ℕ) (Q u : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hu : ContDiff ℝ ∞ u) (x : E)
    (hs : stationarySimilarityDefect a b m Q x=0) :
    similarityLinearization a b m Q (fun y => Q y*u y) x =
      Q x*(Complex.I*Δ u x-fderiv ℝ u x ((1/2 : ℝ) • x))+
      2*Complex.I*∑ j : Fin 12,
        fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)*
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j)-
      Complex.I*(oddPowerDerivative m (Q x) (Q x*u x)-
        oddPowerNonlinearity m (Q x)*u x) := by
  have hd : fderiv ℝ (fun y => Q y*u y) x ((1/2 : ℝ) • x)=
      Q x*fderiv ℝ u x ((1/2 : ℝ) • x)+
        u x*fderiv ℝ Q x ((1/2 : ℝ) • x) := by
    rw [fderiv_fun_mul (hQ.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    simp only [add_apply,smul_apply,smul_eq_mul]
  have hc := congrArg (fun z : ℂ => Complex.I*z) hs
  dsimp only [stationarySimilarityDefect] at hc
  simp only [mul_add,mul_sub,← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_zero] at hc
  unfold similarityLinearization
  rw [laplacian_complex_mul Q u hQ hu,hd]
  linear_combination u x*hc

/-- Division of the gradient by the nonvanishing profile is the only
coefficient introduced by the gauge. -/
theorem similarityLinearization_logGauge (a b : ℝ) (m : ℕ) (Q u : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hu : ContDiff ℝ ∞ u) (x : E)
    (hs : stationarySimilarityDefect a b m Q x=0) (hne : Q x≠0) :
    similarityLinearization a b m Q (fun y => Q y*u y) x =
      Q x*(Complex.I*Δ u x-fderiv ℝ u x ((1/2 : ℝ) • x)+
        2*Complex.I*∑ j : Fin 12,
          (fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x)*
            fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j))-
      Complex.I*(oddPowerDerivative m (Q x) (Q x*u x)-
        oddPowerNonlinearity m (Q x)*u x) := by
  rw [similarityLinearization_gauge a b m Q u hQ hu x hs]
  have he : Q x*(∑ j : Fin 12,
      (fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x)*
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j))=
      ∑ j : Fin 12, fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)*
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  linear_combination -2*Complex.I*he

theorem similarityLinearization_splitGauge (a b : ℝ) (m : ℕ) (Q u : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hu : ContDiff ℝ ∞ u) (x : E)
    (hs : stationarySimilarityDefect a b m Q x=0) (hne : Q x≠0) :
    similarityLinearization a b m Q (fun y => Q y*u y) x =
      Q x*(Complex.I*gaugeWeightedLaplacian Q u x-gaugeTransport Q u x-
        Complex.I*((2*(m : ℝ)*‖Q x‖^(2*m)*(u x).re : ℝ) : ℂ)) := by
  rw [similarityLinearization_logGauge a b m Q u hQ hu x hs hne]
  have hrep : ((u x).re : ℂ)+Complex.I*((u x).im : ℂ)=u x := by
    apply Complex.ext <;> simp
  have hp := oddPowerDerivative_gauge_real m (Q x) (u x).re (u x).im
  rw [hrep] at hp
  rw [hp]
  have he : (∑ j : Fin 12,
      (fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x)*
        fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j))=
      (∑ j : Fin 12,
        (((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).re : ℝ) : ℂ)*
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j))+
      Complex.I*∑ j : Fin 12,
        (((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).im : ℝ) : ℂ)*
          fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hz : (((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).re : ℝ) : ℂ)+
        Complex.I*(((fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x).im : ℝ) : ℂ)=
        fderiv ℝ Q x (EuclideanSpace.basisFun (Fin 12) ℝ j)/Q x := by
      apply Complex.ext <;> simp
    calc
      _ = _ := congrArg (fun z : ℂ => z * fderiv ℝ u x (EuclideanSpace.basisFun (Fin 12) ℝ j)) hz.symm
      _ = _ := by ring
  have halg (q d t r j v : ℂ) :
      q*(Complex.I*d-t+2*Complex.I*(r+Complex.I*j))-Complex.I*(v*q)=
        q*(Complex.I*(d+2*r)-(t+2*j)-Complex.I*v) := by
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he]
  exact halg _ _ _ _ _ _

theorem radialMatched_splitGauge (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (u : E → ℂ) (hu : ContDiff ℝ ∞ u) (x : E) :
    let Q := radialMatchedCartesian n z
    similarityLinearization (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) Q (fun y => Q y*u y) x =
      Q x*(Complex.I*gaugeWeightedLaplacian Q u x-gaugeTransport Q u x-
        Complex.I*((‖Q x‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n*
          (u x).re : ℝ) : ℂ)) := by
  intro Q
  rw [similarityLinearization_splitGauge _ _ _ Q u
    (radialMatchedCartesian_contDiff n z hX hz) hu x
    (radialMatchedCartesian_stationary n z hX hz x)
    (radialMatchedProfile_ne_zero n z hX ‖x‖ (norm_nonneg x))]
  have he : 2*((n+radialInnerShootingThreshold : ℕ) : ℝ)*
      ‖Q x‖^(2*(n+radialInnerShootingThreshold))*(u x).re=
      ‖Q x‖^(2*(n+radialInnerShootingThreshold))/radialShootingA n*(u x).re := by
    unfold radialShootingA
    field_simp
  rw [he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPhaseMode
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact nonzero phase eigenmode of the finite-power matched profile. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatched_phaseMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (x : E) :
    similarityLinearization (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) (radialMatchedCartesian n z)
      (fun y => Complex.I*radialMatchedCartesian n z y) x=0 := by
  have h := radialMatched_splitGauge n z hX hz (fun _ : E => Complex.I) contDiff_const x
  dsimp only at h
  have he : (fun y => radialMatchedCartesian n z y*Complex.I)=
      (fun y => Complex.I*radialMatchedCartesian n z y) := by
    funext y
    exact mul_comm _ _
  rw [he] at h
  simpa [gaugeWeightedLaplacian,gaugeTransport] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianDirectionalCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Constant Cartesian derivatives commute with each other and the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianDerivative_second (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (x v w : E) :
    cartesianDerivative v (cartesianDerivative w f) x=
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
  unfold cartesianDerivative
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

theorem cartesianDerivative_commute (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (v w : E) :
    cartesianDerivative v (cartesianDerivative w f)=
      cartesianDerivative w (cartesianDerivative v f) := by
  funext x
  rw [cartesianDerivative_second f hf,cartesianDerivative_second f hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq v w

theorem cartesianDerivative_sum (F : Fin 12 → E → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (v : E) :
    cartesianDerivative v (fun x => ∑ j : Fin 12, F j x)=
      fun x => ∑ j : Fin 12, cartesianDerivative v (F j) x := by
  funext x
  unfold cartesianDerivative
  rw [fderiv_fun_sum (fun j _ => (hF j).differentiable (by simp) x)]
  simp

theorem laplacian_eq_cartesianDerivatives (f : E → ℂ) (hf : ContDiff ℝ ∞ f) :
    Δ f=fun x => ∑ j : Fin 12,
      cartesianDerivative (EuclideanSpace.basisFun (Fin 12) ℝ j)
        (cartesianDerivative (EuclideanSpace.basisFun (Fin 12) ℝ j) f) x := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  exact radial_second_directional_eq f x _ (hf.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem laplacian_cartesianDerivative (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (v : E) :
    Δ (cartesianDerivative v f)=cartesianDerivative v (Δ f) := by
  let e := EuclideanSpace.basisFun (Fin 12) ℝ
  have hi (j : Fin 12) :
      cartesianDerivative (e j) (cartesianDerivative (e j) (cartesianDerivative v f))=
        cartesianDerivative v (cartesianDerivative (e j) (cartesianDerivative (e j) f)) := by
    rw [cartesianDerivative_commute f hf (e j) v]
    exact cartesianDerivative_commute _ (cartesianDerivative_contDiff f hf (e j)) (e j) v
  rw [laplacian_eq_cartesianDerivatives _ (cartesianDerivative_contDiff f hf v),
    laplacian_eq_cartesianDerivatives f hf,
    cartesianDerivative_sum _ (fun j => cartesianDerivative_contDiff _
      (cartesianDerivative_contDiff f hf (e j)) (e j)) v]
  funext x
  exact Finset.sum_congr rfl (fun j _ => congrFun (hi j) x)

theorem laplacian_contDiff (f : E → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Δ f) := by
  rw [laplacian_eq_cartesianDerivatives f hf]
  exact ContDiff.sum fun j _ => cartesianDerivative_contDiff _
    (cartesianDerivative_contDiff f hf (EuclideanSpace.basisFun (Fin 12) ℝ j)) _

theorem cartesianDerivative_transport (f : E → ℂ) (hf : ContDiff ℝ ∞ f) (x v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y ((1/2 : ℝ) • y)) x v=
      fderiv ℝ (cartesianDerivative v f) x ((1/2 : ℝ) • x)+
        (1/2 : ℂ)*cartesianDerivative v f x := by
  have hd := (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
  have hv : HasFDerivAt (fun y : E => (1/2 : ℝ) • y)
      ((1/2 : ℝ) • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1/2 : ℝ)
  rw [fderiv_clm_apply hd hv.differentiableAt,hv.fderiv]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    smul_apply,ContinuousLinearMap.id_apply,map_smul,Complex.real_smul]
  have hs := ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).eq v x
  have hsecond := cartesianDerivative_second f hf x x v
  unfold cartesianDerivative at hsecond ⊢
  rw [hsecond,hs]
  push_cast
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_CartesianTransportCalculus
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dilation transport and its exact commutator with the Laplacian. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianDerivative_cartesianTransport (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (v : E) :
    cartesianDerivative v (cartesianTransport f)=fun x =>
      cartesianTransport (cartesianDerivative v f) x+
        (1/2 : ℂ)*cartesianDerivative v f x := by
  funext x
  exact cartesianDerivative_transport f hf x v

theorem cartesianTransport_sum (F : Fin 12 → E → ℂ)
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) :
    cartesianTransport (fun x => ∑ j : Fin 12, F j x)=
      fun x => ∑ j : Fin 12, cartesianTransport (F j) x := by
  funext x
  exact congrFun (cartesianDerivative_sum F hF ((1/2 : ℝ) • x)) x

theorem cartesianDerivative_twice_transport (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (v x : E) :
    cartesianDerivative v (cartesianDerivative v (cartesianTransport f)) x=
      cartesianTransport (cartesianDerivative v (cartesianDerivative v f)) x+
        cartesianDerivative v (cartesianDerivative v f) x := by
  have hd := cartesianDerivative_contDiff f hf v
  have ht := cartesianTransport_contDiff (cartesianDerivative v f) hd
  rw [cartesianDerivative_cartesianTransport f hf v]
  have hs : cartesianDerivative v (fun y =>
      cartesianTransport (cartesianDerivative v f) y+
        (1/2 : ℂ)*cartesianDerivative v f y) x=
      cartesianDerivative v (cartesianTransport (cartesianDerivative v f)) x+
        (1/2 : ℂ)*cartesianDerivative v (cartesianDerivative v f) x := by
    change fderiv ℝ (fun y => cartesianTransport (cartesianDerivative v f) y+
      (1/2 : ℂ)*cartesianDerivative v f y) x v=
      fderiv ℝ (cartesianTransport (cartesianDerivative v f)) x v+
        (1/2 : ℂ)*fderiv ℝ (cartesianDerivative v f) x v
    rw [fderiv_fun_add (ht.differentiable (by simp) x)
      ((hd.differentiable (by simp) x).const_mul (1/2 : ℂ)),
      fderiv_const_mul (hd.differentiable (by simp) x)]
    simp only [add_apply,smul_apply,smul_eq_mul]
  rw [hs,cartesianDerivative_cartesianTransport _ hd v]
  dsimp only
  ring

theorem laplacian_cartesianTransport (f : E → ℂ) (hf : ContDiff ℝ ∞ f) :
    Δ (cartesianTransport f)=fun x => cartesianTransport (Δ f) x+Δ f x := by
  let e := EuclideanSpace.basisFun (Fin 12) ℝ
  rw [laplacian_eq_cartesianDerivatives _ (cartesianTransport_contDiff f hf)]
  have hi (x : E) :
      (∑ j : Fin 12, cartesianDerivative (e j)
        (cartesianDerivative (e j) (cartesianTransport f)) x)=
      (∑ j : Fin 12, cartesianTransport
        (cartesianDerivative (e j) (cartesianDerivative (e j) f)) x)+
      ∑ j : Fin 12, cartesianDerivative (e j) (cartesianDerivative (e j) f) x := by
    simp_rw [cartesianDerivative_twice_transport f hf]
    exact Finset.sum_add_distrib
  funext x
  rw [hi]
  rw [laplacian_eq_cartesianDerivatives f hf,
    cartesianTransport_sum _ (fun j => cartesianDerivative_contDiff _
      (cartesianDerivative_contDiff f hf (e j)) (e j))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTranslationMode
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The translation eigenvectors of the exact finite-power similarity generator. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem stationary_translation_mode (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hstat : ∀ y, stationarySimilarityDefect a b m Q y=0)
    (v x : E) :
    similarityLinearization a b m Q (cartesianDerivative v Q) x=
      (1/2 : ℂ)*cartesianDerivative v Q x := by
  have hdQ := (hQ.differentiable (by simp) x).hasFDerivAt
  have hLap := ((laplacian_contDiff Q hQ).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt
  have hT : ContDiff ℝ ∞ (fun y => fderiv ℝ Q y ((1/2 : ℝ) • y)) :=
    (contDiff_infty_iff_fderiv.mp hQ).2.clm_apply (contDiff_id.const_smul (1/2 : ℝ))
  have hN := (hasFDerivAt_oddPowerNonlinearity m (Q x)).comp x hdQ
  have hD := ((hLap.add (((hT.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt.add
    (hdQ.const_mul (a : ℂ))).const_mul Complex.I)).add
    (hdQ.const_mul (b : ℂ))).sub hN
  change HasFDerivAt (stationarySimilarityDefect a b m Q) _ x at hD
  have he : stationarySimilarityDefect a b m Q=fun _ => 0 := funext hstat
  rw [he] at hD
  have hv := congrArg (fun L : E →L[ℝ] ℂ => L v)
    (hD.unique (hasFDerivAt_const (0 : ℂ) x))
  simp only [add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    zero_apply,smul_eq_mul] at hv
  have hL : fderiv ℝ (Δ Q) x v=Δ (cartesianDerivative v Q) x :=
    congrFun (laplacian_cartesianDerivative Q hQ v).symm x
  rw [hL,cartesianDerivative_transport Q hQ x v] at hv
  change Δ (cartesianDerivative v Q) x+
    Complex.I*(fderiv ℝ (cartesianDerivative v Q) x ((1/2 : ℝ) • x)+
      (1/2 : ℂ)*cartesianDerivative v Q x+(a : ℂ)*cartesianDerivative v Q x)+
    (b : ℂ)*cartesianDerivative v Q x-
    oddPowerDerivative m (Q x) (cartesianDerivative v Q x)=0 at hv
  have hh := congrArg (fun z : ℂ => Complex.I*z) hv
  simp only [mul_add,mul_sub,← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_zero] at hh
  unfold similarityLinearization
  linear_combination hh

theorem radialMatched_translationMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (v x : E) :
    similarityLinearization (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) (radialMatchedCartesian n z)
      (cartesianDerivative v (radialMatchedCartesian n z)) x=
        (1/2 : ℂ)*cartesianDerivative v (radialMatchedCartesian n z) x :=
  stationary_translation_mode _ _ _ _ (radialMatchedCartesian_contDiff n z hX hz)
    (radialMatchedCartesian_stationary n z hX hz) v x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialTimeMode
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact time-translation mode, from the stationary equation and homogeneity. -/

open scoped ContDiff Laplacian
namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem similarityLinearization_add (a b : ℝ) (m : ℕ) (Q f g : E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) :
    similarityLinearization a b m Q (fun y => f y+g y) x=
      similarityLinearization a b m Q f x+similarityLinearization a b m Q g x := by
  have hL : Δ (fun y => f y+g y) x=Δ f x+Δ g x :=
    (hf.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).laplacian_add (hg.contDiffAt.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  unfold similarityLinearization
  rw [hL,fderiv_fun_add (hf.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x) (hg.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x)]
  simp only [add_apply,map_add]
  ring

theorem stationary_transport_linearization (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hstat : ∀ y, stationarySimilarityDefect a b m Q y=0)
    (x : E) :
    similarityLinearization a b m Q (cartesianTransport Q) x=Complex.I*Δ Q x := by
  have hdQ := (hQ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt
  have hLap := ((laplacian_contDiff Q hQ).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt
  have hT := cartesianTransport_contDiff Q hQ
  have hN := (hasFDerivAt_oddPowerNonlinearity m (Q x)).comp x hdQ
  have hD := ((hLap.add (((hT.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt.add
    (hdQ.const_mul (a : ℂ))).const_mul Complex.I)).add
    (hdQ.const_mul (b : ℂ))).sub hN
  change HasFDerivAt (stationarySimilarityDefect a b m Q) _ x at hD
  have he : stationarySimilarityDefect a b m Q=fun _ => 0 := funext hstat
  rw [he] at hD
  have hv := congrArg (fun L : E →L[ℝ] ℂ => L ((1/2 : ℝ) • x))
    (hD.unique (hasFDerivAt_const (0 : ℂ) x))
  simp only [add_apply,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    zero_apply,smul_eq_mul] at hv
  change cartesianTransport (Δ Q) x+
    Complex.I*(cartesianTransport (cartesianTransport Q) x+(a : ℂ)*cartesianTransport Q x)+
    (b : ℂ)*cartesianTransport Q x-
    oddPowerDerivative m (Q x) (cartesianTransport Q x)=0 at hv
  unfold similarityLinearization
  rw [laplacian_cartesianTransport Q hQ]
  change Complex.I*(cartesianTransport (Δ Q) x+Δ Q x)-
    cartesianTransport (cartesianTransport Q) x-
    ((a : ℂ)-Complex.I*(b : ℂ))*cartesianTransport Q x-
    Complex.I*oddPowerDerivative m (Q x) (cartesianTransport Q x)=Complex.I*Δ Q x
  have hh := congrArg (fun z : ℂ => Complex.I*z) hv
  simp only [mul_add,mul_sub,← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_zero] at hh
  linear_combination hh

theorem stationary_scaling_linearization (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hstat : ∀ y, stationarySimilarityDefect a b m Q y=0)
    (hma : 2*(m : ℝ)*a=1) (x : E) :
    similarityLinearization a b m Q
      (fun y => ((a : ℂ)-Complex.I*(b : ℂ))*Q y) x=
      -Complex.I*oddPowerNonlinearity m (Q x) := by
  have he : (fun y => ((a : ℂ)-Complex.I*(b : ℂ))*Q y)=
      fun y => Q y*((a : ℂ)-Complex.I*(b : ℂ)) := by
    funext y
    exact mul_comm _ _
  rw [he,similarityLinearization_gauge a b m Q _ hQ contDiff_const x (hstat x)]
  have hr : 2*(m : ℝ)*‖Q x‖^(2*m)*a=‖Q x‖^(2*m) := by
    calc
      _ = (2*(m : ℝ)*a)*‖Q x‖^(2*m) := by ring
      _ = _ := by rw [hma,one_mul]
  have hc : (a : ℂ)+Complex.I*((-b : ℝ) : ℂ)=(a : ℂ)-Complex.I*(b : ℂ) := by
    push_cast
    ring
  have hp := oddPowerDerivative_gauge_real m (Q x) a (-b)
  rw [hc] at hp
  simp only [InnerProductSpace.laplacian_const,fderiv_fun_const,Pi.zero_apply,
    zero_apply,mul_zero,sub_self,Finset.sum_const_zero,zero_add,zero_sub]
  rw [hp,hr,oddPowerNonlinearity_eq]
  push_cast
  ring

theorem stationary_time_mode (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q) (hstat : ∀ y, stationarySimilarityDefect a b m Q y=0)
    (hma : 2*(m : ℝ)*a=1) (x : E) :
    let T := fun y => ((a : ℂ)-Complex.I*(b : ℂ))*Q y+cartesianTransport Q y
    similarityLinearization a b m Q T x=T x := by
  dsimp only
  rw [similarityLinearization_add a b m Q _ _ (contDiff_const.mul hQ)
    (cartesianTransport_contDiff Q hQ),stationary_scaling_linearization a b m Q hQ hstat hma,
    stationary_transport_linearization a b m Q hQ hstat]
  have hs := congrArg (fun z : ℂ => Complex.I*z) (hstat x)
  dsimp only [stationarySimilarityDefect] at hs
  simp only [mul_add,mul_sub,← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_zero] at hs
  unfold cartesianTransport
  linear_combination hs

theorem radialMatched_timeMode (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (x : E) :
    let Q := radialMatchedCartesian n z
    let T := fun y => ((radialShootingA n : ℂ)-
      Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ))*Q y+
        cartesianTransport Q y
    similarityLinearization (radialShootingA n) (radialShootingB (profileMatchingParameter z))
      (n+radialInnerShootingThreshold) Q T x=T x := by
  apply stationary_time_mode _ _ _ _ (radialMatchedCartesian_contDiff n z hX hz)
    (radialMatchedCartesian_stationary n z hX hz)
  unfold radialShootingA
  have hm : (n+radialInnerShootingThreshold : ℕ)≠0 :=
    (radialShootingInner_power_pos n (profileMatchingParameter z)).ne'
  have hmc : ((n+radialInnerShootingThreshold : ℕ) : ℝ)≠0 := Nat.cast_ne_zero.mpr hm
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealStableCoordinates
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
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

@[simp] theorem homogeneousComplexEmbed_norm (u : H) :
    ‖homogeneousComplexEmbed a k ha ha1 hk u‖ = ‖u‖ := by
  simp only [homogeneousComplexEmbed_apply, Prod.norm_def, homogeneousConjugation_norm, max_self]

theorem homogeneousComplexification_embed (A : H →L[ℝ] H) (u : H) :
    homogeneousComplexification a k ha ha1 hk A (homogeneousComplexEmbed a k ha ha1 hk u) =
      homogeneousComplexEmbed a k ha ha1 hk (A u) := by
  rw [homogeneousComplexification_apply, homogeneousComplexReal_embed,
    homogeneousComplexImag_embed]
  simp only [map_zero, smul_zero, add_zero, homogeneousComplexEmbed_apply]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexIndependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real independent physical vectors stay independent in the doubled space -/

namespace DefocusingNLS

section
variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
local notation "H" => HomogeneousY a k
local notation "ι" => homogeneousComplexEmbed a k ha ha1 hk
local notation "X" => homogeneousComplexReal a k ha ha1 hk
local notation "Y" => homogeneousComplexImag a k ha ha1 hk

theorem homogeneousComplexReal_smul_embed (c : ℂ) (u : H) :
    X (c • ι u) = c.re • u := by
  have he : c • ι u = c.re • ι u + c.im • (Complex.I • ι u) := by
    conv_lhs => rw [← c.re_add_im]
    simp only [add_smul, mul_smul, Complex.coe_smul]
    rfl
  rw [he, map_add, map_smul, map_smul, homogeneousComplexReal_I,
    homogeneousComplexReal_embed, homogeneousComplexImag_embed, neg_zero, smul_zero, add_zero]

theorem homogeneousComplexImag_smul_embed (c : ℂ) (u : H) :
    Y (c • ι u) = c.im • u := by
  have he : c • ι u = c.re • ι u + c.im • (Complex.I • ι u) := by
    conv_lhs => rw [← c.re_add_im]
    simp only [add_smul, mul_smul, Complex.coe_smul]
    rfl
  rw [he, map_add, map_smul, map_smul, homogeneousComplexImag_I,
    homogeneousComplexReal_embed, homogeneousComplexImag_embed, smul_zero, zero_add]

theorem homogeneousComplexEmbed_linearIndependent {J : Type*} [Fintype J]
    (v : J → H) (hv : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun j => ι (v j)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hr := congrArg X hc
  have hi := congrArg Y hc
  simp only [map_sum, homogeneousComplexReal_smul_embed, map_zero] at hr
  simp only [map_sum, homogeneousComplexImag_smul_embed, map_zero] at hi
  exact Complex.ext (Fintype.linearIndependent_iff.mp hv (fun j => (c j).re) hr j)
    (Fintype.linearIndependent_iff.mp hv (fun j => (c j).im) hi j)

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the physical homogeneous dilation -/

open Filter MeasureTheory Topology
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {R : ℝ // 1 ≤ R}

theorem homogeneousDilation_norm_le_one (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (R : Radius) (f : HomogeneousY a k) :
    ‖homogeneousDilation a k R.1 ha ha1 hk R.2 f‖ ≤ ‖f‖ := by
  exact (homogeneousDilation_norm_le a k R.1 ha ha1 hk R.2 f).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos R.2 (by linarith)))

private theorem dilation_polynomial_bound (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Radius) (ξ : E),
      (1 + ‖ξ‖) ^ N * ‖ψ (R.1 • ξ)‖ ≤ C := by
  let C := 2 ^ N * (Finset.Iic (N, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) ψ
  refine ⟨|C|, abs_nonneg C, fun R ξ => ?_⟩
  have hnorm : ‖ξ‖ ≤ ‖R.1 • ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le zero_lt_one R.2)]
    nlinarith [norm_nonneg ξ, R.2]
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (N, 0)) le_rfl le_rfl ψ (R.1 • ξ)
  have hb : (1 + ‖R.1 • ξ‖) ^ N * ‖ψ (R.1 • ξ)‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using h
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 1 + ‖R.1 • ξ‖) N)
      (norm_nonneg _)).trans (hb.trans (le_abs_self C))

private theorem continuous_dilation_schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    Continuous (fun R : Radius => homogeneousDilation a k R.1 ha ha1 hk R.2
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) := by
  let μ := homogeneousFourierMeasure a k
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  let N := μ.integrablePower
  obtain ⟨C, hC, hb⟩ := dilation_polynomial_bound ψ N
  have hc : Continuous (fun R : Radius => R.1 ^ (12 - 2 * a)) :=
    continuous_subtype_val.rpow_const
      (fun R => Or.inl (lt_of_lt_of_le zero_lt_one R.2).ne')
  rw [continuous_iff_continuousAt]
  intro R₀
  let M := R₀.1 ^ (12 - 2 * a) + 1
  let D := 2 * M * C
  have hnear : ∀ᶠ R : Radius in 𝓝 R₀, R.1 ^ (12 - 2 * a) ≤ M :=
    (hc.continuousAt.eventually (eventually_lt_nhds (by dsimp [M] <;> linarith))).mono
      (fun _ h => h.le)
  have hR₀ : R₀.1 ^ (12 - 2 * a) ≤ M := by dsimp [M] <;> linarith
  let Ψ := fun R : Radius => homogeneousFourierDilation a R.1
    (lt_of_lt_of_le zero_lt_one R.2) ψ
  have hpoly (R : Radius) (hR : R.1 ^ (12 - 2 * a) ≤ M) (ξ : E) :
      (1 + ‖ξ‖) ^ N * ‖Ψ R ξ‖ ≤ M * C := by
    change (1 + ‖ξ‖) ^ N * ‖homogeneousFourierDilation a R.1 _ ψ ξ‖ ≤ _
    rw [homogeneousFourierDilation_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith [R.2]) _)]
    calc
      _ = R.1 ^ (12 - 2 * a) * ((1 + ‖ξ‖) ^ N * ‖ψ (R.1 • ξ)‖) := by ring
      _ ≤ R.1 ^ (12 - 2 * a) * C := mul_le_mul_of_nonneg_left (hb R ξ)
        (Real.rpow_nonneg (by linarith [R.2]) _)
      _ ≤ M * C := mul_le_mul_of_nonneg_right hR hC
  have hdom (R : Radius) (hR : R.1 ^ (12 - 2 * a) ≤ M) (ξ : E) :
      ‖Ψ R ξ - Ψ R₀ ξ‖ ^ 2 ≤ D ^ 2 * (1 + ‖ξ‖) ^ (-(N : ℝ)) := by
    let P := (1 + ‖ξ‖) ^ N
    have hP : 1 ≤ P := one_le_pow₀ (by linarith [norm_nonneg ξ])
    have hPpos : 0 < P := lt_of_lt_of_le zero_lt_one hP
    have hdiff : P * ‖Ψ R ξ - Ψ R₀ ξ‖ ≤ D := by
      calc
        _ ≤ P * (‖Ψ R ξ‖ + ‖Ψ R₀ ξ‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hPpos.le
        _ ≤ D := by dsimp [P, D] <;> nlinarith [hpoly R hR ξ, hpoly R₀ hR₀ ξ]
    have hs := pow_le_pow_left₀ (mul_nonneg hPpos.le (norm_nonneg _)) hdiff 2
    have hp : P ≤ P ^ 2 := by nlinarith
    have hs' : P * ‖Ψ R ξ - Ψ R₀ ξ‖ ^ 2 ≤ D ^ 2 := by nlinarith [sq_nonneg ‖Ψ R ξ - Ψ R₀ ξ‖]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact (le_mul_inv_iff₀ hPpos).mpr (by simpa only [mul_comm] using hs')
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun ξ : E => D ^ 2 * (1 + ‖ξ‖) ^ (-(N : ℝ)))
    (F := fun R ξ => ‖Ψ R ξ - Ψ R₀ ξ‖ ^ 2) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall (fun R => ((Ψ R).continuous.sub (Ψ R₀).continuous).norm.pow 2 |>.aestronglyMeasurable))
    (hnear.mono (fun R hR => ae_of_all μ (fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom R hR ξ)))
    ((Measure.integrable_pow_neg_integrablePower μ).const_mul (D ^ 2))
    (ae_of_all μ (fun ξ => by
      have hcont : Continuous (fun R : Radius => Ψ R ξ) := by
        simp only [Ψ, homogeneousFourierDilation_apply]
        exact (Complex.continuous_ofReal.comp hc).mul
          (ψ.continuous.comp (continuous_subtype_val.smul continuous_const))
      have ht : Tendsto (fun R : Radius => ‖Ψ R ξ - Ψ R₀ ξ‖ ^ 2) (𝓝 R₀)
          (𝓝 (‖Ψ R₀ ξ - Ψ R₀ ξ‖ ^ 2)) :=
        ((hcont.sub (continuous_const (y := Ψ R₀ ξ))).norm.fun_pow 2).tendsto R₀
      simpa only [sub_self, norm_zero,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using ht))
  have hsq : Tendsto (fun R : Radius => ‖homogeneousDilation a k R.1 ha ha1 hk R.2
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) -
      homogeneousDilation a k R₀.1 ha ha1 hk R₀.2
        (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)‖ ^ 2) (𝓝 R₀) (𝓝 0) := by
    simpa only [homogeneousDilation_on_Schwartz, ← map_sub,
      homogeneousFrequencyEmbedding_norm_sq_integral, sub_apply, integral_zero, Ψ] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq

theorem continuous_homogeneousDilation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    Continuous (fun R : Radius => homogeneousDilation a k R.1 ha ha1 hk R.2 f) := by
  rw [continuous_iff_continuousAt]
  intro R₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨ψ, hψ⟩ := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).exists_dist_lt
    f (by positivity : 0 < ε / 4)
  let g := homogeneousFrequencyEmbedding a k ha ha1 hk ψ
  have hg : ∀ᶠ R : Radius in 𝓝 R₀,
      dist (homogeneousDilation a k R.1 ha ha1 hk R.2 g)
        (homogeneousDilation a k R₀.1 ha ha1 hk R₀.2 g) < ε / 4 :=
    (continuous_dilation_schwartz a k ha ha1 hk ψ).continuousAt.eventually
      (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hg] with R hR
  have hsmall : ‖f - g‖ < ε / 4 := by simpa only [dist_eq_norm, g] using hψ
  have h1 := homogeneousDilation_norm_le_one a k ha ha1 hk R (f - g)
  have h2 := homogeneousDilation_norm_le_one a k ha ha1 hk R₀ (f - g)
  have ht := dist_triangle (homogeneousDilation a k R.1 ha ha1 hk R.2 f)
    (homogeneousDilation a k R.1 ha ha1 hk R.2 g)
    (homogeneousDilation a k R₀.1 ha ha1 hk R₀.2 f)
  have ht' := dist_triangle (homogeneousDilation a k R.1 ha ha1 hk R.2 g)
    (homogeneousDilation a k R₀.1 ha ha1 hk R₀.2 g)
    (homogeneousDilation a k R₀.1 ha ha1 hk R₀.2 f)
  rw [dist_comm (homogeneousDilation a k R₀.1 ha ha1 hk R₀.2 g)] at ht'
  simp only [dist_eq_norm, ← map_sub] at *
  linarith

theorem continuous_homogeneousDilation_uncurry (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (fun p : Radius × HomogeneousY a k =>
      homogeneousDilation a k p.1.1 ha ha1 hk p.1.2 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ q : Radius × HomogeneousY a k in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    continuous_snd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds p.2 (by linarith))
  have hs : ∀ᶠ q : Radius × HomogeneousY a k in 𝓝 p,
      dist (homogeneousDilation a k q.1.1 ha ha1 hk q.1.2 p.2)
        (homogeneousDilation a k p.1.1 ha ha1 hk p.1.2 p.2) < ε / 2 :=
    ((continuous_homogeneousDilation a k ha ha1 hk p.2).comp continuous_fst).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hu, hs] with q hqu hqs
  have hb := homogeneousDilation_norm_le_one a k ha ha1 hk q.1 (q.2 - p.2)
  calc
    _ ≤ dist (homogeneousDilation a k q.1.1 ha ha1 hk q.1.2 q.2)
        (homogeneousDilation a k q.1.1 ha ha1 hk q.1.2 p.2) +
      dist (homogeneousDilation a k q.1.1 ha ha1 hk q.1.2 p.2)
        (homogeneousDilation a k p.1.1 ha ha1 hk p.1.2 p.2) := dist_triangle _ _ _
    _ ≤ dist q.2 p.2 + dist (homogeneousDilation a k q.1.1 ha ha1 hk q.1.2 p.2)
        (homogeneousDilation a k p.1.1 ha ha1 hk p.1.2 p.2) := by
      exact add_le_add (by simpa only [dist_eq_norm, ← map_sub] using hb) le_rfl
    _ < ε := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalDifferentiation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong differentiation from a faithful physical integral identity -/

open MeasureTheory Set

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem hasDerivAt_homogeneous_of_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u v : ℝ → HomogeneousY a k) (hv : Continuous v)
    (hd : ∀ t : ℝ, ∀ x : E, HasDerivAt
      (fun s => homogeneousPhysicalCLM a k ha ha1 hk (u s) x)
      (homogeneousPhysicalCLM a k ha ha1 hk (v t) x) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have he (s : ℝ) : u s = u 0 + ∫ r in (0 : ℝ)..s, v r := by
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    ext x
    let L := (homogeneousPointEvaluation a k ha ha1 hk x).restrictScalars ℝ
    have hL (w : HomogeneousY a k) : L w = homogeneousPhysicalCLM a k ha ha1 hk w x := rfl
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r (_ : r ∈ uIcc (0 : ℝ) s) => hd r x)
      ((L.continuous.comp hv).intervalIntegrable 0 s)
    rw [map_add]
    change L (u s) = L (u 0) + L (∫ r in (0 : ℝ)..s, v r)
    rw [← L.intervalIntegral_comp_comm (hv.intervalIntegrable 0 s)]
    simp only [hL] at hi ⊢
    linear_combination -hi
  have hi := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter (hv.continuousAt (x := t))).const_add (u 0)
  convert hi using 1
  all_goals try with_reducible_and_instances rfl
  exact funext he

theorem hasDerivWithinAt_homogeneous_of_physical_Ici (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u v : ℝ → HomogeneousY a k) (hu : ContinuousOn u (Ici 0)) (hv : Continuous v)
    (hd : ∀ t : ℝ, 0 < t → ∀ x : E, HasDerivAt
      (fun s => homogeneousPhysicalCLM a k ha ha1 hk (u s) x)
      (homogeneousPhysicalCLM a k ha ha1 hk (v t) x) t)
    (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt u (v t) (Ici 0) t := by
  have he (s : ℝ) (hs : 0 ≤ s) : u s = u 0 + ∫ r in (0 : ℝ)..s, v r := by
    apply homogeneousPhysicalCLM_injective a k ha ha1 hk
    ext x
    let L := (homogeneousPointEvaluation a k ha ha1 hk x).restrictScalars ℝ
    have hL (w : HomogeneousY a k) : L w = homogeneousPhysicalCLM a k ha ha1 hk w x := rfl
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      (L.continuous.comp_continuousOn (hu.mono (fun r hr => hr.1)))
      (fun r hr => hd r hr.1 x) ((L.continuous.comp hv).intervalIntegrable 0 s)
    rw [map_add]
    change L (u s) = L (u 0) + L (∫ r in (0 : ℝ)..s, v r)
    rw [← L.intervalIntegral_comp_comm (hv.intervalIntegrable 0 s)]
    simp only [Function.comp_def, hL] at hi ⊢
    linear_combination -hi
  have hi := (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter (hv.continuousAt (x := t))).const_add (u 0)
  exact hi.hasDerivWithinAt.congr_of_mem he ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilationDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Right differentiation of the physical similarity dilation -/

open Filter Set Topology

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] homogeneousDilation homogeneousSimilarityDilation

theorem continuous_homogeneousSimilarityDilation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (fun p : ℝ × HomogeneousY a k =>
      homogeneousSimilarityDilation a k ha ha1 hk p.1 p.2) := by
  let R : ℝ × HomogeneousY a k → {R : ℝ // 1 ≤ R} := fun p =>
    ⟨Real.exp (max p.1 0 / 2), Real.one_le_exp_iff.mpr (by positivity)⟩
  have hR : Continuous R := Continuous.subtype_mk (by fun_prop) _
  simpa only [Function.comp_def, R, homogeneousSimilarityDilation] using
    (continuous_homogeneousDilation_uncurry a k ha ha1 hk).comp
      (hR.prodMk continuous_snd)

theorem homogeneousSimilarityDilation_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (s : ℝ) (q : HomogeneousY a k) (x : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousSimilarityDilation a k ha ha1 hk s q) x =
      (Real.exp (-a * max s 0) : ℝ) *
        homogeneousPhysicalCLM a k ha ha1 hk q (Real.exp (-max s 0 / 2) • x) := by
  rw [homogeneousSimilarityDilation, homogeneousDilation_physical, ← Real.exp_mul,
    ← Real.exp_neg]
  rw [show max s 0 / 2 * (-2 * a) = -a * max s 0 by ring,
    show -(max s 0 / 2) = -max s 0 / 2 by ring]

@[simp] theorem homogeneousSimilarityDilation_zero (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q : HomogeneousY a k) :
    homogeneousSimilarityDilation a k ha ha1 hk 0 q = q := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  ext x
  rw [homogeneousSimilarityDilation_physical]
  simp

theorem hasDerivWithinAt_homogeneousSimilarityDilation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q g : HomogeneousY a k)
    (hg : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk g x =
      -(a : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk q x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) x x) :
    HasDerivWithinAt (fun s => homogeneousSimilarityDilation a k ha ha1 hk s q)
      g (Ici 0) 0 := by
  let Q := fun x : E => homogeneousPhysicalCLM a k ha ha1 hk q x
  have hQ : Differentiable ℝ Q :=
    (contDiff_homogeneousPhysical a k ha ha1 hk q).differentiable (by norm_num)
  have hc (u : HomogeneousY a k) :
      Continuous (fun s => homogeneousSimilarityDilation a k ha ha1 hk s u) :=
    (continuous_homogeneousSimilarityDilation a k ha ha1 hk).comp
      (continuous_id.prodMk continuous_const)
  have hd : ∀ t : ℝ, 0 < t → ∀ x : E, HasDerivAt
      (fun s => homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousSimilarityDilation a k ha ha1 hk s q) x)
      (homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousSimilarityDilation a k ha ha1 hk t g) x) t := by
    intro t ht x
    have hscale := (((hasDerivAt_id t).neg.div_const 2).exp).smul_const x
    have hcomp := (hQ (Real.exp (-t / 2) • x)).hasFDerivAt.comp_hasDerivAt t hscale
    have hamp := (((hasDerivAt_id t).const_mul (-a)).exp).ofReal_comp
    have h := hamp.mul hcomp
    have he : (fun s => homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousSimilarityDilation a k ha ha1 hk s q) x) =ᶠ[𝓝 t]
        (fun s => (Real.exp (-a * s) : ℂ) * Q (Real.exp (-s / 2) • x)) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [homogeneousSimilarityDilation_physical, max_eq_left hs.le]
    apply HasDerivAt.congr_of_eventuallyEq _ he
    refine h.congr_deriv (Eq.symm ?_)
    · rw [homogeneousSimilarityDilation_physical, max_eq_left ht.le, hg]
      dsimp only [Q, Function.comp_apply]
      simp only [Pi.neg_apply, id_eq, neg_div, neg_mul, one_div,
        ContinuousLinearMap.map_smul, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_one]
      push_cast
      ring
  have h := hasDerivWithinAt_homogeneous_of_physical_Ici a k ha ha1 hk
    (fun s => homogeneousSimilarityDilation a k ha ha1 hk s q)
    (fun s => homogeneousSimilarityDilation a k ha ha1 hk s g)
    (hc q).continuousOn (hc g) hd 0 le_rfl
  simpa only [homogeneousSimilarityDilation_zero] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLaplacianFrequency
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Fourier representative of a classical Laplacian in Y -/

open MeasureTheory
open scoped Laplacian RealInnerProductSpace

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_laplacian_frequency (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q qL : HomogeneousY a k)
    (hL : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk qL x =
      Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) x) :
    (qL : E → ℂ) =ᵐ[volume] (fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * q ξ) := by
  have hq := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp q)).1
  have hm : Integrable (fun ξ : E => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * q ξ) := by
    apply (integrable_homogeneousFourier_secondMoment a k ha ha1 hk q).mono'
      ((by fun_prop : Continuous (fun ξ : E => (-(‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable.mul
        hq.aestronglyMeasurable)
    filter_upwards [] with ξ
    change ‖(-((‖ξ‖ ^ 2 : ℝ) : ℂ)) * q ξ‖ ≤ ‖ξ‖ ^ 2 * ‖q ξ‖
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖ξ‖), le_refl]
  apply inverseRadianFourier_injective_ae
    (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp qL)).1 hm
  funext x
  change homogeneousPhysicalCLM a k ha ha1 hk qL x = _
  rw [hL, laplacian_homogeneousPhysical]
  simp only [inverseRadianFourier, radianFourierIntegral, inner_neg_right, neg_neg]
  push_cast
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSimilarityDilation_zero _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the Schrödinger Fourier multiplier -/

open Filter MeasureTheory Topology

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem norm_sq_integral (a k : ℝ) (f : HomogeneousY a k) :
    ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂homogeneousFourierMeasure a k := by
  have h := real_inner_self_eq_norm_sq f
  rw [L2.inner_def] at h
  simpa only [real_inner_self_eq_norm_sq] using h.symm

theorem continuous_homogeneousSchrodingerOperator (a k : ℝ) (f : HomogeneousY a k) :
    Continuous (fun t : ℝ => homogeneousSchrodingerOperator a k t f) := by
  let μ := homogeneousFourierMeasure a k
  have hi : Integrable (fun ξ => 4 * ‖f ξ‖ ^ 2) μ := by
    have h := (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.const_mul 4
  rw [continuous_iff_continuousAt]
  intro t₀
  let F := fun t ξ => (homogeneousSchrodingerPhase t ξ - homogeneousSchrodingerPhase t₀ ξ) * f ξ
  have hm (t : ℝ) : AEStronglyMeasurable (fun ξ => ‖F t ξ‖ ^ 2) μ :=
    (((homogeneousSchrodingerPhase_continuous t).sub
      (homogeneousSchrodingerPhase_continuous t₀)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).norm.pow 2
  have hb (t : ℝ) (ξ : E) : ‖F t ξ‖ ^ 2 ≤ 4 * ‖f ξ‖ ^ 2 := by
    have hp : ‖homogeneousSchrodingerPhase t ξ - homogeneousSchrodingerPhase t₀ ξ‖ ≤ 2 := by
      simpa only [homogeneousSchrodingerPhase_norm, one_add_one_eq_two] using
        norm_sub_le (homogeneousSchrodingerPhase t ξ) (homogeneousSchrodingerPhase t₀ ξ)
    dsimp only [F]
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [norm_nonneg (homogeneousSchrodingerPhase t ξ - homogeneousSchrodingerPhase t₀ ξ)])
      (sq_nonneg _)
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝 t₀) (fun ξ => 4 * ‖f ξ‖ ^ 2)
    (F := fun t ξ => ‖F t ξ‖ ^ 2) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall hm)
    (Eventually.of_forall fun t => ae_of_all μ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hb t ξ) hi
    (ae_of_all μ fun ξ => by
      have hc : Continuous (fun t : ℝ => F t ξ) := by
        dsimp only [F, homogeneousSchrodingerPhase]
        fun_prop
      simpa only [Pi.pow_apply, F, sub_self, zero_mul, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
        using (hc.norm.fun_pow 2).tendsto t₀)
  have hs : Tendsto (fun t : ℝ => ‖homogeneousSchrodingerOperator a k t f -
      homogeneousSchrodingerOperator a k t₀ f‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have he (t : ℝ) : ‖homogeneousSchrodingerOperator a k t f -
        homogeneousSchrodingerOperator a k t₀ f‖ ^ 2 = ∫ ξ, ‖F t ξ‖ ^ 2 ∂μ := by
      rw [norm_sq_integral]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (homogeneousSchrodingerOperator a k t f)
        (homogeneousSchrodingerOperator a k t₀ f),
        homogeneousSchrodingerVector_ae a k t f,
        homogeneousSchrodingerVector_ae a k t₀ f] with ξ hsub h₁ h₂
      rw [hsub]
      change ‖homogeneousSchrodingerVector a k t f ξ -
        homogeneousSchrodingerVector a k t₀ f ξ‖ ^ 2 = _
      rw [h₁, h₂, ← sub_mul]
    simp only [he, integral_zero] at *
    exact ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchrodingerDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSimilarityDilation_zero _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong Schrödinger differentiation for the physical Laplacian domain -/

open Filter MeasureTheory Set
open scoped Laplacian RealInnerProductSpace

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem hasDerivAt_homogeneousSchrodingerPhase (t : ℝ) (ξ : E) :
    HasDerivAt (fun s => homogeneousSchrodingerPhase s ξ)
      (homogeneousSchrodingerPhase t ξ * ((-(‖ξ‖ ^ 2 : ℝ) : ℂ) * Complex.I)) t := by
  have h := (((hasDerivAt_id t).neg.mul_const (‖ξ‖ ^ 2)).ofReal_comp.mul_const Complex.I).cexp
  convert h using 1 <;> first | (with_reducible_and_instances rfl) | (simp only [homogeneousSchrodingerPhase, Pi.neg_apply, id_eq, neg_mul, one_mul, Complex.ofReal_neg])

private theorem physical_derivative (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q qL : HomogeneousY a k)
    (hL : (qL : E → ℂ) =ᵐ[volume] (fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * q ξ))
    (t : ℝ) (x : E) :
    HasDerivAt (fun s => homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousSchrodingerOperator a k s q) x)
      (homogeneousPhysicalCLM a k ha ha1 hk
        (Complex.I • homogeneousSchrodingerOperator a k t qL) x) t := by
  let P := fun ξ : E => Complex.exp (((⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I)
  have hP : Continuous P := by dsimp only [P]; fun_prop
  have hnP (ξ : E) : ‖P ξ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  let F := fun s ξ => P ξ * homogeneousSchrodingerPhase s ξ * q ξ
  let D := fun s ξ => P ξ * homogeneousSchrodingerPhase s ξ * (Complex.I * qL ξ)
  have hq := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp q)).1
  have hqL := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp qL)).1
  have hFm (s : ℝ) : AEStronglyMeasurable (F s) volume :=
    (hP.mul (homogeneousSchrodingerPhase_continuous s)).aestronglyMeasurable.mul hq.aestronglyMeasurable
  have hDm (s : ℝ) : AEStronglyMeasurable (D s) volume :=
    (hP.mul (homogeneousSchrodingerPhase_continuous s)).aestronglyMeasurable.mul
      (hqL.const_mul Complex.I).aestronglyMeasurable
  have hDi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (x₀ := t) (s := univ) (F := F) (F' := D) (bound := fun ξ => ‖qL ξ‖)
    (by simp) (Eventually.of_forall hFm)
    (hq.norm.mono' (hFm t) (ae_of_all _ fun ξ => by
      dsimp only [F]; simp only [norm_mul, hnP, homogeneousSchrodingerPhase_norm, one_mul]; exact le_rfl))
    (hDm t)
    (ae_of_all _ fun ξ s _ => by
      dsimp only [D]; simp only [norm_mul, hnP, homogeneousSchrodingerPhase_norm, Complex.norm_I, one_mul]; exact le_rfl)
    hqL.norm
    (by
      filter_upwards [hL] with ξ hξ
      intro s _
      have hd := ((hasDerivAt_homogeneousSchrodingerPhase s ξ).const_mul (P ξ)).mul_const (q ξ)
      convert hd using 1
      all_goals try with_reducible_and_instances rfl
      dsimp only [D]
      rw [hξ]
      ring)
  let N : ℂ := (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ)
  have he (s : ℝ) : homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousSchrodingerOperator a k s q) x = N * ∫ ξ, F s ξ := by
    rw [homogeneousSchrodingerOperator_physical]
    simp only [inverseRadianFourier, radianFourierIntegral, inner_neg_right, neg_neg]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ξ
    dsimp only [F, P]
    ring
  have hd : homogeneousPhysicalCLM a k ha ha1 hk
      (Complex.I • homogeneousSchrodingerOperator a k t qL) x = N * ∫ ξ, D t ξ := by
    rw [map_smul]
    change Complex.I * homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousSchrodingerOperator a k t qL) x = _
    rw [homogeneousSchrodingerOperator_physical]
    simp only [inverseRadianFourier, radianFourierIntegral, inner_neg_right, neg_neg]
    change Complex.I * (N * ∫ ξ, P ξ * (homogeneousSchrodingerPhase t ξ * qL ξ)) = _
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ξ
    dsimp only [D]
    ring
  simp_rw [he]
  rw [hd]
  exact hDi.2.const_mul N

theorem hasDerivAt_homogeneousSchrodinger (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q qL : HomogeneousY a k)
    (hL : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk qL x =
      Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) x) (t : ℝ) :
    HasDerivAt (fun s => homogeneousSchrodingerOperator a k s q)
      (Complex.I • homogeneousSchrodingerOperator a k t qL) t := by
  apply hasDerivAt_homogeneous_of_physical a k ha ha1 hk
    (fun s => homogeneousSchrodingerOperator a k s q)
    (fun s => Complex.I • homogeneousSchrodingerOperator a k s qL)
    ((continuous_homogeneousSchrodingerOperator a k qL).const_smul Complex.I)
  exact physical_derivative a k ha ha1 hk q qL (homogeneous_laplacian_frequency a k ha ha1 hk q qL hL)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StrongOperatorDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiating a strongly continuous family on a varying vector -/

open Filter Set Topology

namespace DefocusingNLS

theorem hasDerivWithinAt_strong_apply
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : ℝ → V →L[ℝ] W) (v : ℝ → V) (dv : V) (w : W)
    (hA : Continuous (fun p : ℝ × V => A p.1 p.2))
    (hv : HasDerivWithinAt v dv (Ici 0) 0)
    (hw : HasDerivWithinAt (fun t => A t (v 0)) w (Ici 0) 0) :
    HasDerivWithinAt (fun t => A t (v t)) (w + A 0 dv) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hv hw ⊢
  have ht : Tendsto (fun t : ℝ => t) (𝓝[Ici 0 \ {0}] 0) (𝓝 0) :=
    nhdsWithin_le_nhds
  have hlim := hw.add ((hA.tendsto (0, dv)).comp (ht.prodMk_nhds hv))
  apply hlim.congr'
  filter_upwards [] with t
  simp only [Function.comp_apply, slope_def_module, sub_zero, map_smul, map_sub]
  module

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeDomain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_norm _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Classical Laplacian and dilation data give a strong free generator -/

open Filter Set Topology
open scoped Laplacian

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] homogeneousFreeOperator homogeneousSimilarityDilation
  homogeneousSchrodingerOperator

@[simp] theorem homogeneousSchrodingerOperator_zero (a k : ℝ) (q : HomogeneousY a k) :
    homogeneousSchrodingerOperator a k 0 q = q := by
  unfold homogeneousSchrodingerOperator
  apply MeasureTheory.Lp.ext
  filter_upwards [homogeneousSchrodingerVector_ae a k 0 q] with ξ hξ
  change homogeneousSchrodingerVector a k 0 q ξ = q ξ
  simpa only [homogeneousSchrodingerPhase, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, one_mul] using hξ

theorem homogeneousFreeOperator_factor (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hs : 0 ≤ s) (q : HomogeneousY a k) :
    homogeneousFreeOperator a b k s ha ha1 hk q =
      Complex.exp (Complex.I * (b : ℂ) * (s : ℂ)) •
        homogeneousSimilarityDilation a k ha ha1 hk s
          (homogeneousSchrodingerOperator a k (1 - Real.exp (-s)) q) := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  ext x
  rw [homogeneousFreeOperator_physical,
    (homogeneousPhysicalCLM a k ha ha1 hk).map_smul]
  change _ = Complex.exp (Complex.I * (b : ℂ) * (s : ℂ)) *
    homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousSimilarityDilation a k ha ha1 hk s
        (homogeneousSchrodingerOperator a k (1 - Real.exp (-s)) q)) x
  rw [homogeneousSimilarityDilation_physical, max_eq_left hs]
  have hA : homogeneousPhysicalAmplitude a b s =
      Complex.exp (Complex.I * (b : ℂ) * (s : ℂ)) * (Real.exp (-a * s) : ℂ) := by
    rw [homogeneousPhysicalAmplitude, Complex.exp_add, Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hA]
  ring

theorem homogeneousFree_hasDerivWithinAt_of_classical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (q qL g : HomogeneousY a k)
    (hL : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk qL x =
      Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) x)
    (hg : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk g x =
      -(a : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk q x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) x x) :
    HasDerivWithinAt (fun s => homogeneousFreeOperator a b k s ha ha1 hk q)
      (g + Complex.I • qL + (Complex.I * (b : ℂ)) • q) (Ici 0) 0 := by
  let v := fun s => homogeneousSchrodingerOperator a k (1 - Real.exp (-s)) q
  have hv : HasDerivAt v (Complex.I • qL) 0 := by
    have ht : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) 1 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
    have h := (hasDerivAt_homogeneousSchrodinger a k ha ha1 hk q qL hL (1 - Real.exp (-0))).scomp 0 ht
    simpa only [Function.comp_def, v, neg_zero, Real.exp_zero, sub_self, homogeneousSchrodingerOperator_zero, one_smul] using h
  have hv0 : v 0 = q := by simp [v]
  have hg' := hasDerivWithinAt_homogeneousSimilarityDilation a k ha ha1 hk q g hg
  rw [← hv0] at hg'
  have hD := hasDerivWithinAt_strong_apply
    (fun s => (homogeneousSimilarityDilation a k ha ha1 hk s).restrictScalars ℝ)
    v (Complex.I • qL) g (continuous_homogeneousSimilarityDilation a k ha ha1 hk)
    hv.hasDerivWithinAt hg'
  change HasDerivWithinAt
    (fun s => homogeneousSimilarityDilation a k ha ha1 hk s (v s))
    (g + homogeneousSimilarityDilation a k ha ha1 hk 0 (Complex.I • qL)) (Ici 0) 0 at hD
  rw [homogeneousSimilarityDilation_zero] at hD
  have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (b : ℂ) * (s : ℂ)))
      (Complex.I * (b : ℂ)) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (Complex.I * (b : ℂ))).cexp
    simpa only [id_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
      Complex.ofReal_one, mul_one] using h
  have h := he.hasDerivWithinAt.smul hD
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
    homogeneousSimilarityDilation_zero, hv0] at h
  apply h.congr_of_mem _ (by simp only [mem_Ici]; exact le_rfl)
  intro s hs
  exact homogeneousFreeOperator_factor a b k s ha ha1 hk hs q

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLaplacianDomain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Two extra Fourier orders put the physical Laplacian in Y -/

open MeasureTheory
open scoped Laplacian RealInnerProductSpace

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierWeight_laplacian (a k : ℝ) (ha : 0 < a) (hk : 8 < k) (ξ : E) :
    homogeneousFourierWeight a k ξ * ‖ξ‖ ^ 4 ≤ 2 * homogeneousFourierWeight a (k + 2) ξ := by
  by_cases hzero : ‖ξ‖ = 0
  · simp only [homogeneousFourierWeight, hzero, zero_pow (by norm_num : (4 : ℕ) ≠ 0), mul_zero]
    positivity
  have hr : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have hlo : ‖ξ‖ ^ (2 * (6 - a) + 4) ≤
      ‖ξ‖ ^ (2 * (6 - a)) + ‖ξ‖ ^ (2 * (k + 2)) := by
    by_cases h : ‖ξ‖ ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hr h (by linarith)).trans
        (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by linarith)).trans
        (le_add_of_nonneg_left (by positivity))
  have hhi : 2 * k + 4 = 2 * (k + 2) := by ring
  unfold homogeneousFourierWeight
  rw [mul_assoc, add_mul, ← Real.rpow_natCast ‖ξ‖ 4, ← Real.rpow_add hr,
    ← Real.rpow_add hr]
  norm_num only [Nat.cast_ofNat]
  rw [hhi]
  have hnon : 0 ≤ ‖ξ‖ ^ (2 * (6 - a)) := by positivity
  have hsum : ‖ξ‖ ^ (2 * (6 - a) + 4) + ‖ξ‖ ^ (2 * (k + 2)) ≤
      2 * (‖ξ‖ ^ (2 * (6 - a)) + ‖ξ‖ ^ (2 * (k + 2))) := by linarith
  calc
    _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        (2 * (‖ξ‖ ^ (2 * (6 - a)) + ‖ξ‖ ^ (2 * (k + 2)))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem homogeneous_memLp_laplacian (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a (k + 2)) :
    MemLp (fun ξ => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) 2 (homogeneousFourierMeasure a k) := by
  have hk2 : 8 < k + 2 := by linarith
  have hm := (continuous_homogeneousFourierWeight a k ha1 hk).measurable
  have hm2 := (continuous_homogeneousFourierWeight a (k + 2) ha1 hk2).measurable
  have hu := (Lp.memLp u).aestronglyMeasurable.mono_ac
    (volume_absolutelyContinuous_homogeneousFourierMeasure a (k + 2) ha1 hk2)
  have hmul : AEStronglyMeasurable (fun ξ : E => (-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ) volume :=
    (by fun_prop : Continuous (fun ξ : E => (-(‖ξ‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable.mul hu
  apply (memLp_two_iff_integrable_sq_norm
    (hmul.mono_ac (withDensity_absolutelyContinuous volume _))).mpr
  apply (integrable_withDensity_iff_integrable_smul' (μ := volume)
    hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul]
  have hs := (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)
  have hw := (integrable_withDensity_iff_integrable_smul' (μ := volume)
    hm2.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hs
  simp only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a (k + 2) _), smul_eq_mul] at hw
  apply (hw.const_mul 2).mono' (hm.aestronglyMeasurable.mul (hmul.norm.pow 2))
  filter_upwards [] with ξ
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (homogeneousFourierWeight_nonneg a k ξ) (sq_nonneg _))]
  have hn : ‖(-(‖ξ‖ ^ 2 : ℝ) : ℂ) * u ξ‖ ^ 2 = ‖ξ‖ ^ 4 * ‖u ξ‖ ^ 2 := by
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖ξ‖), mul_pow, ← pow_mul, Nat.reduceMul]
  rw [hn]
  calc
    _ = (homogeneousFourierWeight a k ξ * ‖ξ‖ ^ 4) * ‖u ξ‖ ^ 2 := by ring
    _ ≤ (2 * homogeneousFourierWeight a (k + 2) ξ) * ‖u ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (homogeneousFourierWeight_laplacian a k ha hk ξ) (sq_nonneg _)
    _ = _ := by ring

theorem exists_homogeneous_laplacian_of_higher_order (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a (k + 2)) :
    ∃ v : HomogeneousY a k, ∀ x,
      homogeneousPhysicalCLM a k ha ha1 hk v x =
        Δ (fun y : E => homogeneousPhysicalCLM a (k + 2) ha ha1 (by linarith) u y) x := by
  let h := homogeneous_memLp_laplacian a k ha ha1 hk u
  refine ⟨h.toLp _, ?_⟩
  intro x
  have he := h.coeFn_toLp.filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  change inverseRadianFourier (h.toLp _) x = _
  rw [inverseRadianFourier_congr_ae he, laplacian_homogeneousPhysical]
  simp only [inverseRadianFourier, radianFourierIntegral, inner_neg_right, neg_neg]
  push_cast
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedDomain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The reverse domain inclusion for the actual linearized evolution -/

open Set
open scoped Laplacian ZeroAtInfty

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
attribute [local irreducible] homogeneousFreeOperator homogeneousLinearizedStep

theorem homogeneousLinearized_derivWithin_of_free (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q u v : HomogeneousY a k)
    (hu : HasDerivWithinAt (fun t : ℝ => homogeneousFreeOperator a b k t ha ha1 hk u)
      v (Ici 0) 0) :
    HasDerivWithinAt (fun t : ℝ => homogeneousLinearizedStep a b k ha ha1 hk m q t.toNNReal u)
      (v + homogeneousLinearizedPotential a k ha ha1 hk m q u) (Ici 0) 0 := by
  have hD := (hasDerivAt_homogeneousDuhamel_zero a b k ha ha1 hk
    (homogeneousLinearizedHistory a b k ha ha1 hk m q u)
    (continuous_homogeneousLinearizedHistory a b k ha ha1 hk m q u)).hasDerivWithinAt
      (s := Ici 0)
  rw [homogeneousLinearizedHistory_zero] at hD
  apply (hu.add hD).congr_of_mem _ (by simp only [mem_Ici]; exact le_rfl)
  intro t ht
  have he := homogeneousLinearizedStep_duhamel a b k ha ha1 hk m q t.toNNReal u
  simpa only [Pi.add_apply, Real.coe_toNNReal t ht] using he

theorem homogeneousLinearized_hasDerivWithinAt_of_classical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q u uL v : HomogeneousY a k)
    (hL : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk uL x =
      Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x)
    (hv : ∀ x, homogeneousPhysicalCLM a k ha ha1 hk v x =
      Complex.I * Δ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x x +
        (-(a : ℂ) + Complex.I * (b : ℂ)) * homogeneousPhysicalCLM a k ha ha1 hk u x -
        Complex.I * oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q x)
          (homogeneousPhysicalCLM a k ha ha1 hk u x)) :
    HasDerivWithinAt (fun t : ℝ => homogeneousLinearizedStep a b k ha ha1 hk m q t.toNNReal u)
      v (Ici 0) 0 := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let g := v - B u - Complex.I • uL - (Complex.I * (b : ℂ)) • u
  have hg (x : E) : homogeneousPhysicalCLM a k ha ha1 hk g x =
      -(a : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk u x -
        (1 / 2 : ℂ) * fderiv ℝ (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x x := by
    simp only [g, B, map_sub, map_smul, ZeroAtInftyContinuousMap.sub_apply,
      ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
      homogeneousLinearizedPotential_physical, hv, hL]
    ring
  have h := homogeneousLinearized_derivWithin_of_free a b k ha ha1 hk m q u _
    (homogeneousFree_hasDerivWithinAt_of_classical a b k ha ha1 hk u uL g hL hg)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  dsimp only [g, B]
  module

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SemigroupGeneratorEigenvector
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A real generator eigenvector evolves by its scalar exponential -/

open Set Filter Topology
open scoped NNReal

namespace DefocusingNLS

theorem semigroup_eigenvector_of_generator
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : ℝ≥0 → V →L[ℝ] V)
    (hc : ∀ v, Continuous (fun t => S t v))
    (hzero : S 0 = ContinuousLinearMap.id ℝ V)
    (hadd : ∀ s t, S (s + t) = (S s).comp (S t))
    (u : V) (lam : ℝ)
    (hu : HasDerivWithinAt (fun t : ℝ => S t.toNNReal u) (lam • u) (Ici 0) 0)
    (t : ℝ≥0) : S t u = Real.exp (lam * (t : ℝ)) • u := by
  let f := fun s : ℝ => S s.toNNReal u
  have hf : Continuous f := (hc u).comp continuous_real_toNNReal
  have hf0 : f 0 = u := by simp only [f, Real.toNNReal_zero, hzero, ContinuousLinearMap.id_apply]
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f (lam • f s) (Ici s) s := by
    have h := (S s.toNNReal).hasFDerivAt.comp_hasDerivWithinAt 0 hu
    have hh : HasDerivWithinAt (fun r : ℝ => r - s) 1 (Ici s) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have he := h.scomp_of_eq s hh (fun r hr => show 0 ≤ r - s from sub_nonneg.mpr hr) (by simp)
    simp only [one_smul, map_smul] at he
    apply he.congr_of_mem _ (by simp only [mem_Ici]; exact le_rfl)
    intro r hr
    have hsum : s.toNNReal + (r - s).toNNReal = r.toNNReal := by
      rw [← Real.toNNReal_add hs (sub_nonneg.mpr hr), add_sub_cancel]
    change S r.toNNReal u = S s.toNNReal (S (r - s).toNNReal u)
    rw [← hsum, hadd]
    rfl
  let g := fun s : ℝ => Real.exp (-lam * s) • f s
  have hg : Continuous g := (by fun_prop : Continuous (fun s : ℝ => Real.exp (-lam * s))).smul hf
  have hgD (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt g 0 (Ici s) s := by
    have he := (((hasDerivAt_id s).const_mul (-lam)).exp).hasDerivWithinAt (s := Ici s)
    have h := he.smul (hd s hs)
    convert h using 1
    · rfl
    · simp only [id_eq, mul_one, smul_smul]
      module
  have hconst := constant_of_has_deriv_right_zero (a := 0) (b := (t : ℝ))
    hg.continuousOn (fun s hs => hgD s hs.1) t ⟨t.2, le_rfl⟩
  have hz : Real.exp (-lam * (t : ℝ)) • S t u = u := by
    simpa only [g, f, hf0, Real.toNNReal_coe, mul_zero, Real.exp_zero, one_smul] using hconst
  have he := congrArg (fun v : V => Real.exp (lam * (t : ℝ)) • v) hz
  simpa only [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalEigenvector
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical eigenvectors with two extra orders are semigroup eigenvectors -/

open Set
open scoped Laplacian ZeroAtInfty NNReal

namespace DefocusingNLS
local notation "E" => EuclideanSpace ℝ (Fin 12)
attribute [local irreducible] homogeneousLinearizedStep

theorem homogeneousLinearized_eigenvector_of_physical (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q u : HomogeneousY a k) (uH : HomogeneousY a (k + 2)) (lam : ℝ)
    (hH : ∀ x, homogeneousPhysicalCLM a (k + 2) ha ha1 (by linarith) uH x =
      homogeneousPhysicalCLM a k ha ha1 hk u x)
    (he : ∀ x, similarityLinearization a b m
      (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y)
      (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) x =
        (lam : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk u x) (t : ℝ≥0) :
    homogeneousLinearizedStep a b k ha ha1 hk m q t u = Real.exp (lam * (t : ℝ)) • u := by
  obtain ⟨uL, hL⟩ := exists_homogeneous_laplacian_of_higher_order a k ha ha1 hk uH
  have hEq : (fun y : E => homogeneousPhysicalCLM a (k + 2) ha ha1 (by linarith) uH y) =
      (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) := funext hH
  simp only [hEq] at hL
  have hd := homogeneousLinearized_hasDerivWithinAt_of_classical a b k ha ha1 hk m q u uL
    (lam • u) hL (fun x => by
      have hp := he x
      dsimp only [similarityLinearization] at hp
      simp only [ContinuousLinearMap.map_smul_of_tower,
        ZeroAtInftyContinuousMap.smul_apply, Complex.real_smul]
      rw [map_smul] at hp
      simp only [Complex.real_smul] at hp
      push_cast at hp
      linear_combination -hp)
  apply semigroup_eigenvector_of_generator
    (homogeneousLinearizedStep a b k ha ha1 hk m q)
    (fun v => (continuous_homogeneousLinearizedStep_apply a b k ha ha1 hk m q).comp
      (continuous_id.prodMk continuous_const))
    (homogeneousLinearizedStep_zero a b k ha ha1 hk m q)
    (fun s t => by rw [add_comm, homogeneousLinearizedStep_add]) u lam hd t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousProfileDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Cartesian derivatives of symbol profiles belong to the faithful space -/

open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cartesianDerivative_symbol_decay (a : ℝ) (Q : E → ℂ)
    (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) (v : E) :
    ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n (cartesianDerivative v Q) y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)) := by
  intro n
  obtain ⟨D, hD⟩ := hsymbol (n + 1)
  refine ⟨‖v‖ * max D 0, ?_⟩
  intro y hy
  have hderiv : ‖iteratedFDeriv ℝ n (cartesianDerivative v Q) y‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) Q y‖ := by
    exact (norm_iteratedFDeriv_clm_apply_const
      ((contDiff_infty_iff_fderiv.mp hQ).2.contDiffAt) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans_eq
        (congrArg (‖v‖ * ·) norm_iteratedFDeriv_fderiv)
  have hb : ‖iteratedFDeriv ℝ (n + 1) Q y‖ ≤
      max D 0 * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) :=
    (hD y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hp : ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ)) ≤ ‖y‖ ^ (-2 * a - (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hy (by push_cast <;> linarith)
  calc
    _ ≤ ‖v‖ * (max D 0 * ‖y‖ ^ (-2 * a - ((n + 1 : ℕ) : ℝ))) :=
      hderiv.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    _ ≤ ‖v‖ * (max D 0 * ‖y‖ ^ (-2 * a - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (le_max_right _ _)) (norm_nonneg _)
    _ = _ := by ring

theorem homogeneous_profile_directional_derivative (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) (v : E) :
    ∃ q : HomogeneousY a k, ∀ y,
      homogeneousPhysicalCLM a k ha ha1 hk q y = cartesianDerivative v Q y :=
  exists_homogeneous_of_symbol_decay_at_infinity a k ha ha1 hk _
    (cartesianDerivative_contDiff Q hQ v) (cartesianDerivative_symbol_decay a Q hQ hsymbol v)

theorem homogeneous_profile_laplacian (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ q : HomogeneousY a k, ∀ y, homogeneousPhysicalCLM a k ha ha1 hk q y = Δ Q y := by
  classical
  let e := EuclideanSpace.basisFun (Fin 12) ℝ
  have hex (j : Fin 12) := homogeneous_profile_directional_derivative a k ha ha1 hk
    (cartesianDerivative (e j) Q) (cartesianDerivative_contDiff Q hQ (e j))
    (cartesianDerivative_symbol_decay a Q hQ hsymbol (e j)) (e j)
  choose q hq using hex
  refine ⟨∑ j, q j, ?_⟩
  intro y
  rw [map_sum, laplacian_eq_cartesianDerivatives Q hQ]
  change (∑ j, homogeneousPhysicalCLM a k ha ha1 hk (q j) y) = _
  exact Finset.sum_congr rfl (fun j _ => hq j y)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousProfileSymmetries
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical symmetry directions in the faithful homogeneous space -/

open scoped ContDiff Laplacian

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneous_profile_translation_map (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ D : E →L[ℝ] HomogeneousY a k, ∀ v y,
      homogeneousPhysicalCLM a k ha ha1 hk (D v) y = cartesianDerivative v Q y := by
  classical
  let b := (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis
  choose q hq using fun j : Fin 12 =>
    homogeneous_profile_directional_derivative a k ha ha1 hk Q hQ hsymbol (b j)
  let D : E →L[ℝ] HomogeneousY a k := (b.constr ℝ q).toContinuousLinearMap
  refine ⟨D, ?_⟩
  intro v y
  let ev := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
  have he : ev.toLinearMap.comp D.toLinearMap = (fderiv ℝ Q y).toLinearMap := by
    apply b.ext
    intro j
    change homogeneousPhysicalCLM a k ha ha1 hk ((b.constr ℝ q) (b j)) y =
      cartesianDerivative (b j) Q y
    rw [b.constr_basis]
    exact hq j y
  exact DFunLike.congr_fun he v

theorem stationary_time_field_eq (a b : ℝ) (m : ℕ) (Q : E → ℂ)
    (hstat : ∀ y, stationarySimilarityDefect a b m Q y = 0) (y : E) :
    ((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y =
      Complex.I * (Δ Q y - oddPowerNonlinearity m (Q y)) := by
  have hs := congrArg (fun z : ℂ => Complex.I * z) (hstat y)
  dsimp only [stationarySimilarityDefect] at hs
  simp only [mul_add, mul_sub, ← mul_assoc, Complex.I_mul_I, neg_one_mul, mul_zero] at hs
  unfold cartesianTransport
  linear_combination -hs

theorem homogeneous_profile_time_direction (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (q : HomogeneousY a k)
    (hq : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y)
    (hstat : ∀ y, stationarySimilarityDefect a b m Q y = 0) :
    ∃ t : HomogeneousY a k, ∀ y, homogeneousPhysicalCLM a k ha ha1 hk t y =
      ((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y := by
  obtain ⟨qL, hL⟩ := homogeneous_profile_laplacian a k ha ha1 hk Q hQ hsymbol
  refine ⟨Complex.I • (qL - homogeneousOddPower a k ha ha1 hk m q), ?_⟩
  intro y
  rw [map_smul, map_sub]
  change Complex.I * (homogeneousPhysicalCLM a k ha ha1 hk qL y -
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m q) y) = _
  rw [hL, homogeneousOddPower_physical, hq, stationary_time_field_eq a b m Q hstat]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymmetryIndependence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Independence of the fourteen physical modulation directions -/

open scoped ContDiff ZeroAtInfty
open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem vanishing_directional_derivative_eq_zero (Q : C₀(E, ℂ))
    (hQ : Differentiable ℝ Q) (h0 : Q 0 ≠ 0) (v : E)
    (hv : ∀ y, fderiv ℝ Q y v = 0) : v = 0 := by
  by_contra hne
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => Q (s • v)) 0 t := by
    simpa only [id_eq, one_smul, hv, Function.comp_def] using!
      (hQ (t • v)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const v)
  have he : (fun t : ℝ => Q (t • v)) = fun _ => Q 0 := by
    funext t
    simpa only [zero_smul] using is_const_of_deriv_eq_zero
      (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  have hline : Topology.IsClosedEmbedding (fun t : ℝ => t • v) :=
    isClosedEmbedding_smul_left hne
  have ht := (zero_at_infty Q).comp hline.tendsto_cocompact
  change Tendsto (fun t : ℝ => Q (t • v)) (cocompact ℝ) (𝓝 0) at ht
  rw [he] at ht
  exact h0 (tendsto_nhds_unique tendsto_const_nhds ht)

theorem even_fderiv_at_zero (Q : E → ℂ) (hQ : DifferentiableAt ℝ Q 0)
    (heven : ∀ y, Q (-y) = Q y) (v : E) : fderiv ℝ Q 0 v = 0 := by
  have he : (fun y : E => Q (-y)) = Q := funext heven
  have hd := hQ.hasFDerivAt
  have hd' : HasFDerivAt Q (fderiv ℝ Q 0) (-(0 : E)) := by simpa only [neg_zero] using hd
  have hc := hd'.comp (0 : E) ((hasFDerivAt_id (𝕜 := ℝ) (0 : E)).neg)
  change HasFDerivAt (fun y : E => Q (-y)) _ 0 at hc
  rw [he] at hc
  have hi := congrArg (fun A : E →L[ℝ] ℂ => A v) (hc.unique hd)
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at hi
  linear_combination - (1 / 2 : ℂ) * hi

theorem physical_symmetry_directions_independent (a b : ℝ) (ha : 0 < a)
    (Q : C₀(E, ℂ)) (hQ : Differentiable ℝ Q) (h0 : Q 0 ≠ 0)
    (heven : ∀ y, Q (-y) = Q y) (s t : ℝ) (v : E)
    (h : ∀ y, (s : ℂ) * (Complex.I * Q y) +
      (t : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
        cartesianDerivative v Q y = 0) : s = 0 ∧ t = 0 ∧ v = 0 := by
  have hD : cartesianDerivative v Q 0 = 0 := even_fderiv_at_zero Q (hQ 0) heven v
  have hT : cartesianTransport Q 0 = 0 := by simp [cartesianTransport]
  have hc : (s : ℂ) * Complex.I + (t : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ)) = 0 := by
    apply (mul_eq_zero.mp (show ((s : ℂ) * Complex.I +
      (t : ℂ) * ((a : ℂ) - Complex.I * (b : ℂ))) * Q 0 = 0 by
        have hz := h 0
        rw [hD, hT] at hz
        linear_combination hz)).resolve_right h0
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, zero_mul, mul_zero,
    sub_zero, zero_sub, zero_add, Complex.zero_re] at hr
  have ht : t = 0 := (mul_eq_zero.mp hr).resolve_right ha.ne'
  have hs : s = 0 := by
    subst t
    simpa using congrArg Complex.im hc
  refine ⟨hs, ht, vanishing_directional_derivative_eq_zero Q hQ h0 v ?_⟩
  intro y
  simpa only [hs, ht, Complex.ofReal_zero, zero_mul, zero_add, cartesianDerivative] using! h y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneous_physical_symmetry_frame (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (h0 : Q 0 ≠ 0) (heven : ∀ y, Q (-y) = Q y)
    (hstat : ∀ y, stationarySimilarityDefect a b m Q y = 0)
    (q : HomogeneousY a k)
    (hq : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y) :
    ∃ F : ProfileSymmetryParameters →L[ℝ] HomogeneousY a k,
      Function.Injective F ∧ ∀ p y, homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
        (p.1 : ℂ) * (Complex.I * Q y) +
        (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
          cartesianDerivative p.2.1 Q y := by
  obtain ⟨D, hD⟩ := homogeneous_profile_translation_map a k ha ha1 hk Q hQ hsymbol
  obtain ⟨t, ht⟩ := homogeneous_profile_time_direction a b k ha ha1 hk m Q hQ hsymbol q hq hstat
  let F := profileSymmetryFrame (Complex.I • q) t D
  have hF (p : ProfileSymmetryParameters) (y : E) :
      homogeneousPhysicalCLM a k ha ha1 hk (F p) y =
        (p.1 : ℂ) * (Complex.I * Q y) +
        (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) +
          cartesianDerivative p.2.1 Q y := by
    change homogeneousPhysicalCLM a k ha ha1 hk
      (p.1 • (Complex.I • q) + D p.2.1 + p.2.2 • t) y = _
    simp only [map_add, ContinuousLinearMap.map_smul_of_tower,
      ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
      map_smul, smul_eq_mul, Complex.real_smul, hq, hD, ht]
    ring
  refine ⟨F, (injective_iff_map_eq_zero F).mpr ?_, hF⟩
  intro p hp
  let Q₀ := homogeneousPhysicalCLM a k ha ha1 hk q
  have heq : ⇑Q₀ = Q := funext hq
  have hz (y : E) : (p.1 : ℂ) * (Complex.I * Q₀ y) +
      (p.2.2 : ℂ) * (((a : ℂ) - Complex.I * (b : ℂ)) * Q₀ y + cartesianTransport Q₀ y) +
        cartesianDerivative p.2.1 Q₀ y = 0 := by
    rw [heq, ← hF, hp, map_zero]
    rfl
  obtain ⟨hs, ht, hv⟩ := physical_symmetry_directions_independent a b ha Q₀
    (heq.symm ▸ hQ.differentiable (by simp)) (by simpa only [heq] using h0)
    (by simpa only [heq] using heven) p.1 p.2.2 p.2.1 hz
  exact Prod.ext hs (Prod.ext hv ht)

theorem radialMatched_physical_symmetry_frame (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (k : ℝ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < k)
    (q : HomogeneousY (radialShootingA n) k)
    (hq : ∀ y, homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk q y =
      radialMatchedCartesian n z y) :
    ∃ F : ProfileSymmetryParameters →L[ℝ] HomogeneousY (radialShootingA n) k,
      Function.Injective F ∧ ∀ p y,
        homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk (F p) y =
          (p.1 : ℂ) * (Complex.I * radialMatchedCartesian n z y) +
          (p.2.2 : ℂ) * (((radialShootingA n : ℂ) -
            Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ)) *
              radialMatchedCartesian n z y + cartesianTransport (radialMatchedCartesian n z) y) +
          cartesianDerivative p.2.1 (radialMatchedCartesian n z) y := by
  apply homogeneous_physical_symmetry_frame _ _ k ha ha1 hk
    (n + radialInnerShootingThreshold) _ (radialMatchedCartesian_contDiff n z hX hz)
    ?_ ?_ ?_ (radialMatchedCartesian_stationary n z hX hz) q hq
  · intro j
    obtain ⟨D, _, hD⟩ := radialMatchedCartesian_symbol n z hX hz j
    exact ⟨D, hD⟩
  · simpa only [radialMatchedCartesian, norm_zero] using radialMatchedProfile_ne_zero n z hX 0 le_rfl
  · intro y
    simp only [radialMatchedCartesian, norm_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalSpan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourteen physical directions fill any containing contour of dimension at most fourteen -/

namespace DefocusingNLS

theorem profileSymmetryParameters_finrank : Module.finrank ℝ ProfileSymmetryParameters = 14 := by
  simp only [ProfileSymmetryParameters, Module.finrank_prod, Module.finrank_self,
    finrank_euclideanSpace_fin]

theorem homogeneous_physical_frame_spans (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (F : ProfileSymmetryParameters →L[ℝ] HomogeneousY a k) (hF : Function.Injective F)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    [FiniteDimensional ℂ P.range]
    (hfix : ∀ p, P (homogeneousComplexEmbed a k ha ha1 hk (F p)) =
      homogeneousComplexEmbed a k ha ha1 hk (F p))
    (hdim : Module.finrank ℂ P.range ≤ 14) :
    Submodule.span ℂ (Set.range (fun p => homogeneousComplexEmbed a k ha ha1 hk (F p))) = P.range := by
  classical
  let ι := homogeneousComplexEmbed a k ha ha1 hk
  let W := Submodule.span ℂ (Set.range (fun p => ι (F p)))
  have hWP : W ≤ P.range := by
    apply Submodule.span_le.mpr
    rintro w ⟨p, rfl⟩
    exact ⟨ι (F p), hfix p⟩
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWP
  let b := Module.finBasis ℝ ProfileSymmetryParameters
  have hli : LinearIndependent ℝ (fun j => F (b j)) :=
    b.linearIndependent.map' F.toLinearMap (LinearMap.ker_eq_bot.mpr hF)
  have hcli := homogeneousComplexEmbed_linearIndependent a k ha ha1 hk _ hli
  let v := fun j => (⟨ι (F (b j)), Submodule.subset_span ⟨b j, rfl⟩⟩ : W)
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp W.subtype
    exact hcli
  have hlo : 14 ≤ Module.finrank ℂ W := by
    simpa only [Fintype.card_fin, profileSymmetryParameters_finrank] using hv.fintype_card_le_finrank
  have hhi := Submodule.finrank_mono hWP
  change W = P.range
  exact Submodule.eq_of_le_of_finrank_eq hWP (by omega)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalRealSpan
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real and imaginary coordinates of the complex physical symmetry span -/

namespace DefocusingNLS

section
variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
local notation "H" => HomogeneousY a k
local notation "ι" => homogeneousComplexEmbed a k ha ha1 hk
local notation "X" => homogeneousComplexReal a k ha ha1 hk
local notation "Y" => homogeneousComplexImag a k ha ha1 hk

theorem homogeneousComplexReal_smul (c : ℂ) (z : H × H) :
    X (c • z) = c.re • X z - c.im • Y z := by
  have he : c • z = c.re • z + c.im • (Complex.I • z) := by
    conv_lhs => rw [← c.re_add_im]
    simp only [add_smul, mul_smul, Complex.coe_smul]
    rfl
  rw [he, map_add, map_smul, map_smul, homogeneousComplexReal_I, smul_neg, sub_eq_add_neg]

theorem homogeneousComplexImag_smul (c : ℂ) (z : H × H) :
    Y (c • z) = c.im • X z + c.re • Y z := by
  have he : c • z = c.re • z + c.im • (Complex.I • z) := by
    conv_lhs => rw [← c.re_add_im]
    simp only [add_smul, mul_smul, Complex.coe_smul]
    rfl
  rw [he, map_add, map_smul, map_smul, homogeneousComplexImag_I, add_comm]

theorem homogeneousComplexEmbed_coordinates (z : H × H) :
    ι (X z) + Complex.I • ι (Y z) = z := by
  apply Prod.ext
  · exact homogeneousComplexCoordinates_first a k ha ha1 hk z
  · exact homogeneousComplexCoordinates_second a k ha ha1 hk z

theorem homogeneous_frame_real_coordinates
    (F : ProfileSymmetryParameters →L[ℝ] H) (z : H × H)
    (hz : z ∈ Submodule.span ℂ (Set.range (fun p => ι (F p)))) :
    X z ∈ F.range ∧ Y z ∈ F.range := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩
    simp only [homogeneousComplexReal_embed, homogeneousComplexImag_embed]
    exact ⟨⟨p, rfl⟩, F.range.zero_mem⟩
  | zero => simp only [map_zero]; exact ⟨F.range.zero_mem, F.range.zero_mem⟩
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact ⟨F.range.add_mem hx.1 hy.1, F.range.add_mem hx.2 hy.2⟩
  | smul c z _ hz =>
    rw [homogeneousComplexReal_smul, homogeneousComplexImag_smul]
    exact ⟨F.range.sub_mem (F.range.smul_mem _ hz.1) (F.range.smul_mem _ hz.2),
      F.range.add_mem (F.range.smul_mem _ hz.1) (F.range.smul_mem _ hz.2)⟩

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryBackward
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward symmetry evolution is a contraction in product coordinates. -/

namespace DefocusingNLS
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem symmetryCoordinateEvolution_inverse (G : V →L[ℂ] V) (t : ℝ)
    (u : SymmetryCoordinates G) :
    symmetryCoordinateEvolution G t (symmetryCoordinateEvolution G (-t) u)=u := by
  change (u.1, ((Real.exp t : ℂ) • ((Real.exp (-t) : ℂ) • u.2.1),
    (Real.exp (t/2) : ℂ) • ((Real.exp ((-t)/2) : ℂ) • u.2.2)))=u
  rw [smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_add,← Real.exp_add]
  simp only [add_neg_cancel,neg_div,Real.exp_zero,Complex.ofReal_one,one_smul]

theorem symmetryCoordinateEvolution_backward_norm (G : V →L[ℂ] V)
    (t : ℝ) (ht : 0≤t) : ‖symmetryCoordinateEvolution G (-t)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u.1, ((Real.exp (-t) : ℂ) • u.2.1,
    (Real.exp ((-t)/2) : ℂ) • u.2.2))‖ ≤ 1*‖u‖
  simp only [Prod.norm_def,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),one_mul]
  apply max_le_max le_rfl
  apply max_le_max
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  · exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

theorem symmetryCoordinateEvolution_intertwines [CompleteSpace V]
    (G : V →L[ℂ] V) (t : ℝ) (u : SymmetryCoordinates G) :
    NormedSpace.exp (t • G) (symmetryCoordinateSum G u)=
      symmetryCoordinateSum G (symmetryCoordinateEvolution G t u) := by
  have h0 : G (u.1 : V)=(0 : ℂ) • (u.1 : V) :=
    Module.End.mem_eigenspace_iff.mp u.1.property
  have h1 : G (u.2.1 : V)=(1 : ℂ) • (u.2.1 : V) :=
    Module.End.mem_eigenspace_iff.mp u.2.1.property
  have hh : G (u.2.2 : V)=(1/2 : ℂ) • (u.2.2 : V) :=
    Module.End.mem_eigenspace_iff.mp u.2.2.property
  change NormedSpace.exp (t • G) ((u.1 : V)+(u.2.1 : V)+(u.2.2 : V))=
    (u.1 : V)+(Real.exp t : ℂ) • (u.2.1 : V)+(Real.exp (t/2) : ℂ) • (u.2.2 : V)
  rw [map_add,map_add,real_smul_operator_exp_apply_of_eigenvector G 0 _ h0,
    real_smul_operator_exp_apply_of_eigenvector G 1 _ h1,
    real_smul_operator_exp_apply_of_eigenvector G (1/2) _ hh]
  have hct : (t : ℂ)*(1/2 : ℂ)=((t/2 : ℝ) : ℂ) := by push_cast <;> ring
  simp only [mul_zero,Complex.exp_zero,one_smul,mul_one,hct,← Complex.ofReal_exp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A diagonal nonnegative symmetry orbit cannot decay to zero -/

open Filter Topology
open scoped NNReal

namespace DefocusingNLS

theorem finite_symmetry_exp_decay_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v → lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (u : V) (D δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ t : ℝ≥0, ‖NormedSpace.exp ((t : ℝ) • G) u‖ ≤ D * Real.exp (-δ * (t : ℝ))) :
    u = 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e := symmetryCoordinateEquiv G hspan hspec
  let c := e.symm u
  have hb (t : ℝ≥0) : ‖c‖ ≤ ‖e.symm.toContinuousLinearMap‖ *
      (D * Real.exp (-δ * (t : ℝ))) := by
    have he : symmetryCoordinateEvolution G t c = e.symm (NormedSpace.exp ((t : ℝ) • G) u) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (symmetryCoordinateEvolution_intertwines G t c).symm.trans
        (congrArg (fun x : V => (NormedSpace.exp ((t : ℝ) • G) : V →L[ℂ] V) x)
          (e.apply_symm_apply u))
    have hi : c = symmetryCoordinateEvolution G (-(t : ℝ))
        (e.symm (NormedSpace.exp ((t : ℝ) • G) u)) := by
      rw [← he]
      simpa only [neg_neg] using (symmetryCoordinateEvolution_inverse G (-(t : ℝ)) c).symm
    calc
      ‖c‖ = ‖symmetryCoordinateEvolution G (-(t : ℝ))
          (e.symm (NormedSpace.exp ((t : ℝ) • G) u))‖ := congrArg norm hi
      _ ≤ ‖e.symm (NormedSpace.exp ((t : ℝ) • G) u)‖ := by
        simpa only [one_mul] using (symmetryCoordinateEvolution G (-(t : ℝ))).le_of_opNorm_le
          (symmetryCoordinateEvolution_backward_norm G t t.2) _
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖NormedSpace.exp ((t : ℝ) • G) u‖ :=
        e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdecay t) (norm_nonneg e.symm.toContinuousLinearMap)
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => ‖e.symm.toContinuousLinearMap‖ *
      (D * Real.exp (-δ * (n : ℝ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp (ht.const_mul_atTop_of_neg (by linarith))))
  have hc : ‖c‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall fun n => hb n)
  have hc0 : c = 0 := norm_eq_zero.mp (le_antisymm hc (norm_nonneg _))
  exact e.symm.injective (hc0.trans (map_zero e.symm).symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousRealPhysicalContour
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The real contour range is the real physical symmetry space -/

open scoped NNReal

namespace DefocusingNLS

theorem homogeneous_projection_real_frame_range (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    (hP : IsIdempotentElem P)
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b k ha ha1 hk m q t) P)
    [FiniteDimensional ℂ P.range]
    (hgen : HasSymmetryRangeGenerator (homogeneousComplexLinearizedStep a b k ha ha1 hk m q) P hcomm)
    (D δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ t : ℝ≥0, ∀ z, P z = 0 →
      ‖homogeneousComplexLinearizedStep a b k ha ha1 hk m q t z‖ ≤
        D * Real.exp (-δ * (t : ℝ)) * ‖z‖)
    (F : ProfileSymmetryParameters →L[ℝ] HomogeneousY a k)
    (hspan : Submodule.span ℂ (Set.range (fun p => homogeneousComplexEmbed a k ha ha1 hk (F p))) = P.range)
    (u : HomogeneousY a k) :
    ∃ p, P (homogeneousComplexEmbed a k ha ha1 hk u) = homogeneousComplexEmbed a k ha ha1 hk (F p) := by
  let ι := homogeneousComplexEmbed a k ha ha1 hk
  let X := homogeneousComplexReal a k ha ha1 hk
  let Y := homogeneousComplexImag a k ha ha1 hk
  let S := homogeneousComplexLinearizedStep a b k ha ha1 hk m q
  let B := homogeneousLinearizedStep a b k ha ha1 hk m q
  let z := P (ι u)
  let w := ι u - z
  have hz : z ∈ P.range := ⟨ι u, rfl⟩
  have hzspan : z ∈ Submodule.span ℂ (Set.range (fun p => ι (F p))) := hspan ▸ hz
  obtain ⟨hp, hr⟩ := homogeneous_frame_real_coordinates a k ha ha1 hk F z hzspan
  obtain ⟨r, hr⟩ := hr
  have hYr : ι (Y z) ∈ P.range := by
    rw [← hspan, ← hr]
    exact Submodule.subset_span ⟨r, rfl⟩
  let v : P.range := ⟨ι (Y z), hYr⟩
  have hPw : P w = 0 := by
    have hi := congrArg (fun A => (A : _ →L[ℂ] _) (ι u)) hP
    change P (P (ι u)) = P (ι u) at hi
    simp only [w, z, map_sub, hi, sub_self]
  have hi (t : ℝ≥0) : Y (S t w) = -B t (Y z) := by
    dsimp only [w]
    rw [map_sub, map_sub]
    change Y (homogeneousComplexification a k ha ha1 hk (B t) (ι u)) -
      Y (homogeneousComplexification a k ha ha1 hk (B t) z) = _
    rw [homogeneousComplexification_embed, homogeneousComplexImag_embed,
      homogeneousComplexification_imag, zero_sub]
  have hn (t : ℝ≥0) : ‖S t (v : _)‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖w‖ := by
    have he : ‖S t (v : _)‖ = ‖Y (S t w)‖ := by
      change ‖homogeneousComplexification a k ha ha1 hk (B t) (ι (Y z))‖ = _
      rw [homogeneousComplexification_embed, homogeneousComplexEmbed_norm, hi, norm_neg]
    rw [he]
    exact (homogeneousComplexImag_norm_le a k ha ha1 hk (S t w)).trans (hdecay t w hPw)
  obtain ⟨G, hG, hspec, hGspan⟩ := hgen
  have hv : v = 0 := by
    apply finite_symmetry_exp_decay_eq_zero G hGspan hspec v (D * ‖w‖) δ hδ
    intro t
    rw [← hG]
    change ‖S t (v : _)‖ ≤ _
    exact (hn t).trans_eq (by ring)
  have hY : Y z = 0 := by
    have he := congrArg (fun v : P.range => (v : HomogeneousY a k × HomogeneousY a k).1) hv
    exact he
  obtain ⟨p, hp⟩ := hp
  refine ⟨p, ?_⟩
  have he := homogeneousComplexEmbed_coordinates a k ha ha1 hk z
  change ι (X z) + Complex.I • ι (Y z) = z at he
  rw [hY, map_zero, smul_zero, add_zero] at he
  exact he.symm.trans (congrArg ι hp.symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymmetryEvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical phase, translation and time directions are actual eigenvectors -/

open scoped ContDiff ZeroAtInfty NNReal

namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] homogeneousLinearizedStep

section
variable (n : ℕ) (z : ProfileCertificate.ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (k : ℝ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < k)
    (q : HomogeneousY (radialShootingA n) k)
    (hq : ∀ y, homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk q y =
      radialMatchedCartesian n z y)

local notation "a" => radialShootingA n
local notation "b" => radialShootingB (profileMatchingParameter z)
local notation "m" => n + radialInnerShootingThreshold
local notation "Q" => radialMatchedCartesian n z
local notation "S" => homogeneousLinearizedStep a b k ha ha1 hk m q

include hX hz

private theorem symbol : ∀ j : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
    ‖iteratedFDeriv ℝ j Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (j : ℝ)) := by
  intro j
  obtain ⟨D, _, hD⟩ := radialMatchedCartesian_symbol n z hX hz j
  exact ⟨D, hD⟩

include hq

theorem radialMatched_phase_evolution (u : HomogeneousY a k)
    (hu : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk u y = Complex.I * Q y)
    (s : ℝ≥0) : S s u = u := by
  obtain ⟨qH, hH⟩ := radialMatchedCartesian_homogeneous n z hX hz (k + 2) ha ha1 (by linarith)
  have h := homogeneousLinearized_eigenvector_of_physical a b k ha ha1 hk m q u
    (Complex.I • qH) 0 (fun x => by
      rw [map_smul]
      change Complex.I * homogeneousPhysicalCLM a (k + 2) ha ha1 (by linarith) qH x = _
      rw [hH, hu]) (fun x => by
      rw [show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) = Q from funext hq,
        show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) =
          (fun y => Complex.I * Q y) from funext hu]
      simpa only [Complex.ofReal_zero, zero_mul] using radialMatched_phaseMode n z hX hz x) s
  simpa only [zero_mul, Real.exp_zero, one_smul] using h

theorem radialMatched_translation_evolution (v : E) (u : HomogeneousY a k)
    (hu : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk u y = cartesianDerivative v Q y)
    (s : ℝ≥0) : S s u = Real.exp ((1 / 2 : ℝ) * s) • u := by
  obtain ⟨uH, hH⟩ := homogeneous_profile_directional_derivative a (k + 2) ha ha1
    (by linarith) Q (radialMatchedCartesian_contDiff n z hX hz) (symbol n z hX hz) v
  apply homogeneousLinearized_eigenvector_of_physical a b k ha ha1 hk m q u uH (1 / 2)
    (fun x => (hH x).trans (hu x).symm)
  intro x
  rw [show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) = Q from funext hq,
    show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) =
      cartesianDerivative v Q from funext hu]
  simpa only [hu, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    radialMatched_translationMode n z hX hz v x

theorem radialMatched_time_evolution (u : HomogeneousY a k)
    (hu : ∀ y, homogeneousPhysicalCLM a k ha ha1 hk u y =
      ((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y)
    (s : ℝ≥0) : S s u = Real.exp (s : ℝ) • u := by
  obtain ⟨qH, hqH⟩ := radialMatchedCartesian_homogeneous n z hX hz (k + 2) ha ha1 (by linarith)
  obtain ⟨uH, hH⟩ := homogeneous_profile_time_direction a b (k + 2) ha ha1
    (by linarith) m Q (radialMatchedCartesian_contDiff n z hX hz) (symbol n z hX hz)
    qH hqH (radialMatchedCartesian_stationary n z hX hz)
  have h := homogeneousLinearized_eigenvector_of_physical a b k ha ha1 hk m q u uH 1
    (fun x => (hH x).trans (hu x).symm) (fun x => by
      rw [show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk q y) = Q from funext hq,
        show (fun y : E => homogeneousPhysicalCLM a k ha ha1 hk u y) =
          (fun y => ((a : ℂ) - Complex.I * (b : ℂ)) * Q y + cartesianTransport Q y) from funext hu]
      simpa only [hu, Complex.ofReal_one, one_mul] using radialMatched_timeMode n z hX hz x) s
  simpa only [one_mul] using h

end
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableProjectionEigenvector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Nondecaying eigenvectors lie in the finite contour range -/

open Filter Topology
open scoped NNReal

namespace DefocusingNLS

theorem stable_projection_fixes_eigenvector
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (S : ℝ≥0 → V →L[ℂ] V) (P : V →L[ℂ] V)
    (hP : IsIdempotentElem P) (hcomm : ∀ t, Commute (S t) P)
    (D δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ t : ℝ≥0, ∀ v, P v = 0 → ‖S t v‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖v‖)
    (u : V) (lam : ℝ) (hlam : 0 ≤ lam)
    (he : ∀ t : ℝ≥0, S t u = (Real.exp (lam * (t : ℝ)) : ℂ) • u) : P u = u := by
  let v := u - P u
  have hPv : P v = 0 := by
    have hi := congrArg (fun A : V →L[ℂ] V => A u) hP
    change P (P u) = P u at hi
    simp only [v, map_sub, hi, sub_self]
  have hev (t : ℝ≥0) : S t v = (Real.exp (lam * (t : ℝ)) : ℂ) • v := by
    have hc := congrArg (fun A : V →L[ℂ] V => A u) (hcomm t).eq
    change S t (P u) = P (S t u) at hc
    simp only [v, map_sub, hc, he, map_smul, smul_sub]
  have hlim : Tendsto (fun t : ℝ => D * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ)))
  obtain ⟨t, ht, hsmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hbd := hdecay ⟨t, ht⟩ v hPv
  rw [hev ⟨t, ht⟩, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hbd
  have hlarge : 1 ≤ Real.exp (lam * t) := Real.one_le_exp_iff.mpr (mul_nonneg hlam ht)
  change Real.exp (lam * t) * ‖v‖ ≤ (D * Real.exp (-δ * t)) * ‖v‖ at hbd
  have hv : v = 0 := by
    by_contra hne
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hle : ‖v‖ ≤ Real.exp (lam * t) * ‖v‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlarge hn.le
    have hlt : (D * Real.exp (-δ * t)) * ‖v‖ < ‖v‖ := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hn
    exact (lt_irrefl ‖v‖) ((hle.trans hbd).trans_lt hlt)
  exact (sub_eq_zero.mp hv).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymmetryProjection
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalModulationParameterEquiv_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The contour projection fixes all physical symmetry directions -/

open scoped NNReal

namespace DefocusingNLS
open ProfileCertificate

attribute [local irreducible] homogeneousComplexLinearizedStep homogeneousLinearizedStep

theorem homogeneousProjection_fixes_real_eigenvector (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    (hP : IsIdempotentElem P)
    (hcomm : ∀ s, Commute (homogeneousComplexLinearizedStep a b k ha ha1 hk m q s) P)
    (D δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ s : ℝ≥0, ∀ w, P w = 0 →
      ‖homogeneousComplexLinearizedStep a b k ha ha1 hk m q s w‖ ≤
        D * Real.exp (-δ * (s : ℝ)) * ‖w‖)
    (u : HomogeneousY a k) (lam : ℝ) (hlam : 0 ≤ lam)
    (he : ∀ s : ℝ≥0, homogeneousLinearizedStep a b k ha ha1 hk m q s u =
      Real.exp (lam * (s : ℝ)) • u) :
    P (homogeneousComplexEmbed a k ha ha1 hk u) = homogeneousComplexEmbed a k ha ha1 hk u := by
  apply stable_projection_fixes_eigenvector _ P hP hcomm D δ hδ hdecay _ lam hlam
  intro s
  rw [homogeneousComplexLinearizedStep, homogeneousComplexification_embed, he]
  simp only [map_smul, Complex.coe_smul]
  rfl

theorem radialMatched_projection_fixes_physical_frame (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (k : ℝ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < k)
    (q : HomogeneousY (radialShootingA n) k)
    (hq : ∀ y, homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk q y = radialMatchedCartesian n z y)
    (P : (HomogeneousY (radialShootingA n) k × HomogeneousY (radialShootingA n) k) →L[ℂ]
      (HomogeneousY (radialShootingA n) k × HomogeneousY (radialShootingA n) k))
    (hP : IsIdempotentElem P)
    (hcomm : ∀ s, Commute (homogeneousComplexLinearizedStep (radialShootingA n)
      (radialShootingB (profileMatchingParameter z)) k ha ha1 hk (n + radialInnerShootingThreshold) q s) P)
    (D δ : ℝ) (hδ : 0 < δ)
    (hdecay : ∀ s : ℝ≥0, ∀ w, P w = 0 →
      ‖homogeneousComplexLinearizedStep (radialShootingA n)
        (radialShootingB (profileMatchingParameter z)) k ha ha1 hk (n + radialInnerShootingThreshold) q s w‖ ≤
          D * Real.exp (-δ * (s : ℝ)) * ‖w‖)
    (F : ProfileSymmetryParameters →L[ℝ] HomogeneousY (radialShootingA n) k)
    (hF : ∀ p y, homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk (F p) y =
      (p.1 : ℂ) * (Complex.I * radialMatchedCartesian n z y) +
      (p.2.2 : ℂ) * (((radialShootingA n : ℂ) -
        Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ)) * radialMatchedCartesian n z y +
          cartesianTransport (radialMatchedCartesian n z) y) +
        cartesianDerivative p.2.1 (radialMatchedCartesian n z) y) (p : ProfileSymmetryParameters) :
    P (homogeneousComplexEmbed (radialShootingA n) k ha ha1 hk (F p)) =
      homogeneousComplexEmbed (radialShootingA n) k ha ha1 hk (F p) := by
  let ι := homogeneousComplexEmbed (radialShootingA n) k ha ha1 hk
  have hphase : P (ι (F (1, 0, 0))) = ι (F (1, 0, 0)) := by
    apply homogeneousProjection_fixes_real_eigenvector _ _ _ ha ha1 hk _ q P hP hcomm D δ hδ hdecay _ 0 le_rfl
    intro s
    simpa only [zero_mul, Real.exp_zero, one_smul] using
      radialMatched_phase_evolution n z hX hz k ha ha1 hk q hq (F (1, 0, 0))
        (fun y => by simpa [cartesianDerivative] using hF (1, 0, 0) y) s
  have htime : P (ι (F (0, 0, 1))) = ι (F (0, 0, 1)) := by
    apply homogeneousProjection_fixes_real_eigenvector _ _ _ ha ha1 hk _ q P hP hcomm D δ hδ hdecay _ 1 zero_le_one
    intro s
    simpa only [one_mul] using
      radialMatched_time_evolution n z hX hz k ha ha1 hk q hq (F (0, 0, 1))
        (fun y => by simpa [cartesianDerivative] using hF (0, 0, 1) y) s
  have htrans : P (ι (F (0, p.2.1, 0))) = ι (F (0, p.2.1, 0)) := by
    apply homogeneousProjection_fixes_real_eigenvector _ _ _ ha ha1 hk _ q P hP hcomm D δ hδ hdecay _ (1 / 2) (by norm_num)
    exact radialMatched_translation_evolution n z hX hz k ha ha1 hk q hq p.2.1
      (F (0, p.2.1, 0)) (fun y => by simpa using hF (0, p.2.1, 0) y)
  have hp : p = p.1 • ((1, 0, 0) : ProfileSymmetryParameters) + (0, p.2.1, 0) +
      p.2.2 • ((0, 0, 1) : ProfileSymmetryParameters) := by
    ext <;> simp
  have he : ι (F p) = p.1 • ι (F (1, 0, 0)) + ι (F (0, p.2.1, 0)) +
      p.2.2 • ι (F (0, 0, 1)) := by
    conv_lhs => rw [hp]
    simp only [map_add, map_smul]
  change P (ι (F p)) = ι (F p)
  rw [he]
  simp only [map_add, ContinuousLinearMap.map_smul_of_tower, hphase, htime, htrans]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCoordinatesEquiv_apply (n : frequencyLattice) :
    frequencyCoordinatesEquiv n = frequencyCoordinates n := rfl

theorem summable_norm_schwartz_lattice (K : 𝓢(E, ℂ)) (x : E) :
    Summable (fun n : frequencyLattice => ‖K (x + n)‖) := by
  let S : Compacts E := ⟨{x}, isCompact_singleton⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_schwartzLatticeTranslate_restrict K S)
  intro n
  exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, rfl⟩

theorem schwartzPeriodizedTorus_projection (K : 𝓢(E, ℂ)) (x : E) :
    schwartzPeriodizedTorus K (unitTorusProjection x) = schwartzPeriodization K x := by
  apply schwartzPeriodization_eq_of_projection_eq
  exact Function.rightInverse_surjInv unitTorusProjection_isOpenQuotientMap.surjective _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration of the genuine lattice periodization

The fundamental-cell integral of a periodized Schwartz function, twisted by
a periodic unit-modulus character, is its whole-space integral.
-/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCell_isAddFundamentalDomain :
    IsAddFundamentalDomain frequencyLattice frequencyCell (volume : Measure E) := by
  exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis volume

theorem frequencyCell_isBounded : Bornology.IsBounded frequencyCell :=
  ZSpan.fundamentalDomain_isBounded _

theorem frequencyCell_volume_lt_top : volume frequencyCell < ⊤ :=
  (measure_mono subset_closure).trans_lt frequencyCell_isBounded.isCompact_closure.measure_lt_top

theorem schwartzPeriodization_twisted_integral (K : 𝓢(E, ℂ)) (e : C(E, ℂ))
    (he : ∀ x, ‖e x‖ = 1)
    (hperiod : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x) :
    (∫ x in frequencyCell, e x * schwartzPeriodization K x) = ∫ x, e x * K x := by
  let S : Compacts E := ⟨closure frequencyCell, frequencyCell_isBounded.isCompact_closure⟩
  have hI (n : frequencyLattice) :
      IntegrableOn (fun x : E => e x * K (x + n)) frequencyCell := by
    have hc : Continuous (fun x : E => e x * K (x + n)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact S.isCompact).mono_set subset_closure
  have hnorm (n : frequencyLattice) (x : E) : ‖e x * K (x + n)‖ = ‖K (x + n)‖ := by
    rw [norm_mul, he, one_mul]
  have hsum : Summable (fun n : frequencyLattice =>
      ∫ x in frequencyCell, ‖e x * K (x + n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_schwartzLatticeTranslate_restrict K S).mul_right (volume.real frequencyCell))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const frequencyCell_volume_lt_top
    intro x hx
    rw [norm_norm, hnorm]
    exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, subset_closure hx⟩
  have hwhole : Integrable (fun x : E => e x * K x) := by
    apply K.integrable.bdd_mul e.continuous.aestronglyMeasurable
    filter_upwards [] with x
    exact (he x).le
  calc
    _ = ∫ x in frequencyCell, ∑' n : frequencyLattice, e x * K (x + n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [schwartzPeriodization_apply, tsum_mul_left]
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e x * K (x + n) :=
      (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e ((n : E) + x) * K ((n : E) + x) := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm (n : E) x, hperiod]
    _ = _ := (frequencyCell_isAddFundamentalDomain.integral_eq_tsum'' _ hwhole).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Poisson summation for the actual twelve-dimensional Fourier lattice

The periodic function is the locally normally convergent sum of Schwartz
translates.  Computing its Fourier coefficients on a fundamental cell and
using the existing multivariate Fourier basis identifies its Fourier series.
-/

open Set MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instMeasureSpaceUnitAddCircle_solutions
theorem unitTorus_integral_eq_frequencyCell (f : UnitAddTorus (Fin 12) → ℂ) :
    (∫ x : UnitAddTorus (Fin 12), f x) =
      ∫ x in frequencyCell, f (unitTorusProjection x) := by
  let A : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  let B : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)
  have hB : B = {x : Fin 12 → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
    ext x
    simp [B]
  have hAB : A =ᵐ[volume] B := by
    exact Measure.ae_eq_set_pi (fun _ _ => Ico_ae_eq_Ioc)
  have hcell : (WithLp.ofLp : E → Fin 12 → ℝ) ⁻¹' A = frequencyCell := by
    ext x
    simp only [A, frequencyCell, ZSpan.mem_fundamentalDomain, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, forall_const,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  calc
    _ = ∫ x in B, f (fun j => (x j : UnitAddCircle)) := by
      rw [hB]
      simpa only [zero_add] using!
        UnitAddTorus.integral_preimage f (fun _ => 0)
    _ = ∫ x in A, f (fun j => (x j : UnitAddCircle)) := setIntegral_congr_set hAB.symm
    _ = _ := by
      have h := (PiLp.volume_preserving_ofLp (Fin 12)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 12 → ℝ)).symm.measurableEmbedding
        (fun x : Fin 12 → ℝ => f (fun j => (x j : UnitAddCircle))) A
      simpa only [hcell, unitTorusProjection] using! h.symm

theorem integerFourierCharacter_norm (n : frequencyLattice) (x : E) :
    ‖integerFourierCharacter n x‖ = 1 := by
  simp [integerFourierCharacter, UnitAddTorus.mFourier, norm_prod, fourier_apply,
    Circle.norm_coe]

theorem unitTorusProjection_add_lattice (x : E) (n : frequencyLattice) :
    unitTorusProjection (x + n) = unitTorusProjection x := by
  funext j
  change ((x j + (n : E) j : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
  rw [AddCircle.coe_add, add_eq_left]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨frequencyCoordinates n j, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using frequencyCoordinates_coe n j

theorem integerFourierCharacter_periodic (m n : frequencyLattice) (x : E) :
    integerFourierCharacter m (x + n) = integerFourierCharacter m x := by
  change UnitAddTorus.mFourier _ (unitTorusProjection (x + n)) = _
  rw [unitTorusProjection_add_lattice]
  rfl

theorem integerFourierCharacter_exp (n : frequencyLattice) (x : E) :
    integerFourierCharacter n x =
      Complex.exp (((2 * Real.pi * ⟪x, (n : E)⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [integerFourierCharacter, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    UnitAddTorus.mFourier, unitTorusProjection, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← frequencyCoordinates_coe n j]
  push_cast
  ring

theorem schwartzPeriodizedTorus_fourierCoeff (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) =
      𝓕 (K : E → ℂ) (n : E) := by
  have hneg : -frequencyCoordinates n = frequencyCoordinates (-n) := by
    funext j
    exact (frequencyCoordinates_neg n j).symm
  unfold UnitAddTorus.mFourierCoeff
  rw [unitTorus_integral_eq_frequencyCell]
  simp only [schwartzPeriodizedTorus_projection, smul_eq_mul, hneg]
  change (∫ x in frequencyCell, integerFourierCharacter (-n) x * schwartzPeriodization K x) = _
  rw [schwartzPeriodization_twisted_integral K (integerFourierCharacter (-n))
    (integerFourierCharacter_norm (-n)) (fun x m => integerFourierCharacter_periodic (-n) m x)]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integerFourierCharacter_exp]
  simp only [Submodule.coe_neg, inner_neg_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem schwartz_poisson_summation (K : 𝓢(E, ℂ)) (x : E) :
    (∑' n : frequencyLattice, K (x + n)) =
      ∑' n : frequencyLattice, 𝓕 (K : E → ℂ) (n : E) * integerFourierCharacter n x := by
  have hS : Summable (fun n : frequencyLattice => 𝓕 (K : E → ℂ) (n : E)) := by
    apply Summable.of_norm
    simpa only [zero_add, SchwartzMap.fourier_coe] using!
      summable_norm_schwartz_lattice (𝓕 K) (0 : E)
  have hc : Summable (UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K)) := by
    apply frequencyCoordinatesEquiv.toEquiv.summable_iff.mp
    change Summable (fun n : frequencyLattice =>
      UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n))
    simpa only [frequencyCoordinatesEquiv_apply, schwartzPeriodizedTorus_fourierCoeff] using hS
  have ht := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (unitTorusProjection x)
  have heq := (frequencyCoordinatesEquiv.toEquiv.hasSum_iff).mpr ht
  change HasSum (fun n : frequencyLattice =>
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x)) _ at heq
  simp only [schwartzPeriodizedTorus_fourierCoeff] at heq
  rw [schwartzPeriodizedTorus_projection, schwartzPeriodization_apply] at heq
  exact heq.tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical function of the uniformly bounded sampled vector

With the exact radian Fourier normalization, the sampled `Y_L` vector is
the periodization of the original physical Schwartz function at period `2πL`.
-/

open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem periodizationRescale_apply (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ)) (x : E) :
    periodizationRescale L hL ψ x = ψ ((2 * Real.pi * L) • x) := by
  simp [periodizationRescale]

theorem fourier_periodizationRescale (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ))
    (n : frequencyLattice) :
    𝓕 (periodizationRescale L hL ψ : E → ℂ) (n : E) =
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : 0 < 2 * Real.pi * L := by positivity
  have hstd (f : E → ℂ) : radianFourierIntegral f ((2 * Real.pi) • (n : E)) =
      𝓕 f (n : E) := by
    rw [radianFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [← hstd]
  have hfun : (periodizationRescale L hL ψ : E → ℂ) =
      fun x => ψ (((2 * Real.pi * L)⁻¹)⁻¹ • x) := by
    funext x
    rw [periodizationRescale_apply, inv_inv]
  rw [hfun, radianFourier_dilation (2 * Real.pi * L)⁻¹ (inv_pos.mpr hd)]
  have harg : (2 * Real.pi * L)⁻¹ • ((2 * Real.pi) • (n : E)) = L⁻¹ • (n : E) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [harg, inv_pow]
  simp only [schwartzLatticeCoefficient, radianFourierKernel_apply, Complex.real_smul]

theorem integerFourierCharacter_rescale (L : ℝ) (_hL : 0 < L)
    (n : frequencyLattice) (y : E) :
    integerFourierCharacter n ((2 * Real.pi * L)⁻¹ • y) =
      spatialFourierCharacter n (L⁻¹ • y) := by
  rw [integerFourierCharacter_exp]
  unfold spatialFourierCharacter
  simp only [real_inner_smul_left]
  congr 1
  push_cast
  field_simp

theorem schwartz_physical_sampling_series (L : ℝ) (hL : 0 < L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) =
      ∑' n : frequencyLattice, schwartzLatticeCoefficient L (radianFourierKernel ψ) n *
        spatialFourierCharacter n (L⁻¹ • y) := by
  have h := schwartz_poisson_summation (periodizationRescale L hL ψ)
    ((2 * Real.pi * L)⁻¹ • y)
  have hl (n : frequencyLattice) :
      periodizationRescale L hL ψ ((2 * Real.pi * L)⁻¹ • y + (n : E)) =
        ψ (y + (2 * Real.pi * L) • (n : E)) := by
    rw [periodizationRescale_apply, smul_add, smul_smul,
      mul_inv_cancel₀ (show (2 * Real.pi * L : ℝ) ≠ 0 by positivity), one_smul]
  simpa only [hl, fourier_periodizationRescale, integerFourierCharacter_rescale L hL] using h

theorem schwartzTorusSample_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) =
      ∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E)) := by
  rw [schwartzTorusSample_function a k L ha ha1 hk hL]
  simp only [torusCharacter_euclidean]
  exact (schwartz_physical_sampling_series L (by linarith) ψ y).symm

theorem one_le_norm_frequencyLattice {n : frequencyLattice} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  classical
  have hex : ∃ j : Fin 12, frequencyCoordinates n j ≠ 0 := by
    by_contra! h
    apply hn
    apply frequencyCoordinatesEquiv.injective
    rw [map_zero]
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  have hz : (1 : ℝ) ≤ |(frequencyCoordinates n j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  nlinarith [frequencyCoordinates_sq_le n j, sq_abs (frequencyCoordinates n j : ℝ),
    norm_nonneg n]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzNonlinearPeriodization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Odd-power nonlinearity commutes with the cutoff periodization

The support radius is at most twice the scale, whereas distinct lattice
translates are separated by at least `2π` times the scale.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem oddPowerNonlinearity_tsum_disjoint {ι : Type*} (m : ℕ) (f : ι → ℂ)
    (hd : ∀ i j, i ≠ j → f i = 0 ∨ f j = 0) :
    oddPowerNonlinearity m (∑' i, f i) = ∑' i, oddPowerNonlinearity m (f i) := by
  classical
  by_cases hz : ∀ i, f i = 0
  · simp [hz, oddPowerNonlinearity]
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hj (j : ι) (hji : j ≠ i) : f j = 0 :=
      (hd j i hji).resolve_right hi
    rw [tsum_eq_single i hj, tsum_eq_single i]
    intro j hji
    simp [hj j hji, oddPowerNonlinearity]

theorem cutoff_periodization_disjoint (L : ℝ) (hL : 0 < L) (ψ : E → ℂ)
    (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E)
    (n m : frequencyLattice) (hnm : n ≠ m) :
    ψ (y + (2 * Real.pi * L) • (n : E)) = 0 ∨
      ψ (y + (2 * Real.pi * L) • (m : E)) = 0 := by
  by_contra! hne
  have hn : ‖y + (2 * Real.pi * L) • (n : E)‖ ≤ 2 * L := by
    by_contra h
    exact hne.1 (hψ _ (lt_of_not_ge h))
  have hm : ‖y + (2 * Real.pi * L) • (m : E)‖ ≤ 2 * L := by
    by_contra h
    exact hne.2 (hψ _ (lt_of_not_ge h))
  have hd : 1 ≤ ‖n - m‖ := one_le_norm_frequencyLattice (sub_ne_zero.mpr hnm)
  have hp : 0 < 2 * Real.pi * L := by positivity
  have hlarge : 2 * Real.pi * L ≤ ‖(2 * Real.pi * L) • ((n - m : frequencyLattice) : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, Submodule.norm_coe]
    exact le_mul_of_one_le_right hp.le hd
  have he : (2 * Real.pi * L) • ((n - m : frequencyLattice) : E) =
      (y + (2 * Real.pi * L) • (n : E)) -
        (y + (2 * Real.pi * L) • (m : E)) := by
    simp only [Submodule.coe_sub, smul_sub]
    abel
  rw [he] at hlarge
  have hsmall := norm_sub_le (y + (2 * Real.pi * L) • (n : E))
    (y + (2 * Real.pi * L) • (m : E))
  nlinarith [Real.pi_gt_three]

theorem oddPowerNonlinearity_periodization (m : ℕ) (L : ℝ) (hL : 0 < L)
    (ψ : E → ℂ) (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E) :
    oddPowerNonlinearity m (∑' n : frequencyLattice,
      ψ (y + (2 * Real.pi * L) • (n : E))) =
      ∑' n : frequencyLattice,
        oddPowerNonlinearity m (ψ (y + (2 * Real.pi * L) • (n : E))) :=
  oddPowerNonlinearity_tsum_disjoint m _ (cutoff_periodization_disjoint L hL ψ hψ y)

/-- The actual torus polynomial is the periodization of the physical polynomial. -/
theorem sampled_oddPower_periodization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (ψ : 𝓢(E, ℂ)) (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E) :
    expandingTorusFunction a k L
      (expandingOddPower a k L ha ha1 hk hL m
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ)))
      (euclideanToTorus (L⁻¹ • y)) =
      ∑' n : frequencyLattice,
        oddPowerNonlinearity m (ψ (y + (2 * Real.pi * L) • (n : E))) := by
  rw [expandingOddPower_apply, schwartzTorusSample_physical a k L ha ha1 hk hL]
  exact oddPowerNonlinearity_periodization m L (lt_of_lt_of_le zero_lt_one hL) ψ hψ y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering the physical coefficients from the continuous Fourier series -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instIsProbabilityMeasureUnitAddCircleVolume_solutions
theorem unitTorusCoefficient_mFourier (n m : Fin 12 → ℤ) :
    unitTorusCoefficient n (UnitAddTorus.mFourier m) = if n = m then 1 else 0 := by
  change inner ℂ (UnitAddTorus.mFourierLp 2 n) (UnitAddTorus.mFourierLp 2 m) = _
  exact (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) n m

theorem summable_expandingUnitTorusTerm (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (expandingUnitTorusTerm a k L f) := by
  apply Summable.of_norm
  simpa only [expandingUnitTorusTerm, norm_smul, UnitAddTorus.mFourier_norm, mul_one] using
    summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f

theorem expandingUnitTorusFunction_coefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    unitTorusCoefficient (frequencyCoordinates n) (expandingUnitTorusFunction a k L f) =
      expandingFourierCoefficient a k L f n := by
  classical
  have h := (summable_expandingUnitTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (unitTorusCoefficient (frequencyCoordinates n))
  have he (m : frequencyLattice) :
      unitTorusCoefficient (frequencyCoordinates n) (expandingUnitTorusTerm a k L f m) =
        if m = n then expandingFourierCoefficient a k L f n else 0 := by
    simp only [expandingUnitTorusTerm, map_smul, unitTorusCoefficient_mFourier,
      smul_eq_mul]
    by_cases hmn : m = n
    · subst m
      simp
    · have hnm : frequencyCoordinates n ≠ frequencyCoordinates m := by
        intro heq
        exact hmn (frequencyCoordinatesEquiv.injective heq.symm)
      simp [hnm, hmn]
  simp_rw [he] at h
  simpa [expandingUnitTorusFunction] using h.tsum_eq.symm

theorem expandingUnitTorusFunction_projection (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : E) :
    expandingUnitTorusFunction a k L f (unitTorusProjection x) =
      expandingTorusFunction a k L f (euclideanToTorus ((2 * Real.pi) • x)) := by
  have hs := (summable_expandingUnitTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (unitTorusProjection x))
  have he (n : frequencyLattice) :
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x) =
        torusCharacter n (euclideanToTorus ((2 * Real.pi) • x)) := by
    change integerFourierCharacter n x = _
    rw [integerFourierCharacter_exp, torusCharacter_euclidean]
    simp only [spatialFourierCharacter, real_inner_smul_left]
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  exact hs.tsum_eq.symm.trans (tsum_congr fun n => by
    change expandingFourierCoefficient a k L f n *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x) = _
    rw [he])

theorem expandingFourierCoefficient_eq_of_torus_eq (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f g : FourierL2)
    (hfg : ∀ x : E, expandingTorusFunction a k L f (euclideanToTorus x) =
      expandingTorusFunction a k L g (euclideanToTorus x)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L f n = expandingFourierCoefficient a k L g n := by
  have he : expandingUnitTorusFunction a k L f = expandingUnitTorusFunction a k L g := by
    ext y
    obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective y
    rw [expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
      expandingUnitTorusFunction_projection a k L ha ha1 hk hL]
    exact hfg _
  rw [← expandingUnitTorusFunction_coefficient a k L ha ha1 hk hL f n,
    ← expandingUnitTorusFunction_coefficient a k L ha ha1 hk hL g n, he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampledNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact nonlinear Fourier coefficients of a compact physical profile -/

open scoped SchwartzMap ComplexConjugate

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem sampled_oddPower_coefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (ψ : 𝓢(E, ℂ)) (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0)
    (n : frequencyLattice) :
    expandingFourierCoefficient a k L
      (expandingOddPower a k L ha ha1 hk hL m
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))) n =
      schwartzLatticeCoefficient L (radianFourierKernel (schwartzOddPower m ψ)) n := by
  rw [← schwartzTorusSample_coefficient a k L ha1 hk hL]
  apply expandingFourierCoefficient_eq_of_torus_eq a k L ha ha1 hk hL
  intro x
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hx : L⁻¹ • (L • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hLp.ne', one_smul]
  rw [← hx, sampled_oddPower_periodization a k L ha ha1 hk hL m ψ hψ,
    schwartzTorusSample_physical a k L ha ha1 hk hL]
  exact tsum_congr fun n => (schwartzOddPower_apply m ψ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffNormalizedEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The cutoff defect in the fixed normalized spatial coordinate -/

open scoped Laplacian ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem laplacian_complex_dilation (f : E → ℂ) (hf : ContDiff ℝ ∞ f)
    (r : ℝ) (x : E) :
    Δ (fun y => f (r • y)) x = (r ^ (2 : ℕ) : ℝ) • Δ f (r • x) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 12) ℝ)]
  have hd : iteratedFDeriv ℝ 2 (fun y => f (r • y)) x =
      r ^ (2 : ℕ) • iteratedFDeriv ℝ 2 f (r • x) := by
    simpa only using! congrFun (iteratedFDeriv_comp_const_smul r
      (hf.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (2 : ℕ∞ω) ≤ ∞))) x
  rw [hd, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [smul_apply]

/-- Exact fixed-coordinate equation, with both the profile defect and cutoff residual visible. -/
theorem cutoff_normalized_similarity_defect (a b R : ℝ) (hR : 0 < R) (m : ℕ)
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    Complex.I * ((χ x : ℂ) * fderiv ℝ Q (R • x) ((R / 2) • x)) +
      ((R ^ (2 : ℕ))⁻¹ : ℝ) • Δ (fun z => (χ z : ℂ) * Q (R • z)) x +
      (Complex.I * (a : ℂ) + (b : ℂ)) * ((χ x : ℂ) * Q (R • x)) -
      oddPowerNonlinearity m ((χ x : ℂ) * Q (R • x)) =
        (χ x : ℂ) * stationarySimilarityDefect a b m Q (R • x) +
          cutoffResidual m R χ Q (R • x) := by
  let ψ : E → ℂ := fun y => (χ (R⁻¹ • y) : ℂ) * Q y
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.const_smul R⁻¹))).mul hQ
  have hscale : (fun z => (χ z : ℂ) * Q (R • z)) = fun z => ψ (R • z) := by
    funext z
    simp only [ψ, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hlap : ((R ^ (2 : ℕ))⁻¹ : ℝ) •
      Δ (fun z => (χ z : ℂ) * Q (R • z)) x = Δ ψ (R • x) := by
    rw [hscale, laplacian_complex_dilation ψ hψ, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero _ hR.ne'), one_smul]
  have harg : R⁻¹ • (R • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hsp := cutoffResidual_spatial_identity m R χ Q hχ hQ (R • x)
  rw [harg] at hsp
  change Δ ψ (R • x) - oddPowerNonlinearity m ((χ x : ℂ) * Q (R • x)) = _ at hsp
  have hvec : (1 / 2 : ℝ) • (R • x) = (R / 2) • x := by
    rw [smul_smul]
    congr 1
    ring
  rw [hlap]
  unfold stationarySimilarityDefect
  rw [hvec]
  linear_combination hsp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffMovingPath
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem expandingRadius_residual_power (a L t : ℝ) (hL : 0 < L) :
    (expandingRadius L t) ^ (-2 - a) =
      L ^ (-2 - a) * Real.exp (-(2 + a) * t / 2) := by
  unfold expandingRadius
  rw [Real.mul_rpow hL.le (Real.exp_pos _).le, ← Real.exp_mul]
  congr 2
  ring

/-- The same constant controls every starting radius and every time slab. -/
theorem exists_sampledCutoffResidualPath_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0) (m : ℕ) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (t : Icc (0 : ℝ) T),
        ‖sampledCutoffResidualPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ t‖ ≤
          C * L ^ (-2 - a) * Real.exp (-(2 + a) * (t : ℝ) / 2) := by
  obtain ⟨N, hb⟩ := exists_cutoffResidual_sampling_bound a k ha ha1 hk m χ hχ hχone hχzero
  refine ⟨N, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨C, hC, hbC⟩ := hb Q hQ D hD hsymbol
  refine ⟨C, hC, ?_⟩
  intro L T hL t
  have hR : 1 ≤ expandingRadius L t := hL.trans (expandingRadius_ge L t hL t.2.1)
  have h := hbC (expandingRadius L t) hR
  change ‖sampledCutoffResidualPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ t‖ ≤
    C * (expandingRadius L t) ^ (-2 - a) at h
  rw [expandingRadius_residual_power a L t (lt_of_lt_of_le zero_lt_one hL)] at h
  simpa only [mul_assoc] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileModeDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Time derivative of the actual cutoff-profile Fourier coefficients

The physical volume factor disappears after rescaling to the fixed cutoff.
Differentiating then takes place on a fixed compact support.
-/

open MeasureTheory
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_coefficient_fixed_scale (R : ℝ) (hR : 0 < R)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    schwartzLatticeCoefficient R (radianFourierKernel (cutoffProfileSchwartz R hR χ hχ Q hQ)) n =
      schwartzLatticeCoefficient 1 (radianFourierKernel (compactDilationFamily χ hχ Q hQ R)) n := by
  have he : cutoffProfileSchwartz R hR χ hχ Q hQ =
      schwartzPhysicalDilation 0 R hR (compactDilationFamily χ hχ Q hQ R) := by
    ext x
    simp only [cutoffProfileSchwartz_apply, schwartzPhysicalDilation_apply,
      compactDilationFamily_apply, mul_zero, Real.rpow_zero, Complex.ofReal_one,
      one_mul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [he, radianFourierKernel_schwartzPhysicalDilation,
    schwartzLatticeCoefficient_homogeneousDilation 0 R R hR hR]
  simp only [mul_zero, Real.rpow_zero, Complex.ofReal_one,
    one_mul, div_self hR.ne']

private theorem hasDerivAt_radius (L s : ℝ) :
    HasDerivAt (expandingRadius L) (expandingRadius L s / 2) s := by
  change HasDerivAt (fun t : ℝ => L * Real.exp (t / 2)) _ s
  apply (((hasDerivAt_id s).div_const 2).exp.const_mul L).congr_deriv
  dsimp only [expandingRadius, id_eq]
  ring

/-- An exact scalar Fourier-mode derivative at every real time. -/
theorem hasDerivAt_cutoffProfile_coefficient (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    HasDerivAt
      (fun t => schwartzLatticeCoefficient (expandingRadius L t)
        (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
          (positive_radius L _ hL) χ hχ Q hQ)) n)
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
        radianFourierIntegral (fun x => χ x *
          fderiv ℝ Q ((expandingRadius L s) • x) ((expandingRadius L s / 2) • x))
          (n : E)) s := by
  let F : ℝ → E → ℂ := fun t x => χ x * Q ((expandingRadius L t) • x)
  let Fd : ℝ → E → ℂ := fun t x => χ x *
    fderiv ℝ Q ((expandingRadius L t) • x) ((expandingRadius L t / 2) • x)
  have hRc : Continuous (expandingRadius L) := by unfold expandingRadius; fun_prop
  have harg : Continuous (fun p : ℝ × E => (expandingRadius L p.1) • p.2) :=
    (hRc.comp continuous_fst).smul continuous_snd
  have hFc : Continuous (Function.uncurry F) :=
    (χ.continuous.comp continuous_snd).mul (hQ.continuous.comp harg)
  have hFdc : Continuous (Function.uncurry Fd) :=
    (χ.continuous.comp continuous_snd).mul
      (((contDiff_infty_iff_fderiv.mp hQ).2.continuous.comp harg).clm_apply
        (((hRc.comp continuous_fst).div_const 2).smul continuous_snd))
  have hd (t : ℝ) (x : E) : HasDerivAt (fun u => F u x) (Fd t x) t :=
    (((hQ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_radius L t).smul_const x)).const_mul (χ x))
  have hz (_t : ℝ) (x : E) (hx : x ∉ tsupport (χ : E → ℂ)) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have h := (hasDerivAt_compactFamily_fourier F Fd hFc hFdc
    (tsupport (χ : E → ℂ)) hχ
    (fun t x hx => by dsimp [F]; rw [hz t x hx, zero_mul])
    (fun t x hx => by dsimp [Fd]; rw [hz t x hx, zero_mul]) hd s (n : E)).const_mul
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ)
  have he (t : ℝ) :
      schwartzLatticeCoefficient (expandingRadius L t)
        (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
          (positive_radius L _ hL) χ hχ Q hQ)) n =
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) * radianFourierIntegral (F t) (n : E) := by
    rw [cutoffProfile_coefficient_fixed_scale]
    simp only [schwartzLatticeCoefficient, mul_one, inv_one, one_smul,
      radianFourierKernel_apply, F]
    rfl
  simpa only [he, Fd] using h

end DefocusingNLS

end OAI
end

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

theorem physicalSchwartzCoefficient_laplacian (ψ : 𝓢(E, ℂ)) (n : frequencyLattice) :
    physicalSchwartzCoefficient 1 n (Δ ψ) =
      -((‖n‖ ^ 2 : ℝ) : ℂ) * physicalSchwartzCoefficient 1 n ψ := by
  change (((2 * Real.pi * 1) ^ 12)⁻¹ : ℝ) *
      radianFourierKernel (Δ ψ) (1⁻¹ • (n : E)) = _
  simp only [inv_one, one_smul, radianFourierKernel_laplacian,
    physicalSchwartzCoefficient_apply, schwartzLatticeCoefficient, Submodule.norm_coe]
  ring

theorem physicalSchwartzCoefficient_dilation (R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (n : frequencyLattice) :
    physicalSchwartzCoefficient R n (schwartzPhysicalDilation 0 R hR ψ) =
      physicalSchwartzCoefficient 1 n ψ := by
  simp only [physicalSchwartzCoefficient_apply]
  rw [radianFourierKernel_schwartzPhysicalDilation,
    schwartzLatticeCoefficient_homogeneousDilation 0 R R hR hR]
  simp only [mul_zero, Real.rpow_zero, Complex.ofReal_one, one_mul, div_self hR.ne']

theorem normalizedCutoffDefectSchwartz_apply (a b R : ℝ) (hR : 0 < R) (m : ℕ)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) :
    normalizedCutoffDefectSchwartz a b R m (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ x =
      (χ x : ℂ) * stationarySimilarityDefect a b m Q (R • x) +
        cutoffResidual m R χ Q (R • x) := by
  have hφ : (compactDilationFamily (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ R : E → ℂ) =
      fun z => (χ z : ℂ) * Q (R • z) := rfl
  have h := cutoff_normalized_similarity_defect a b R hR m χ χ.smooth' Q hQ x
  simpa only [normalizedCutoffDefectSchwartz, add_apply, sub_apply, smul_apply,
    smul_eq_mul, cutoffVelocitySchwartz_apply, compactDilationFamily_apply,
    SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    SchwartzMap.laplacian_apply, schwartzOddPower_apply, Complex.real_smul, hφ] using h

theorem physicalSchwartzCoefficient_cutoffDefect (a b R : ℝ) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    physicalSchwartzCoefficient 1 n (normalizedCutoffDefectSchwartz a b R m χ hχ Q hQ) =
      Complex.I * physicalSchwartzCoefficient 1 n (cutoffVelocitySchwartz χ hχ Q hQ R) +
      (-(((R ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * ((‖n‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * (a : ℂ) + (b : ℂ)) *
          physicalSchwartzCoefficient 1 n (compactDilationFamily χ hχ Q hQ R) -
      physicalSchwartzCoefficient 1 n (schwartzOddPower m (compactDilationFamily χ hχ Q hQ R)) := by
  rw [normalizedCutoffDefectSchwartz, map_sub, map_add, map_add,
    map_smul, map_smul, map_smul, physicalSchwartzCoefficient_laplacian]
  simp only [smul_eq_mul]
  ring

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

theorem cutoffProfileSchwartz_dilation_zero (R : ℝ) (hR : 0 < R)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    cutoffProfileSchwartz R hR χ hχ Q hQ =
      schwartzPhysicalDilation 0 R hR (compactDilationFamily χ hχ Q hQ R) := by
  ext x
  simp only [cutoffProfileSchwartz_apply, schwartzPhysicalDilation_apply,
    compactDilationFamily_apply, mul_zero, Real.rpow_zero, Complex.ofReal_one,
    one_mul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

theorem schwartzOddPower_dilation_zero (R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (m : ℕ) :
    schwartzOddPower m (schwartzPhysicalDilation 0 R hR ψ) =
      schwartzPhysicalDilation 0 R hR (schwartzOddPower m ψ) := by
  ext x
  simp only [schwartzOddPower_apply, schwartzPhysicalDilation_apply, mul_zero,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem cutoffProfileSchwartz_zero_outside (R : ℝ) (hR : 0 < R)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (x : E) (hx : 2 * R < ‖x‖) :
    cutoffProfileSchwartz R hR (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ x = 0 := by
  have hr : 2 < ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    exact (lt_inv_mul_iff₀' hR).mpr hx
  simp only [cutoffProfileSchwartz_apply, SchwartzMap.postcompCLM_apply,
    Complex.ofRealCLM_apply, hχzero _ hr, Complex.ofReal_zero, zero_mul]

theorem cutoff_normalized_nonlinearity_coefficient (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (m : ℕ)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    physicalSchwartzCoefficient 1 n (schwartzOddPower m
      (compactDilationFamily (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ R)) =
    expandingFourierCoefficient a k R
      (expandingOddPower a k R ha ha1 hk hR m
        (schwartzTorusSample a k R ha1 hk hR (radianFourierKernel
          (cutoffProfileSchwartz R (lt_of_lt_of_le zero_lt_one hR)
            (χ.postcompCLM Complex.ofRealCLM)
            (hasCompactSupport_complexCutoff χ hχ) Q hQ)))) n := by
  rw [sampled_oddPower_coefficient a k R ha ha1 hk hR m _
    (cutoffProfileSchwartz_zero_outside R (lt_of_lt_of_le zero_lt_one hR)
      χ hχ hχzero Q hQ)]
  change _ = physicalSchwartzCoefficient R n _
  rw [cutoffProfileSchwartz_dilation_zero, schwartzOddPower_dilation_zero,
    physicalSchwartzCoefficient_dilation]

theorem cutoff_normalized_defect_coefficient (a b R : ℝ) (hR : 0 < R)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hstationary : ∀ y, stationarySimilarityDefect a b m Q y = 0) (n : frequencyLattice) :
    physicalSchwartzCoefficient 1 n (normalizedCutoffDefectSchwartz a b R m
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ) =
      physicalSchwartzCoefficient R n
        (cutoffResidualSchwartz χ hχ hχone hχzero a R hR m Q hQ) := by
  have he : schwartzPhysicalDilation 0 R hR
      (normalizedCutoffDefectSchwartz a b R m
        (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ) =
      cutoffResidualSchwartz χ hχ hχone hχzero a R hR m Q hQ := by
    ext y
    rw [schwartzPhysicalDilation_apply,
      normalizedCutoffDefectSchwartz_apply a b R hR m χ hχ Q hQ,
      hstationary,
      cutoffResidualSchwartz_apply χ hχ hχone hχzero a R hR m ham Q hQ]
    simp only [mul_zero, zero_add, Real.rpow_zero, Complex.ofReal_one, one_mul,
      smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rw [← he, physicalSchwartzCoefficient_dilation]

theorem cutoffSampledMode_eq_physical (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) (t : ℝ) :
    cutoffSampledMode L χ hχ Q hQ n t =
      physicalSchwartzCoefficient (expandingRadius L t) n
        (cutoffProfileSchwartz (expandingRadius L t)
          (mul_pos hL (Real.exp_pos _)) χ hχ Q hQ) := by
  exact (cutoffProfile_coefficient_fixed_scale _ (mul_pos hL (Real.exp_pos _))
    χ hχ Q hQ n).symm

theorem hasDerivAt_cutoffSampledMode (L s : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : frequencyLattice) :
    HasDerivAt (cutoffSampledMode L χ hχ Q hQ n)
      (physicalSchwartzCoefficient 1 n (cutoffVelocitySchwartz χ hχ Q hQ (expandingRadius L s))) s := by
  have hd := hasDerivAt_cutoffProfile_coefficient L s hL χ hχ Q hQ n
  have he : (fun t => schwartzLatticeCoefficient (expandingRadius L t)
      (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
        (mul_pos hL (Real.exp_pos _)) χ hχ Q hQ)) n) =
      cutoffSampledMode L χ hχ Q hQ n := by
    funext t
    exact (cutoffSampledMode_eq_physical L hL χ hχ Q hQ n t).symm
  rw [he] at hd
  convert hd using 1
  all_goals try with_reducible_and_instances rfl
  simp only [physicalSchwartzCoefficient_apply, schwartzLatticeCoefficient,
    mul_one, inv_one, one_smul, radianFourierKernel_apply]
  rfl

/-- The sampled profile has the actual Fourier mode derivative, including the
same sampled residual used in the decaying Duhamel estimate. -/
theorem hasDerivAt_cutoffSampledMode_equation (a b k L s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 0 < L)
    (hRs : 1 ≤ expandingRadius L s) (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hstationary : ∀ y, stationarySimilarityDefect a b m Q y = 0) (n : frequencyLattice) :
    let R := expandingRadius L s
    let ψ := cutoffProfileSchwartz R (lt_of_lt_of_le zero_lt_one hRs)
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
    let U := schwartzTorusSample a k R ha1 hk hRs (radianFourierKernel ψ)
    let residual := cutoffResidualSchwartz χ hχ hχone hχzero a R
      (lt_of_lt_of_le zero_lt_one hRs) m Q hQ
    HasDerivAt
      (cutoffSampledMode L (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ n)
      (((-(a : ℂ)) + Complex.I * ((b : ℂ) -
          (((R ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * ((‖n‖ ^ 2 : ℝ) : ℂ))) *
        cutoffSampledMode L (χ.postcompCLM Complex.ofRealCLM)
          (hasCompactSupport_complexCutoff χ hχ) Q hQ n s -
        Complex.I * expandingFourierCoefficient a k R
          (expandingOddPower a k R ha ha1 hk hRs m U) n -
        Complex.I * physicalSchwartzCoefficient R n residual) s := by
  intro R ψ U residual
  have hd := hasDerivAt_cutoffSampledMode L s hL
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ n
  have he := physicalSchwartzCoefficient_cutoffDefect a b R m
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ n
  rw [cutoff_normalized_defect_coefficient a b R
    (lt_of_lt_of_le zero_lt_one hRs) m ham χ hχ hχone hχzero Q hQ hstationary n,
    cutoff_normalized_nonlinearity_coefficient a k R ha ha1 hk hRs m
      χ hχ hχzero Q hQ n] at he
  apply hd.congr_deriv
  change physicalSchwartzCoefficient 1 n
    (cutoffVelocitySchwartz (χ.postcompCLM Complex.ofRealCLM)
      (hasCompactSupport_complexCutoff χ hχ) Q hQ R) = _
  change physicalSchwartzCoefficient R n residual =
    Complex.I * physicalSchwartzCoefficient 1 n
      (cutoffVelocitySchwartz (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ R) +
    (-(((R ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * ((‖n‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * (a : ℂ) + (b : ℂ)) *
        cutoffSampledMode L (χ.postcompCLM Complex.ofRealCLM)
          (hasCompactSupport_complexCutoff χ hχ) Q hQ n s -
    expandingFourierCoefficient a k R (expandingOddPower a k R ha ha1 hk hRs m U) n at he
  linear_combination Complex.I * he +
    (physicalSchwartzCoefficient 1 n
      (cutoffVelocitySchwartz (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ R) +
      (a : ℂ) * cutoffSampledMode L (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ n s) * Complex.I_sq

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

theorem continuous_sampledCutoffProfileHistory (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (sampledCutoffProfileHistory a k L T ha ha1 hk hL hT χ hχ Q hQ) :=
  (sampledCutoffProfilePath a k L T ha ha1 hk hL χ hχ Q hQ).continuous.comp continuous_projIcc

theorem sampledCutoffProfileHistory_of_mem (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (ht : t ∈ Icc 0 T) :
    sampledCutoffProfileHistory a k L T ha ha1 hk hL hT χ hχ Q hQ t =
      schwartzTorusSample a k (expandingRadius L t) ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht.1))
        (radianFourierKernel (cutoffProfileSchwartz (expandingRadius L t)
          (mul_pos (lt_of_lt_of_le zero_lt_one hL) (Real.exp_pos _)) χ hχ Q hQ)) := by
  unfold sampledCutoffProfileHistory
  rw [projIcc_of_mem _ ht]
  rfl

theorem continuous_sampledCutoffForcingHistory (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (sampledCutoffForcingHistory a k L T ha ha1 hk hL hT χ hχ hχone hχzero m Q hQ) :=
  (sampledCutoffForcingPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ).continuous.comp
    continuous_projIcc

theorem sampledCutoffForcingHistory_of_mem (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (ht : t ∈ Icc 0 T) :
    sampledCutoffForcingHistory a k L T ha ha1 hk hL hT χ hχ hχone hχzero m Q hQ t =
      (-Complex.I) • expandingOddPower a k (expandingRadius L t) ha ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht.1)) m
        (sampledCutoffProfileHistory a k L T ha ha1 hk hL hT
          (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ t) +
      (-Complex.I) • sampledCutoffResidualHistory a k L T ha ha1 hk hL hT
        χ hχ hχone hχzero m Q hQ t := by
  unfold sampledCutoffForcingHistory sampledCutoffProfileHistory sampledCutoffResidualHistory
  rw [projIcc_of_mem _ ht]
  rfl

theorem sampledCutoffProfileHistory_coefficient (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (ht : t ∈ Icc 0 T)
    (n : frequencyLattice) :
    expandingFourierCoefficient a k (expandingRadius L t)
      (sampledCutoffProfileHistory a k L T ha ha1 hk hL hT χ hχ Q hQ t) n =
      cutoffSampledMode L χ hχ Q hQ n t := by
  rw [sampledCutoffProfileHistory_of_mem a k L T ha ha1 hk hL hT χ hχ Q hQ t ht,
    schwartzTorusSample_coefficient]
  exact (cutoffSampledMode_eq_physical L (lt_of_lt_of_le zero_lt_one hL)
    χ hχ Q hQ n t).symm

theorem sampledCutoffResidualHistory_of_mem (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (t : ℝ) (ht : t ∈ Icc 0 T) :
    sampledCutoffResidualHistory a k L T ha ha1 hk hL hT χ hχ hχone hχzero m Q hQ t =
      schwartzTorusSample a k (expandingRadius L t) ha1 hk
        (hL.trans (expandingRadius_ge L t hL ht.1)) (radianFourierKernel
          (cutoffResidualSchwartz χ hχ hχone hχzero a (expandingRadius L t)
            (mul_pos (lt_of_lt_of_le zero_lt_one hL) (Real.exp_pos _)) m Q hQ)) := by
  unfold sampledCutoffResidualHistory
  rw [projIcc_of_mem _ ht]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffMildEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The genuine sampled cutoff profile is a forced mild solution -/

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingModeRate_eq_radius (a b L t : ℝ) (hL : 0 < L) (n : frequencyLattice) :
    expandingModeRate a b L t n = -(a : ℂ) + Complex.I * ((b : ℂ) -
      ((((expandingRadius L t) ^ (2 : ℕ))⁻¹ : ℝ) : ℂ) * ((‖n‖ ^ 2 : ℝ) : ℂ)) := by
  have hR : 0 < expandingRadius L t := mul_pos hL (Real.exp_pos _)
  have hp : (expandingRadius L t) ^ (-2 : ℝ) = ((expandingRadius L t) ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hR.le, Real.rpow_two]
  have he : ((expandingRadius L t) ^ (2 : ℕ))⁻¹ = L ^ (-2 : ℝ) * Real.exp (-t) := by
    have h := expandingRadius_residual_power 0 L t hL
    simp only [sub_zero, add_zero] at h
    rw [hp] at h
    simpa only [show -(2 : ℝ) * t / 2 = -t by ring] using h
  unfold expandingModeRate
  rw [he]
  push_cast
  ring

theorem hasDerivAt_sampledCutoffProfileHistory_coefficient (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hstationary : ∀ y, stationarySimilarityDefect a b m Q y = 0)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (n : frequencyLattice) :
    let u := sampledCutoffProfileHistory a k L T ha ha1 hk hL hT
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
    let r := sampledCutoffForcingHistory a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ
    HasDerivAt (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n)
      (expandingModeRate a b L t n *
        expandingFourierCoefficient a k (expandingRadius L t) (u t) n +
        expandingFourierCoefficient a k (expandingRadius L t) (r t) n) t := by
  intro u r
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hRt : 1 ≤ expandingRadius L t := hL.trans (expandingRadius_ge L t hL ht.1.le)
  have hd := hasDerivAt_cutoffSampledMode_equation a b k L t ha ha1 hk hLp hRt
    m ham χ hχ hχone hχzero Q hQ hstationary n
  have he : (fun s => expandingFourierCoefficient a k (expandingRadius L s) (u s) n) =ᶠ[𝓝 t]
      cutoffSampledMode L (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Q hQ n := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact sampledCutoffProfileHistory_coefficient a k L T ha ha1 hk hL hT
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ s
        ⟨hs.1.le, hs.2.le⟩ n
  apply (hd.congr_of_eventuallyEq he).congr_deriv
  rw [expandingModeRate_eq_radius a b L t hLp n,
    sampledCutoffProfileHistory_coefficient a k L T ha ha1 hk hL hT
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ)
      Q hQ t ⟨ht.1.le, ht.2.le⟩ n]
  have hforce : expandingFourierCoefficient a k (expandingRadius L t) (r t) n =
      (-Complex.I) * expandingFourierCoefficient a k (expandingRadius L t)
        (expandingOddPower a k (expandingRadius L t) ha ha1 hk hRt m (u t)) n +
      (-Complex.I) * physicalSchwartzCoefficient (expandingRadius L t) n
        (cutoffResidualSchwartz χ hχ hχone hχzero a (expandingRadius L t)
          (lt_of_lt_of_le zero_lt_one hRt) m Q hQ) := by
    change expandingCoefficientCLM a k (expandingRadius L t) n (r t) = _
    rw [show r t = _ from sampledCutoffForcingHistory_of_mem a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ t ⟨ht.1.le, ht.2.le⟩,
      map_add, map_smul, map_smul]
    simp only [expandingCoefficientCLM_apply, smul_eq_mul]
    rw [sampledCutoffResidualHistory_of_mem a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ t ⟨ht.1.le, ht.2.le⟩,
      schwartzTorusSample_coefficient]
    rfl
  have hu := sampledCutoffProfileHistory_of_mem a k L T ha ha1 hk hL hT
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ)
    Q hQ t ⟨ht.1.le, ht.2.le⟩
  change u t = _ at hu
  rw [hforce, hu]
  ring

theorem sampledCutoffProfile_mild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hstationary : ∀ y, stationarySimilarityDefect a b m Q y = 0)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    let u := sampledCutoffProfileHistory a k L T ha ha1 hk hL hT
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
    let r := sampledCutoffForcingHistory a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ
    u t = expandingFreeStep a b k L t ha hk hL ht.1 (u 0) +
      expandingDuhamel a b k L ha hk hL t r := by
  intro u r
  exact expandingMild_of_mode_equation a b k L T ha hk hL u r
    (continuous_sampledCutoffProfileHistory a k L T ha ha1 hk hL hT
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ).continuousOn
    (continuous_sampledCutoffForcingHistory a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ).continuousOn
    (fun s hs n => hasDerivAt_sampledCutoffProfileHistory_coefficient a b k L T
      ha ha1 hk hL hT m ham χ hχ hχone hχzero Q hQ hstationary s hs n) t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepForcing
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem exists_cutoffResidual_small_scale (a C δ : ℝ) (ha : 0 < a) (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → C * L ^ (-2 - a) ≤ δ := by
  have ht : Tendsto (fun L : ℝ => C * L ^ (-2 - a)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 2 + a by linarith)).const_mul C
    simpa only [show -(2 + a) = -2 - a by ring, mul_zero] using h
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max 1 L₀, le_max_left _ _, ?_⟩
  intro L hL
  exact (hL₀ L ((le_max_right _ _).trans hL)).le

theorem sampledCutoffProfile_forced_mild (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hstationary : ∀ y, stationarySimilarityDefect a b m Q y = 0) :
    let q := sampledCutoffProfilePath a k L T ha ha1 hk hL
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
    let g := sampledCutoffDefectPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ
    ∀ t : Icc (0 : ℝ) T, q t =
      expandingFreeStep a b k L t ha hk hL t.2.1 (q ⟨0, le_rfl, hT⟩) +
        expandingDuhamel a b k L ha hk hL t (fun τ =>
          expandingReactionHistory T hT (expandingNonlinearReaction a k L T ha ha1 hk hL m) q τ +
            g (projIcc 0 T hT τ)) := by
  intro q g t
  have h := sampledCutoffProfile_mild a b k L T ha ha1 hk hL hT m ham
    χ hχ hχone hχzero Q hQ hstationary t t.2
  have hf : sampledCutoffForcingHistory a k L T ha ha1 hk hL hT
      χ hχ hχone hχzero m Q hQ = fun τ =>
      expandingReactionHistory T hT (expandingNonlinearReaction a k L T ha ha1 hk hL m) q τ +
        g (projIcc 0 T hT τ) := rfl
  rw [hf] at h
  simpa only [sampledCutoffProfileHistory, projIcc_of_mem hT t.2,
    projIcc_of_mem hT (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)] using h

theorem exists_cutoffStep_profile_forcing_bounds (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχsupport : ∀ x : E, 1 ≤ ‖x‖ → χ x = 0) :
    let hχzero := fun x : E => fun hx : 2 < ‖x‖ => hχsupport x (by linarith)
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ R C : ℝ, 0 ≤ R ∧ 0 ≤ C ∧ ∀ (L T : ℝ) (hL : 1 ≤ L) (t : Icc (0 : ℝ) T),
        ‖sampledCutoffProfilePath a k L T ha ha1 hk hL
          (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ t‖ ≤ R ∧
        ‖sampledCutoffDefectPath a k L T ha ha1 hk hL χ hχ hχone hχzero m Q hQ t‖ ≤
          C * L ^ (-2 - a) := by
  intro hχzero
  have hχc : ∀ x : E, 1 ≤ ‖x‖ → (χ.postcompCLM Complex.ofRealCLM) x = 0 := by
    intro x hx
    simp [hχsupport x hx]
  obtain ⟨N₁, hN₁⟩ := exists_cutoffProfile_sampling_bound a k ha ha1 hk
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) hχc
  obtain ⟨N₂, hN₂⟩ := exists_sampledCutoffResidualPath_bound a k ha ha1 hk χ hχ hχone hχzero m
  refine ⟨max N₁ N₂, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨R, hR, hprofile⟩ := hN₁ Q hQ D hD
    (fun n hn => hsymbol n (hn.trans (le_max_left _ _)))
  obtain ⟨C, hC, hresidual⟩ := hN₂ Q hQ D hD
    (fun n hn => hsymbol n (hn.trans (le_max_right _ _)))
  refine ⟨R, C, hR, hC, ?_⟩
  intro L T hL t
  constructor
  · exact hprofile (expandingRadius L t) (hL.trans (expandingRadius_ge L t hL t.2.1))
  · change ‖(-Complex.I) • sampledCutoffResidualPath a k L T ha ha1 hk hL
      χ hχ hχone hχzero m Q hQ t‖ ≤ _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    apply (hresidual L T hL t).trans
    apply mul_le_of_le_one_right (mul_nonneg hC (Real.rpow_nonneg (by linarith) _))
    exact Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffPathContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale continuity of the actual sampled cutoff histories

The smooth profile and exact cutoff residual vary continuously in the
finite-time path norm.  This supplies the concrete parameter hypotheses
for the nonlinear step continuity theorem.
-/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_sampledCutoffProfilePath (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Q hQ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_cutoffProfile_sample a k ha ha1 hk χ hχ Q hQ).comp
    (continuous_expandingRadiusCurve_family T id continuous_id)

theorem continuous_sampledCutoffResidualPath (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      sampledCutoffResidualPath a k L.1 T ha ha1 hk L.2 χ hχ hχone hχzero m Q hQ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_cutoffResidual_sample a k ha ha1 hk χ hχ hχone hχzero m Q hQ).comp
    (continuous_expandingRadiusCurve_family T id continuous_id)

theorem continuous_sampledCutoffDefectPath (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 2 < ‖x‖ → χ x = 0)
    (m : ℕ) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      sampledCutoffDefectPath a k L.1 T ha ha1 hk L.2 χ hχ hχone hχzero m Q hQ) :=
  (continuous_sampledCutoffResidualPath a k T ha ha1 hk χ hχ hχone hχzero m Q hQ).const_smul
    (-Complex.I : ℂ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffContinuousStep
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous nonlinear step for the actual cutoff profile

The same family has the exact unforced mild equation, a continuous endpoint
remainder, and the scale-dependent remainder estimates.  The stationary
profile and its finite symbol bounds are the hypotheses for the step
estimates.
-/

open Set
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] expandingPicard expandingPerturbationReaction
  expandingProfileTrajectory sampledCutoffProfilePath sampledCutoffDefectPath

theorem exists_cutoffNonlinear_step_continuous (a b k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχsupport : ∀ x : E, 1 ≤ ‖x‖ → χ x = 0) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      (∀ y, stationarySimilarityDefect a b m Q y = 0) →
      ∃ δ L₀ C : ℝ, 0 < δ ∧ 1 ≤ L₀ ∧ 0 < C ∧
        let q := fun L : {L : ℝ // 1 ≤ L ∧ L₀ ≤ L} =>
          sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2.1
            (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
        ∃ (V : {L : ℝ // 1 ≤ L ∧ L₀ ≤ L} × {f : FourierL2 // ‖f‖ ≤ δ} →
            C(Icc (0 : ℝ) T, FourierL2))
          (h : {L : ℝ // 1 ≤ L ∧ L₀ ≤ L} × {f : FourierL2 // ‖f‖ ≤ δ} → FourierL2),
          Continuous V ∧ Continuous h ∧
          (∀ z, q z.1 + V z = expandingPicard a b k z.1.1 T ha hk z.1.2.1 hT
            (expandingNonlinearReaction a k z.1.1 T ha ha1 hk z.1.2.1 m)
            (q z.1 ⟨0, le_rfl, hT⟩ + z.2.1) (q z.1 + V z)) ∧
          (∀ z, ‖V z‖ ≤ C * (‖z.2.1‖ + z.1.1 ^ (-2 - a))) ∧
          (∀ z, ∃ w : C(Icc (0 : ℝ) T, FourierL2),
            (∀ t : Icc (0 : ℝ) T, w t =
              expandingFreeStep a b k z.1.1 t ha hk z.1.2.1 t.2.1 z.2.1 +
                expandingDuhamel a b k z.1.1 ha hk z.1.2.1 t
                  (expandingReactionHistory T hT
                    (expandingProfileReaction a k T ha ha1 hk m
                      (expandingRadiusCurve z.1.1 T z.1.2.1) (q z.1) 0) w)) ∧
            V z ⟨T, hT, le_rfl⟩ = w ⟨T, hT, le_rfl⟩ + h z) ∧
          (∀ z, z.2.1 = 0 → ‖h z‖ ≤ C * z.1.1 ^ (-2 - a)) ∧
          (∀ d : ℝ, 0 < d → d ≤ δ → ∀ L f j, ‖f.1‖ ≤ d → ‖j.1‖ ≤ d →
            ‖h (L, f) - h (L, j)‖ ≤ C * (d + L.1 ^ (-2 - a)) * ‖f.1 - j.1‖) := by
  let hχzero := fun x : E => fun hx : 2 < ‖x‖ => hχsupport x (by linarith)
  obtain ⟨N, hN⟩ := exists_cutoffStep_profile_forcing_bounds a k ha ha1 hk m χ hχ hχone hχsupport
  refine ⟨N, ?_⟩
  intro Q hQ D hD hsymbol hstationary
  obtain ⟨R, B, hR, hB, hbounds⟩ := hN Q hQ D hD hsymbol
  obtain ⟨δ, A, hδ, hA, hstep⟩ :=
    exists_expandingNonlinear_stepMap_continuous a b k T ha ha1 hk hT m R hR
  obtain ⟨L₀, hL₀, hsmall⟩ := exists_cutoffResidual_small_scale a B δ ha hδ
  let P := {L : ℝ // 1 ≤ L ∧ L₀ ≤ L}
  let l : P → {L : ℝ // 1 ≤ L} := fun L => ⟨L.1, L.2.1⟩
  have hl : Continuous l := continuous_subtype_val.subtype_mk _
  let q : P → C(Icc (0 : ℝ) T, FourierL2) := fun L =>
    sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2.1
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ
  let g : P → C(Icc (0 : ℝ) T, FourierL2) := fun L =>
    sampledCutoffDefectPath a k L.1 T ha ha1 hk L.2.1 χ hχ hχone hχzero m Q hQ
  let G : P → ℝ := fun L => B * L.1 ^ (-2 - a)
  have hq : Continuous q := (continuous_sampledCutoffProfilePath a k T ha ha1 hk
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Q hQ).comp hl
  have hg : Continuous g := (continuous_sampledCutoffDefectPath a k T ha ha1 hk
    χ hχ hχone hχzero m Q hQ).comp hl
  have hqb : ∀ L t, ‖q L t‖ ≤ R := fun L t => (hbounds L.1 T L.2.1 t).1
  have hgb : ∀ L t, ‖g L t‖ ≤ G L := fun L t => (hbounds L.1 T L.2.1 t).2
  have hG : ∀ L : P, 0 ≤ G L :=
    fun L => mul_nonneg hB (Real.rpow_nonneg (by linarith [L.2.1]) _)
  have hGδ : ∀ L : P, G L ≤ δ := fun L => hsmall L.1 L.2.2
  specialize hstep P l q g G hl hq hg hG hGδ hqb hgb
  obtain ⟨V, h, hcV, hch, hV, hVbound, hEnd, hzero, hlip⟩ := hstep
  let C := A * (1 + B)
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hcoeff (L : P) (x : ℝ) (hx : 0 ≤ x) :
      A * (x + G L) ≤ C * (x + L.1 ^ (-2 - a)) := by
    have hp : 0 ≤ L.1 ^ (-2 - a) := Real.rpow_nonneg (by linarith [L.2.1]) _
    have hAA : A ≤ C := by dsimp [C] <;> nlinarith [mul_nonneg hA.le hB]
    have hAB : A * B ≤ C := by dsimp [C] <;> nlinarith
    calc
      A * (x + G L) = A * x + (A * B) * L.1 ^ (-2 - a) := by dsimp [G] <;> ring
      _ ≤ C * x + C * L.1 ^ (-2 - a) := add_le_add
        (mul_le_mul_of_nonneg_right hAA hx) (mul_le_mul_of_nonneg_right hAB hp)
      _ = C * (x + L.1 ^ (-2 - a)) := by ring
  refine ⟨δ, L₀, C, hδ, hL₀, hC, V, h, hcV, hch, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact expandingPerturbation_add_mild a b k z.1.1 T ha ha1 hk z.1.2.1 hT m
      (q z.1) (g z.1) (V z) (q z.1 ⟨0, le_rfl, hT⟩) z.2.1
      (sampledCutoffProfile_forced_mild a b k z.1.1 T ha ha1 hk z.1.2.1 hT m ham
        χ hχ hχone hχzero Q hQ hstationary) (hV z)
  · intro z
    exact (hVbound z).trans (hcoeff z.1 _ (norm_nonneg _))
  · intro z
    refine ⟨expandingProfileTrajectory a b k z.1.1 T ha ha1 hk z.1.2.1 hT
      m R hR (q z.1) (hqb z.1) z.2.1, ?_, hEnd z⟩
    exact expandingProfileTrajectory_eq a b k z.1.1 T ha ha1 hk z.1.2.1 hT
      m R hR (q z.1) (hqb z.1) z.2.1
  · intro z hz
    have hb := hcoeff z.1 0 (by norm_num)
    simp only [zero_add] at hb
    exact (hzero z hz).trans hb
  · intro d hd hdδ L f j hf hj
    exact (hlip d hd hdδ L f j hf hj).trans
      (mul_le_mul_of_nonneg_right (hcoeff L d hd.le) (norm_nonneg _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffStepLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact linear endpoint in the nonlinear cutoff step -/

open Set
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem cutoffStep_linear_endpoint (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) (L : Radius) (f : FourierL2) (w : C(Icc (0 : ℝ) T, FourierL2))
    (hw : ∀ t : Icc (0 : ℝ) T, w t = expandingFreeStep a b k L.1 t ha hk L.2 t.2.1 f +
      expandingDuhamel a b k L.1 ha hk L.2 t
        (expandingReactionHistory T T.2
          (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L.1 T L.2)
            (sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Qp hQp) 0) w)) :
    w ⟨T, T.2, le_rfl⟩ = cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T L f := by
  have he := expandingProfileTrajectory_unique a b k L.1 T ha ha1 hk L.2 T.2 m Q hQ
    (sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
    (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f w hw
  exact congrArg (fun v : C(Icc (0 : ℝ) T, FourierL2) => v ⟨T, T.2, le_rfl⟩) he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffContinuousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem exists_cutoffContinuousNonlinear_steps_order (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (ham : 2 * a * (m : ℝ) = 1)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 1 ≤ ‖x‖ → χ x = 0) (T : ℝ≥0) :
    ∃ N : ℕ, ∀ (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (B : ℝ), 0 ≤ B →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 → ‖iteratedFDeriv ℝ n Qp y‖ ≤ B * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      (∀ y, stationarySimilarityDefect a b m Qp y = 0) →
      ∀ (Q : ℝ) (hQ : 0 ≤ Q),
      ∀ hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk
        (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp L‖ ≤ Q,
      HasContinuousCutoffNonlinearSteps a b k ha ha1 hk m (χ.postcompCLM Complex.ofRealCLM)
        (hasCompactSupport_complexCutoff χ hχ) Qp hQp Q hQ hqb T := by
  obtain ⟨N, hN⟩ := exists_cutoffNonlinear_step_continuous a b k T ha ha1 hk T.2 m ham
    χ hχ hχone hχzero
  refine ⟨N, ?_⟩
  intro Qp hQp B hB hsymbol hstationary Q hQ hqb
  obtain ⟨δ, L₀, C, hδ, hL₀, hC, V, h, hcV, hch, hsol, hV, hend, hzero, hlip⟩ :=
    hN Qp hQp B hB hsymbol hstationary
  refine ⟨δ, L₀, C, hδ, hL₀, hC, V, h, hcV, hch, hsol, hV, ?_, hzero, hlip⟩
  intro z
  obtain ⟨w, hw, he⟩ := hend z
  rw [he, cutoffStep_linear_endpoint a b k ha ha1 hk m
    (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ)
    Qp hQp Q hQ hqb T ⟨z.1.1, z.1.2.1⟩ z.2.1 w hw]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteSymmetryDimension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Dimension of a generator with only the three physical symmetry eigenvalues -/

namespace DefocusingNLS

theorem finite_symmetry_dimension_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : V →L[ℂ] V)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v → lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (h0 : Module.finrank ℂ (Module.End.eigenspace G.toLinearMap 0) ≤ 1)
    (h1 : Module.finrank ℂ (Module.End.eigenspace G.toLinearMap 1) ≤ 1)
    (hh : Module.finrank ℂ (Module.End.eigenspace G.toLinearMap (1 / 2)) ≤ 12) :
    Module.finrank ℂ V ≤ 14 := by
  let S := Module.End.eigenspace G.toLinearMap
  have htop : S 0 ⊔ S 1 ⊔ S (1 / 2) = ⊤ := by
    apply le_antisymm le_top
    rw [← hspan]
    apply iSup_le
    intro lam v hv
    by_cases hz : v = 0
    · simpa only [hz] using (zero_mem (S 0 ⊔ S 1 ⊔ S (1 / 2)))
    rcases hspec lam v hz (Module.End.mem_eigenspace_iff.mp hv) with rfl | rfl | rfl
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left hv)
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right hv)
    · exact Submodule.mem_sup_right hv
  have h01 := Submodule.finrank_sup_add_finrank_inf_eq (S 0) (S 1)
  have hall := Submodule.finrank_sup_add_finrank_inf_eq (S 0 ⊔ S 1) (S (1 / 2))
  rw [htop, finrank_top] at hall
  dsimp only [S] at h01 hall
  omega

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

theorem physicalCoordinateFrame_of_bijective (c : H →L[ℝ] V)
    (F : ProfileSymmetryParameters →L[ℝ] H)
    (hinj : Function.Injective (c.comp F))
    (hsurj : ∀ u, ∃ p, c (F p) = c u) :
    HasPhysicalCoordinateFrame c F := by
  let B := c.rangeRestrict.comp F
  have hi : Function.Injective B := by
    intro p q h
    exact hinj (congrArg Subtype.val h)
  have hs : Function.Surjective B := by
    rintro ⟨v, u, rfl⟩
    obtain ⟨p, hp⟩ := hsurj u
    exact ⟨p, Subtype.ext hp⟩
  let e : ProfileSymmetryParameters ≃L[ℝ] c.range :=
    (LinearEquiv.ofBijective B.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  exact ⟨e, fun _ => rfl⟩

section ComplexCoordinates
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]

theorem physicalDiagonalFrame_of_frame (π : H →L[ℝ] W) (G : W →L[ℂ] W)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : W), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (F : ProfileSymmetryParameters →L[ℝ] H)
    (hinj : Function.Injective (π.comp F))
    (hsurj : ∀ u, ∃ p, π (F p) = π u) :
    HasPhysicalDiagonalFrame π G hspan hspec F := by
  apply physicalCoordinateFrame_of_bijective (diagonalRealCoordinates π G hspan hspec) F
  · intro p q h
    apply hinj
    exact (symmetryCoordinateEquiv G hspan hspec).symm.injective h
  · intro u
    obtain ⟨p, hp⟩ := hsurj u
    exact ⟨p, congrArg (symmetryCoordinateEquiv G hspan hspec).symm hp⟩

end ComplexCoordinates

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_PhysicalDiagonalCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The fourteen physical parameters are coordinates on the real diagonal range -/

namespace DefocusingNLS

attribute [local irreducible] diagonalRealCoordinates homogeneousStableCoordinates
  symmetryCoordinateEquiv HasPhysicalCoordinateFrame

theorem physicalDiagonal_coordinate_equiv (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ]
      (HomogeneousY a k × HomogeneousY a k)) [FiniteDimensional ℂ P.range]
    (G : P.range →L[ℂ] P.range)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : P.range), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (F : ProfileSymmetryParameters →L[ℝ] HomogeneousY a k) (hF : Function.Injective F)
    (hfix : ∀ p, P (homogeneousComplexEmbed a k ha ha1 hk (F p)) =
      homogeneousComplexEmbed a k ha ha1 hk (F p))
    (hrange : ∀ u, ∃ p, P (homogeneousComplexEmbed a k ha ha1 hk u) =
      homogeneousComplexEmbed a k ha ha1 hk (F p)) :
    HasPhysicalDiagonalFrame (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec F := by
  apply physicalDiagonalFrame_of_frame (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec F
  · intro p r h
    unfold homogeneousStableCoordinates at h
    have he := congrArg (fun v : P.range =>
      homogeneousComplexReal a k ha ha1 hk (v : HomogeneousY a k × HomogeneousY a k)) h
    change homogeneousComplexReal a k ha ha1 hk
        (P (homogeneousComplexEmbed a k ha ha1 hk (F p))) =
      homogeneousComplexReal a k ha ha1 hk
        (P (homogeneousComplexEmbed a k ha ha1 hk (F r))) at he
    rw [hfix, hfix, homogeneousComplexReal_embed, homogeneousComplexReal_embed] at he
    exact hF he
  · intro u
    obtain ⟨p, hp⟩ := hrange u
    refine ⟨p, Subtype.ext ?_⟩
    unfold homogeneousStableCoordinates
    exact (hfix p).trans hp.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedContinuousNonlinearStep
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous nonlinear cutoff steps for the actual matched stationary profile -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem radialMatched_continuous_nonlinear_steps (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (k : ℝ) (hk : 8 < k)
    (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ))
    (hχone : ∀ x : E, ‖x‖ < 1 / 2 → χ x = 1)
    (hχzero : ∀ x : E, 1 ≤ ‖x‖ → χ x = 0) (T : ℝ≥0) :
    let a := radialShootingA n
    let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
    let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
    let b := radialShootingB (profileMatchingParameter z)
    let Qp := radialMatchedCartesian n z
    let hQp := radialMatchedCartesian_contDiff n z hX hz
    ∀ (Q : ℝ) (hQ : 0 ≤ Q),
    ∀ hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp L‖ ≤ Q,
    HasContinuousCutoffNonlinearSteps a b k ha ha1 hk (n + radialInnerShootingThreshold)
      (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp Q hQ hqb T := by
  intro a ha ha1 b Qp hQp Q hQ hqb
  have hm : (n + radialInnerShootingThreshold : ℝ) ≠ 0 := by
    exact_mod_cast (radialShootingInner_power_pos n (profileMatchingParameter z)).ne'
  have ham : 2 * a * ((n + radialInnerShootingThreshold : ℕ) : ℝ) = 1 := by
    dsimp [a, radialShootingA]
    push_cast
    field_simp
  obtain ⟨N, hN⟩ := exists_cutoffContinuousNonlinear_steps_order a b k ha ha1 hk
    (n + radialInnerShootingThreshold) ham χ hχ hχone hχzero T
  obtain ⟨B, hB, hb⟩ := radialMatchedCartesian_finite_symbol n z hX hz N
  exact hN Qp hQp B hB hb (radialMatchedCartesian_stationary n z hX hz) Q hQ hqb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPhysicalContour
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual matched contour consists exactly of the physical fourteen directions -/

open Filter Topology
open scoped NNReal

namespace DefocusingNLS
open ProfileCertificate
local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatched_contour_physical_frame (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ (_hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
      (_hz : radialMatchingMap n z = 0) (N : ℕ)
      (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < (N : ℝ))
      (q : HomogeneousY (radialShootingA n) N)
      (_hq : ∀ y : E, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk q y =
        radialMatchedCartesian n z y)
      (P : (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N) →L[ℂ]
        (HomogeneousY (radialShootingA n) N × HomogeneousY (radialShootingA n) N)),
      IsIdempotentElem P → ∀ hcomm : ∀ s, Commute
        (homogeneousComplexLinearizedStep (radialShootingA n)
          (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
          (n + radialInnerShootingThreshold) q s) P,
      FiniteDimensional ℂ P.range →
      HasSymmetryRangeGenerator
        (homogeneousComplexLinearizedStep (radialShootingA n)
          (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
          (n + radialInnerShootingThreshold) q) P hcomm →
      ∀ D δ : ℝ, 0 < δ →
      (∀ s : ℝ≥0, ∀ w, P w = 0 →
        ‖homogeneousComplexLinearizedStep (radialShootingA n)
          (radialShootingB (profileMatchingParameter z)) N ha ha1 hk
          (n + radialInnerShootingThreshold) q s w‖ ≤ D * Real.exp (-δ * (s : ℝ)) * ‖w‖) →
      ∃ F : ProfileSymmetryParameters →L[ℝ] HomogeneousY (radialShootingA n) N,
        Function.Injective F ∧
        (∀ p y, homogeneousPhysicalCLM (radialShootingA n) N ha ha1 hk (F p) y =
          (p.1 : ℂ) * (Complex.I * radialMatchedCartesian n z y) +
          (p.2.2 : ℂ) * (((radialShootingA n : ℂ) -
            Complex.I * (radialShootingB (profileMatchingParameter z) : ℂ)) * radialMatchedCartesian n z y +
              cartesianTransport (radialMatchedCartesian n z) y) +
            cartesianDerivative p.2.1 (radialMatchedCartesian n z) y) ∧
        Submodule.span ℂ (Set.range (fun p =>
          homogeneousComplexEmbed (radialShootingA n) N ha ha1 hk (F p))) = P.range := by
  filter_upwards [radialMatched_contour_symmetry_dimensions hRou] with n hn
  intro z hX hz N ha ha1 hk q hq P hP hcomm hfin hgen D δ hδ hdecay
  let : FiniteDimensional ℂ P.range := hfin
  obtain ⟨G, hG, hspec, hspan⟩ := hgen
  obtain ⟨h0, h1, hh⟩ := hn z hX hz N ha ha1 hk q hq P hcomm hfin G hG
  have hdim := finite_symmetry_dimension_le G hspec hspan h0 h1 hh
  obtain ⟨F, hF, hphys⟩ := radialMatched_physical_symmetry_frame n z hX hz N ha ha1 hk q hq
  refine ⟨F, hF, hphys, homogeneous_physical_frame_spans _ N ha ha1 hk F hF P ?_ hdim⟩
  exact radialMatched_projection_fixes_physical_frame n z hX hz N ha ha1 hk q hq
    P hP hcomm D δ hδ hdecay F hphys

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCoordinateStableOrbit
attribute [-simp] _root_.OAI.DefocusingNLS.physicalModulationParameterEquiv_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual global stable graph and the fourteen physical coordinates -/

open Filter Topology
open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] homogeneousStableCoordinates
  HasContinuousCoordinateStableOrbits HasContinuousDiagonalCoordinateOrbits
  HasPhysicalDiagonalFrame HasPhysicalCoordinateFrame HasContinuousDiagonalCoordinateData
  homogeneousPhysicalCLM homogeneousComplexLinearizedStep cutoffProfileEndpoint
  HasPhysicalCoordinateStableOrbits

theorem radialMatched_exists_coordinate_stable_orbits_oai (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) →
      ∀ (χ : 𝓢(E, ℝ)) (hχ : HasCompactSupport (χ : E → ℝ)),
      (∀ y : E, 1 ≤ ‖y‖ → χ y = 0) → (∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) →
      ∃ N : ℕ, ∃ hk10 : 10 < ((N + 1 : ℕ) : ℝ),
        let hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
        let a := radialShootingA n
        let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
        let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
        let b := radialShootingB (profileMatchingParameter z)
        let m := n + radialInnerShootingThreshold
        let Qp := radialMatchedCartesian n z
        let hQp := radialMatchedCartesian_contDiff n z hX hz
        ∃ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
          (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x = Qp x) ∧
          ∃ P : (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)) →L[ℂ]
              (HomogeneousY a ((N + 1 : ℕ) : ℝ) × HomogeneousY a ((N + 1 : ℕ) : ℝ)),
            IsIdempotentElem P ∧ ∃ hfin : FiniteDimensional ℂ P.range,
            letI := hfin
            HasPhysicalCoordinateStableOrbits a b (N + 1 : ℕ) ha ha1 hk m
              (χ.postcompCLM Complex.ofRealCLM) (hasCompactSupport_complexCutoff χ hχ) Qp hQp
              (homogeneousStableCoordinates a (N + 1 : ℕ) ha ha1 hk P) := by
  filter_upwards [radialMatched_exists_stable_transfer_with_contour hRou,
    radialMatched_contour_physical_frame hRou] with n hn hphysical
  intro z hX hz χ hχ hχzero hχone
  let χc := χ.postcompCLM Complex.ofRealCLM
  have hχc := hasCompactSupport_complexCutoff χ hχ
  have hc0 : ∀ y : E, 1 ≤ ‖y‖ → χc y = 0 := by
    intro y hy
    simp only [χc, SchwartzMap.postcompCLM_apply, hχzero y hy, map_zero]
  have hc1 : ∀ y : E, ‖y‖ ≤ 1 / 2 → χc y = 1 := by
    intro y hy
    simp only [χc, SchwartzMap.postcompCLM_apply, hχone y hy,
      Complex.ofRealCLM_apply, Complex.ofReal_one]
  obtain ⟨N, hk10, q, hq, P, hP, hfin, hcomm, hgen, D, δ, hδ, hdecay,
    Q, hQ, hqb, hkernel⟩ := hn z hX hz χc hχc hc0 hc1
  let : FiniteDimensional ℂ P.range := hfin
  let k : ℝ := (N + 1 : ℕ)
  have hk : 8 < k := lt_trans (by norm_num) hk10
  let a := radialShootingA n
  let b := radialShootingB (profileMatchingParameter z)
  let m := n + radialInnerShootingThreshold
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  let Qp := radialMatchedCartesian n z
  have hQp := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨G, hG, hspec, hspan⟩ := hgen
  have hlinear := cutoffProfile_continuous_coordinate_steps a b k ha ha1 hk10 m
    χc hχc hc0 hc1 Qp hQp q hq Q hQ hqb P hcomm G hG hspan hspec
  have hlin : HasContinuousDiagonalCoordinateData a k ha ha1 hk
      (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec χc
      (cutoffProfileEndpoint a b k ha ha1 hk m χc hχc Qp hQp Q hQ hqb) := by
    apply hlinear
    intro β hβ
    obtain ⟨T₀, hT₀, hT⟩ := hkernel β hβ
    refine ⟨T₀, hT₀, fun T hTT => ?_⟩
    obtain ⟨L₀, hL₀⟩ := hT T T.2 hTT
    refine ⟨L₀, fun L hL f hf hzero => ?_⟩
    simpa only [cutoffProfileEndpoint_apply] using hL₀ L hL f hf hzero
  have horbit := continuousDiagonalCoordinateOrbits_of_linear a b k ha ha1 hk m
    χc hχc Qp hQp Q hQ hqb (homogeneousStableCoordinates a k ha ha1 hk P) G hspan hspec hlin
    (fun T => radialMatched_continuous_nonlinear_steps n z hX hz k hk χ hχ
      (fun y hy => hχone y hy.le) hχzero T Q hQ hqb)
  obtain ⟨F, hF, hphys, hFspan⟩ := hphysical z hX hz (N + 1) ha ha1 hk q hq
    P hP hcomm hfin ⟨G, hG, hspec, hspan⟩ D δ hδ hdecay
  have hfix := radialMatched_projection_fixes_physical_frame n z hX hz ((N + 1 : ℕ) : ℝ)
    ha ha1 hk q hq P hP hcomm D δ hδ hdecay F hphys
  have hrange := homogeneous_projection_real_frame_range a b k ha ha1 hk m q P hP hcomm
    ⟨G, hG, hspec, hspan⟩ D δ hδ hdecay F hFspan
  have hB := physicalDiagonal_coordinate_equiv a k ha ha1 hk P G hspan hspec
    F hF hfix hrange
  refine ⟨N, hk10, q, hq, P, hP, hfin, ?_⟩
  unfold HasPhysicalCoordinateStableOrbits
  exact ⟨G, hspan, hspec, F, hF, hphys, hB, horbit⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits_oai := @OAI.DefocusingNLS.radialMatched_exists_coordinate_stable_orbits_oai
