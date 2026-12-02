-- Prove2me | solution 1 for OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:38:06.779543+00:00
-- url     : https://prove2.me/submissions/53066507-9f44-44bd-a903-436a837a417a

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
import Theorems.hex_59.hex_6a.Thm_OAI_DefocusingNLS_cutoffProfile_diagonal_coordinate_transfer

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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierSeries
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem continuous_localizedFourierSeries (L : ℝ) (χ : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (hv : Summable (fun n => ‖v n‖)) :
    Continuous (localizedFourierSeries L χ v) := by
  exact (χ.continuous.comp (continuous_const_smul L⁻¹)).mul
    ((continuous_spatialFourierSeries v hv).comp (continuous_const_smul L⁻¹))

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
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem exists_schwartzTorusSample_norm_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∀ hL : 1 ≤ L,
      ‖schwartzTorusSample a k L ha1 hk hL K‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_weightedSchwartz_torus_sampling_bound a k ha1 hk K
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro L hL
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (schwartzTorusSample a k L ha1 hk hL K)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hsq : ‖schwartzTorusSample a k L ha1 hk hL K‖ ^ 2 ≤ C := by
    rw [hn]
    exact (hb L hL).2
  nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C,
    norm_nonneg (schwartzTorusSample a k L ha1 hk hL K)]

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem homogeneousLocalization_ae (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    homogeneousLocalization a k L ha ha1 hk hL χ f =ᵐ[homogeneousFourierMeasure a k]
      radianFourierIntegral (expandingPhysicalLocalization a k L χ f) :=
  MemLp.coeFn_toLp _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCoordinateMap
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem expandingCoordinates_norm_le (a k C : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hC : 0 ≤ C) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F)
    (hCb : ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖homogeneousLocalizationCLM a k L ha ha1 hk hL χ f‖ ≤ C * ‖f‖)
    (L : {L : ℝ // 1 ≤ L}) : ‖expandingCoordinates a k ha ha1 hk χ π L‖ ≤ ‖π‖ * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hC)
  intro f
  calc
    _ ≤ ‖π‖ * ‖homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f‖ := π.le_opNorm _
    _ ≤ ‖π‖ * (C * ‖f‖) := mul_le_mul_of_nonneg_left (hCb L.1 L.2 f) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierInversion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inversion with the exact radian Fourier normalization -/

open MeasureTheory
open scoped FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem inverseRadianFourier_radianFourier (f : E → ℂ) (y : E) :
    inverseRadianFourier (radianFourierIntegral f) y = (𝓕⁻ (𝓕 f)) y := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he : radianFourierIntegral f = (fun ξ => 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) :=
    funext (radianFourierIntegral_eq_fourier f)
  unfold inverseRadianFourier
  rw [he, radianFourier_dilation (2 * Real.pi) hp, radianFourierIntegral_eq_fourier]
  simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [← Real.fourierInv_eq_fourier_neg (𝓕 f) y]
  change ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (12 : ℕ) : ℝ) : ℂ) * (𝓕⁻ (𝓕 f)) y) = (𝓕⁻ (𝓕 f)) y
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 12 hp.ne'),
    Complex.ofReal_one, one_mul]

theorem inverseRadianFourier_radianFourier_of_integrable {f : E → ℂ}
    (hc : Continuous f) (hf : Integrable f) (hF : Integrable (radianFourierIntegral f)) (y : E) :
    inverseRadianFourier (radianFourierIntegral f) y = f y := by
  have hF' : Integrable (𝓕 f) := by
    have h := hF.comp_smul (by positivity : 2 * Real.pi ≠ 0)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext ξ
    rw [radianFourierIntegral_eq_fourier]
    simp only [smul_smul, inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0), one_smul]
  rw [inverseRadianFourier_radianFourier]
  exact congrFun (hc.fourierInv_fourier_eq hf hF') y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalizationPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact physical meaning of the localization operator

The map into the completed homogeneous space represents the actual cutoff
χ(y/L)v(y) at every point, not only almost everywhere in Fourier variables.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_expandingPhysicalLocalization (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) : Continuous (expandingPhysicalLocalization a k L χ f) := by
  rw [expandingPhysicalLocalization_eq_series a k L ha ha1 hk hL]
  exact continuous_localizedFourierSeries L χ _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)

/-- The completed-space localization is pointwise the cutoff of the actual torus function. -/
theorem homogeneousLocalization_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousLocalizationCLM a k L ha ha1 hk hL χ f) y =
        expandingPhysicalLocalization a k L χ f y := by
  have hAE := (homogeneousLocalization_ae a k L ha ha1 hk hL χ f).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  have hF := (integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk
    (memLp_expandingPhysicalLocalization_fourier a k L ha ha1 hk hL χ f)).1
  change inverseRadianFourier (homogeneousLocalization a k L ha ha1 hk hL χ f) y = _
  rw [inverseRadianFourier_congr_ae hAE]
  exact inverseRadianFourier_radianFourier_of_integrable
    (continuous_expandingPhysicalLocalization a k L ha ha1 hk hL χ f)
    (integrable_expandingPhysicalLocalization a k L ha ha1 hk hL χ f) hF y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalizationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the actual radius-dependent localization

Localization at radius L factors through the fixed radius-one localization,
the exact inverse weight transfer, and physical homogeneous dilation.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] homogeneousLocalizationCLM homogeneousDilation expandingInverseTransfer

theorem homogeneousLocalization_dilation (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    homogeneousLocalizationCLM a k L ha ha1 hk hL χ f =
      ((L ^ (2 * a) : ℝ) : ℂ) • homogeneousDilation a k L ha ha1 hk hL
        (homogeneousLocalizationCLM a k 1 ha ha1 hk le_rfl χ
          (expandingInverseTransfer a k L ha hk hL f)) := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  ext y
  rw [map_smul]
  change homogeneousPhysicalCLM a k ha ha1 hk
    (homogeneousLocalizationCLM a k L ha ha1 hk hL χ f) y =
      ((L ^ (2 * a) : ℝ) : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousDilation a k L ha ha1 hk hL
          (homogeneousLocalizationCLM a k 1 ha ha1 hk le_rfl χ
            (expandingInverseTransfer a k L ha hk hL f))) y
  rw [homogeneousDilation_physical, homogeneousLocalization_physical,
    homogeneousLocalization_physical]
  simp only [expandingPhysicalLocalization, inv_one, one_smul]
  rw [expandingInverseTransfer_function a k L ha ha1 hk hL]
  have hc : L ^ (2 * a) * L ^ (-2 * a) = 1 := by
    rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one hL)]
    simp
  rw [← mul_assoc, ← Complex.ofReal_mul, hc, Complex.ofReal_one, one_mul]

theorem continuous_homogeneousLocalization (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    Continuous (fun p : Radius × FourierL2 =>
      homogeneousLocalizationCLM a k p.1.1 ha ha1 hk p.1.2 χ p.2) := by
  have he : (fun p : Radius × FourierL2 =>
      homogeneousLocalizationCLM a k p.1.1 ha ha1 hk p.1.2 χ p.2) =
      (fun p : Radius × FourierL2 => ((p.1.1 ^ (2 * a) : ℝ) : ℂ) •
        homogeneousDilation a k p.1.1 ha ha1 hk p.1.2
          (homogeneousLocalizationCLM a k 1 ha ha1 hk le_rfl χ
            (expandingInverseTransfer a k p.1.1 ha hk p.1.2 p.2))) :=
    funext (fun p => homogeneousLocalization_dilation a k p.1.1 ha ha1 hk p.1.2 χ p.2)
  rw [he]
  have hi := ((continuous_expandingInverseTransfer a k ha hk).comp continuous_fst).clm_apply
    (continuous_snd : Continuous (fun p : Radius × FourierL2 => p.2))
  have hj := (homogeneousLocalizationCLM a k 1 ha ha1 hk le_rfl χ).continuous.comp hi
  have hd := (continuous_homogeneousDilation_uncurry a k ha ha1 hk).comp
    (continuous_fst.prodMk hj)
  exact (Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp continuous_fst).rpow_const
      (fun p => Or.inl (lt_of_lt_of_le zero_lt_one p.1.2).ne'))).smul hd

theorem continuous_expandingCoordinates_apply {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (π : HomogeneousY a k →L[ℝ] F) :
    Continuous (fun p : Radius × FourierL2 => expandingCoordinates a k ha ha1 hk χ π p.1 p.2) :=
  π.continuous.comp (continuous_homogeneousLocalization a k ha ha1 hk χ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fixed Schwartz samples converge locally as the torus expands -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_schwartz_periodization (ψ : 𝓢(E, ℂ)) (y : E)
    (L : ℕ → ℝ) (hL : ∀ j, 1 ≤ L j) (hLinf : Tendsto L atTop atTop) :
    Tendsto (fun j => ∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L j) • (n : E)))
      atTop (𝓝 (ψ y)) := by
  classical
  let M : ℝ := 2 ^ (14 : ℕ) *
    (Finset.Iic (14, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) ψ
  have hM : 0 ≤ M := by dsimp [M] <;> positivity
  have hdecay (x : E) : (1 + ‖x‖) ^ 14 * ‖ψ x‖ ≤ M := by
    simpa only [M, norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
        (m := (14, 0)) (k := 14) (n := 0) (by decide) (by decide) ψ x
  let bound := fun n : frequencyLattice => M * ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹
  have hs : Summable bound := by
    have h := summable_sobolev_variances 0 7 (by norm_num)
    have hh : Summable (fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹) := by
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      ext n
      norm_num [Real.rpow_neg]
    exact hh.mul_left M
  have htriangle (j : ℕ) (n : frequencyLattice) :
      (2 * Real.pi * ‖n‖) * L j - ‖y‖ ≤ ‖y + (2 * Real.pi * L j) • (n : E)‖ := by
    have ht := norm_sub_le (y + (2 * Real.pi * L j) • (n : E)) y
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < 2 * Real.pi * L j by positivity [hL j]), Submodule.norm_coe] at ht
    nlinarith
  have hp (n : frequencyLattice) :
      Tendsto (fun j => ψ (y + (2 * Real.pi * L j) • (n : E))) atTop
        (𝓝 (if n = 0 then ψ y else 0)) := by
    by_cases hn : n = 0
    · subst n
      simpa only [ite_true, if_true, Submodule.coe_zero, smul_zero, add_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => ψ y) atTop (𝓝 (ψ y)))
    · have hnpos : 0 < 2 * Real.pi * ‖n‖ := by
        positivity [lt_of_lt_of_le zero_lt_one (one_le_norm_frequencyLattice hn)]
      have hnorm : Tendsto (fun j => ‖y + (2 * Real.pi * L j) • (n : E)‖) atTop atTop :=
        tendsto_atTop_mono (fun j => htriangle j n)
          (by simpa only [sub_eq_add_neg] using
            tendsto_atTop_add_const_right atTop (-‖y‖) (hLinf.const_mul_atTop hnpos))
      have he : Tendsto (fun j => y + (2 * Real.pi * L j) • (n : E)) atTop (cocompact E) := by
        simpa only [Metric.cobounded_eq_cocompact] using
          (tendsto_norm_atTop_iff_cobounded.mp hnorm)
      rw [ite_eq_right hn]
      exact (SchwartzMap.tendsto_cocompact ψ).comp he
  have hb : ∀ᶠ j in atTop, ∀ n : frequencyLattice,
      ‖ψ (y + (2 * Real.pi * L j) • (n : E))‖ ≤ bound n := by
    filter_upwards [hLinf.eventually (eventually_ge_atTop ‖y‖)] with j hj n
    have hnorm : ‖n‖ ≤ ‖y + (2 * Real.pi * L j) • (n : E)‖ := by
      by_cases hn : n = 0
      · simp only [hn, norm_zero]
        positivity
      · have hn1 := one_le_norm_frequencyLattice hn
        have hp := Real.pi_gt_three
        have hLj := hL j
        have hprod := mul_le_mul_of_nonneg_left hLj
          (mul_nonneg (by linarith : 0 ≤ 2 * Real.pi - 1) (norm_nonneg n))
        have hyprod := mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ ‖n‖)
        nlinarith [htriangle j n]
    have hw : (1 + ‖n‖ ^ 2) ^ (7 : ℕ) ≤
        (1 + ‖y + (2 * Real.pi * L j) • (n : E)‖) ^ 14 := by
      calc
        _ ≤ ((1 + ‖y + (2 * Real.pi * L j) • (n : E)‖) ^ 2) ^ (7 : ℕ) := by
          gcongr
          calc
            1 + ‖n‖ ^ 2 ≤ (1 + ‖n‖) ^ 2 := by nlinarith [norm_nonneg n]
            _ ≤ (1 + ‖y + (2 * Real.pi * L j) • (n : E)‖) ^ 2 := by gcongr
        _ = _ := by ring
    change _ ≤ M * ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (1 + ‖y + (2 * Real.pi * L j) • (n : E)‖) ^ 14 *
          ‖ψ (y + (2 * Real.pi * L j) • (n : E))‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hw (norm_nonneg
          (ψ (y + (2 * Real.pi * L j) • (n : E))))]
      _ ≤ M := hdecay _
  have h := tendsto_tsum_of_dominated_convergence hs hp hb
  simpa only [tsum_ite_eq] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingLocalBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A summable bound for Schwartz samples on bounded radius intervals -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartz_scaled_squared_decay (K : 𝓢(E, ℂ)) (M : ℝ) (hM : 1 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℝ), 1 ≤ L → L ≤ M → ∀ n : frequencyLattice,
      ‖K (L⁻¹ • (n : E))‖ ^ 2 ≤ D * ((1 + ‖n‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
  let C := SchwartzMap.seminorm ℝ 0 0 (weightedSchwartzKernel 12 K)
  have hC : 0 ≤ C := apply_nonneg _ _
  refine ⟨M ^ (24 : ℕ) * C ^ 2, by positivity, fun L hL hLM n => ?_⟩
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let x := L⁻¹ • (n : E)
  have hx : L * ‖x‖ = ‖n‖ := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLp, Submodule.norm_coe,
      ← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul]
  have hbase : 1 + ‖n‖ ^ 2 ≤ M ^ 2 * (1 + ‖x‖ ^ 2) := by
    have hsq : L ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hLp.le hLM 2
    have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖x‖)
    have hx2 := congrArg (fun r : ℝ => r ^ 2) hx
    rw [mul_pow] at hx2
    nlinarith [sq_nonneg (M - 1)]
  have hb : (1 + ‖x‖ ^ 2) ^ (6 : ℕ) * ‖K x‖ ≤ C := by
    have h := SchwartzMap.norm_le_seminorm ℝ (weightedSchwartzKernel 12 K) x
    rw [weightedSchwartzKernel_norm] at h
    norm_num at h
    exact h
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖x‖ ^ 2) ^ (6 : ℕ) * ‖K x‖) hb 2
  have hs' : (1 + ‖x‖ ^ 2) ^ (12 : ℕ) * ‖K x‖ ^ 2 ≤ C ^ 2 := by nlinarith [hs]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖n‖ ^ 2) hbase 12
  have hp' : (1 + ‖n‖ ^ 2) ^ (12 : ℕ) ≤ M ^ (24 : ℕ) * (1 + ‖x‖ ^ 2) ^ (12 : ℕ) := by
    simpa only [mul_pow, ← pow_mul, show 2 * 12 = 24 by norm_num] using hp
  apply (le_mul_inv_iff₀ (by positivity : 0 < (1 + ‖n‖ ^ 2) ^ (12 : ℕ))).mpr
  calc
    _ ≤ M ^ (24 : ℕ) * ((1 + ‖x‖ ^ 2) ^ (12 : ℕ) * ‖K x‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hp' (sq_nonneg ‖K x‖)]
    _ ≤ M ^ (24 : ℕ) * C ^ 2 := mul_le_mul_of_nonneg_left hs' (pow_nonneg hMp.le _)

theorem weightedSchwartzKernel_norm_sq (s : ℝ) (K : 𝓢(E, ℂ)) (x : E) :
    ‖weightedSchwartzKernel s K x‖ ^ 2 = (1 + ‖x‖ ^ 2) ^ s * ‖K x‖ ^ 2 := by
  rw [weightedSchwartzKernel_norm, mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  norm_num

theorem schwartzTorusSample_local_bound (a k M : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hM : 1 ≤ M) (K : 𝓢(E, ℂ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℝ) (hL : 1 ≤ L), L ≤ M → ∀ n : frequencyLattice,
      ‖schwartzTorusSample a k L ha1 hk hL K n‖ ^ 2 ≤
        D * ((1 + ‖n‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
  obtain ⟨D₀, hD₀, hb₀⟩ := schwartz_scaled_squared_decay (weightedSchwartzKernel (6 - a) K) M hM
  obtain ⟨D₁, hD₁, hb₁⟩ := schwartz_scaled_squared_decay (weightedSchwartzKernel k K) M hM
  refine ⟨D₀ + D₁, add_nonneg hD₀ hD₁, fun L hL hLM n => ?_⟩
  let x := L⁻¹ • (n : E)
  have hx : ‖x‖ = ‖n‖ / L := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (lt_of_lt_of_le zero_lt_one hL),
      Submodule.norm_coe, div_eq_inv_mul]
  have hlo : (L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) ≤ (1 + ‖x‖ ^ 2) ^ (6 - a) := by
    rw [hx]
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)) le_rfl) (by linarith)
  have hhi : (‖n‖ / L) ^ (2 * k) ≤ (1 + ‖x‖ ^ 2) ^ k := by
    rw [hx]
    calc
      _ = ((‖n‖ / L) ^ (2 : ℕ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hvol : ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    apply one_le_pow₀
    nlinarith [Real.pi_gt_three]
  have hcoef : ‖schwartzTorusSample a k L ha1 hk hL K n‖ ^ 2 ≤
      ‖weightedSchwartzKernel (6 - a) K x‖ ^ 2 + ‖weightedSchwartzKernel k K x‖ ^ 2 := by
    change ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2 ≤ _
    rw [weightedSchwartzLatticeCoefficient_norm_sq a k L hL,
      weightedSchwartzKernel_norm_sq, weightedSchwartzKernel_norm_sq]
    calc
      _ ≤ ((1 + ‖x‖ ^ 2) ^ (6 - a) + (1 + ‖x‖ ^ 2) ^ k) * ‖K x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by positivity)).trans
          (mul_le_of_le_one_left (by positivity) hvol)
      _ = _ := by ring
  exact hcoef.trans (by simpa only [add_mul] using add_le_add (hb₀ L hL hLM n) (hb₁ L hL hLM n))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSampleContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of a fixed Schwartz sample in the torus radius -/

open Filter Topology
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem continuous_schwartzTorusSample_coordinate (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    Continuous (fun L : Radius => schwartzTorusSample a k L.1 ha1 hk L.2 K n) := by
  have hpos (L : Radius) : L.1 ≠ 0 := (lt_of_lt_of_le zero_lt_one L.2).ne'
  have hlo : Continuous (fun L : Radius => L.1 ^ (2 * a)) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl (hpos L))
  have hhi : Continuous (fun L : Radius => L.1 ^ (12 - 2 * k)) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl (hpos L))
  have hw : Continuous (fun L : Radius => expandingSobolevWeight a k L.1 n) := by
    unfold expandingSobolevWeight expandingSobolevWeightSq
    exact continuous_const.mul (Real.continuous_sqrt.comp
      ((hlo.mul continuous_const).add (hhi.mul continuous_const)))
  have hv : Continuous (fun L : Radius => ((2 * Real.pi * L.1) ^ (12 : ℕ))⁻¹) :=
    ((continuous_const.mul continuous_subtype_val).pow 12).inv₀ (fun L => by
      exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (hpos L)))
  have hx : Continuous (fun L : Radius => L.1⁻¹ • (n : E)) :=
    (continuous_subtype_val.inv₀ hpos).smul continuous_const
  change Continuous (fun L : Radius => (expandingSobolevWeight a k L.1 n : ℂ) *
    ((((2 * Real.pi * L.1) ^ (12 : ℕ))⁻¹ : ℝ) * K (L.1⁻¹ • (n : E))))
  exact (Complex.continuous_ofReal.comp hw).mul
    ((Complex.continuous_ofReal.comp hv).mul (K.continuous.comp hx))

theorem continuous_schwartzTorusSample (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (K : 𝓢(E, ℂ)) :
    Continuous (fun L : Radius => schwartzTorusSample a k L.1 ha1 hk L.2 K) := by
  rw [continuous_iff_continuousAt]
  intro L₀
  obtain ⟨D, hD, hbD⟩ := schwartzTorusSample_local_bound a k (L₀.1 + 1) ha1 hk
    (by linarith [L₀.2]) K
  have hnear : ∀ᶠ L : Radius in 𝓝 L₀, L.1 ≤ L₀.1 + 1 :=
    (continuous_subtype_val.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by linarith : L₀.1 < L₀.1 + 1))).mono
        (fun _ h => h.le)
  have hs : Summable (fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (12 : ℕ))⁻¹) := by
    convert summable_sobolev_variances 0 12 (by norm_num) using 1
    all_goals try with_reducible_and_instances rfl
    ext n
    norm_num [Real.rpow_neg]
  have hb : ∀ᶠ L : Radius in 𝓝 L₀, ∀ n : frequencyLattice,
      ‖schwartzTorusSample a k L.1 ha1 hk L.2 K n -
        schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K n‖ ^ 2 ≤
          4 * D * ((1 + ‖n‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
    filter_upwards [hnear] with L hL n
    have h₁ := hbD L.1 L.2 hL n
    have h₀ := hbD L₀.1 L₀.2 (by linarith) n
    have ht := norm_sub_le (schwartzTorusSample a k L.1 ha1 hk L.2 K n)
      (schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K n)
    have hsq := sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.2 ht
    nlinarith [sq_nonneg (‖schwartzTorusSample a k L.1 ha1 hk L.2 K n‖ -
      ‖schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K n‖)]
  have hlim := tendsto_tsum_of_dominated_convergence (hs.mul_left (4 * D))
    (f := fun L n => ‖schwartzTorusSample a k L.1 ha1 hk L.2 K n -
      schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K n‖ ^ 2)
    (g := fun _ => (0 : ℝ)) (𝓕 := 𝓝 L₀)
    (by
      intro n
      have hc : Continuous (fun L : Radius =>
          ‖schwartzTorusSample a k L.1 ha1 hk L.2 K n -
            schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K n‖ ^ 2) :=
        (((continuous_schwartzTorusSample_coordinate a k ha1 hk K n).sub
          continuous_const).norm.fun_pow 2)
      simpa using (hc.continuousAt (x := L₀)).tendsto)
    (by
      filter_upwards [hb] with L hL n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hL n)
  have hsq : Tendsto (fun L : Radius => ‖schwartzTorusSample a k L.1 ha1 hk L.2 K -
      schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K‖ ^ 2) (𝓝 L₀) (𝓝 0) := by
    have heq (L : Radius) := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (schwartzTorusSample a k L.1 ha1 hk L.2 K - schwartzTorusSample a k L₀.1 ha1 hk L₀.2 K)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at heq
    simpa only [heq, tsum_zero] using hlim
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchwartzFrame
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite family of Schwartz functions realizes every finite coordinate -/

open Set
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem homogeneousSchwartz_coordinates_surjective (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (π : HomogeneousY a k →L[ℝ] F) (hπ : Function.Surjective π) :
    Function.Surjective (fun f : 𝓢(E, ℂ) => π (homogeneousSchwartzEmbedding a k ha ha1 hk f)) := by
  let A := π.comp ((homogeneousSchwartzEmbedding a k ha ha1 hk).restrictScalars ℝ)
  have hd : DenseRange A := hπ.denseRange.comp
    (homogeneousSchwartzEmbedding_dense a k ha ha1 hk) π.continuous
  have hc : IsClosed (Set.range A) := A.range.closed_of_finiteDimensional
  have hr : Set.range A = univ := by
    rw [← hc.closure_eq, hd.closure_range]
  exact Set.range_eq_univ.mp hr

theorem exists_homogeneousSchwartz_frame (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (π : HomogeneousY a k →L[ℝ] F) (hπ : Function.Surjective π) :
    ∃ B : F →ₗ[ℝ] 𝓢(E, ℂ), ∀ v,
      π (homogeneousSchwartzEmbedding a k ha ha1 hk (B v)) = v := by
  let A := π.comp ((homogeneousSchwartzEmbedding a k ha ha1 hk).restrictScalars ℝ)
  obtain ⟨B, hB⟩ := A.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (homogeneousSchwartz_coordinates_surjective a k ha ha1 hk π hπ))
  refine ⟨B, fun v => ?_⟩
  exact congrArg (fun L : F →ₗ[ℝ] F => L v) hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weak subsequences in the actual homogeneous Hilbert space

Sequential Banach–Alaoglu and the real Riesz representation theorem apply
to the weighted Fourier L² completion. This prepares the quantitative local
observation form of the compact-error estimates.
-/

open Filter Topology Set
open scoped ENNReal

namespace DefocusingNLS

theorem homogeneousY_weak_subsequence (a k M : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (u : ℕ → HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : HomogeneousY a k, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ v)) := by
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (homogeneousFourierMeasure a k) := inferInstance
  let : SecondCountableTopology (HomogeneousY a k) := inferInstance
  let R := InnerProductSpace.toDual ℝ (HomogeneousY a k)
  let w : ℕ → WeakDual ℝ (HomogeneousY a k) := fun n => (R (u n)).toWeakDual
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    change R (u n) ∈ Metric.closedBall 0 M
    simpa only [Metric.mem_closedBall, dist_zero_right, R.norm_map] using hu n
  obtain ⟨v', hv', φ, hφ, ht⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (HomogeneousY a k) 0 M) hw
  let v := R.symm v'.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖R.symm v'.toStrongDual‖ ≤ M
    rw [R.symm.norm_map]
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hv'
  refine ⟨v, hv, φ, hφ, fun ℓ => ?_⟩
  have hreal (L : HomogeneousY a k →L[ℝ] ℝ) :
      Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
    let x := R.symm L
    have hn (n : ℕ) : w (φ n) x = L (u (φ n)) := by
      change inner ℝ (u (φ n)) x = L (u (φ n))
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hvx : v' x = L v := by
      have he : R v = v'.toStrongDual := R.apply_symm_apply _
      change v'.toStrongDual x = L v
      rw [← he]
      change inner ℝ v x = L v
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have h := (WeakDual.eval_continuous x).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, hn, hvx] using h
  have hre := hreal (Complex.reCLM.comp ℓ)
  have him := hreal (Complex.imCLM.comp ℓ)
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Complex.re_add_im] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLocalConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local uniform convergence of the actual expanding-torus functions

Once the radii diverge, a cutoff that equals one near the origin disappears
from every fixed physical ball.  The weak localization limit then gives
uniform convergence of the original torus functions on that ball.
-/

open Filter Topology Set
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem eventually_expandingCutoff_one (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (hLinf : Tendsto L atTop atTop) (χ : 𝓢(E, ℂ)) (ρ R : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1) :
    ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R → χ ((L n)⁻¹ • y) = 1 := by
  filter_upwards [hLinf.eventually (eventually_ge_atTop (R / ρ))] with n hn y hy
  apply hχ
  have hLp : 0 < L n := by linarith [hL n]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hLp)]
  calc
    (L n)⁻¹ * ‖y‖ ≤ (L n)⁻¹ * R := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hLp.le)
    _ = R / L n := by ring
    _ ≤ ρ := (div_le_iff₀ hLp).mpr (by
      have hb := (div_le_iff₀ hρ).mp hn
      nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalWeakLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical convergence determines weak convergence in Y -/

open Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousY_weak_of_physical_limit (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : ℕ → HomogeneousY a k) (v : HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M)
    (hp : ∀ y : E, Tendsto (fun n => homogeneousPhysicalCLM a k ha ha1 hk (u n) y)
      atTop (𝓝 (homogeneousPhysicalCLM a k ha ha1 hk v y)))
    (ℓ : HomogeneousY a k →L[ℝ] ℂ) :
    Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)) := by
  apply (isCompact_closedBall (0 : ℂ) (‖ℓ‖ * M)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [] with n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ℓ.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg ℓ))
  · intro z _ hz
    obtain ⟨σ, hσ, hσz⟩ := hz.tendsto_subseq
    obtain ⟨w, _, φ, hφ, hw⟩ := homogeneousY_weak_subsequence a k M ha1 hk
      (u ∘ σ) (fun n => hu (σ n))
    have he : w = v := by
      apply homogeneousPhysicalCLM_injective a k ha ha1 hk
      ext y
      have h₁ := hw ((homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ)
      have h₂ := (hp y).comp (hσ.comp hφ).tendsto_atTop
      exact tendsto_nhds_unique h₁ h₂
    have h₁ := hσz.comp hφ.tendsto_atTop
    have h₂ := hw ℓ
    rw [he] at h₂
    exact tendsto_nhds_unique h₁ h₂

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_WeakLinearCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linear coordinates of a weak limit -/

open Filter Topology

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem tendsto_finite_coordinates_of_weak [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) (u : ℕ → E) (v : E)
    (hweak : ∀ ℓ : E →L[ℝ] ℂ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    Tendsto (fun n => A (u n)) atTop (𝓝 (A v)) := by
  let e := (Module.finBasis ℝ F).equivFunL
  have hc : Tendsto (fun n => e (A (u n))) atTop (𝓝 (e (A v))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    let d : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp A)
    have h := (Complex.continuous_re.tendsto _).comp (hweak (Complex.ofRealCLM.comp d))
    change Tendsto (fun n => Complex.re ((Complex.ofRealCLM.comp d) (u n))) atTop
      (𝓝 (Complex.re ((Complex.ofRealCLM.comp d) v))) at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, d, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe] using h
  have h := e.symm.continuous.continuousAt.tendsto.comp hc
  change Tendsto (fun n => e.symm (e (A (u n)))) atTop (𝓝 (e.symm (e (A v)))) at h
  simpa only [e.symm_apply_apply] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzLocalizationLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite coordinates of a fixed sampled Schwartz function -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzSample_localized_weak_limit (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ ψ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (ℓ : HomogeneousY a k →L[ℝ] ℂ) :
    Tendsto (fun n => ℓ (homogeneousLocalizationCLM a k (L n) ha ha1 hk (hL n) χ
      (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel ψ))))
      atTop (𝓝 (ℓ (homogeneousSchwartzEmbedding a k ha ha1 hk ψ))) := by
  obtain ⟨C, hC, hb⟩ := exists_schwartzTorusSample_norm_bound a k ha1 hk (radianFourierKernel ψ)
  obtain ⟨D, hD, hJ⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  apply homogeneousY_weak_of_physical_limit a k (D * C) ha ha1 hk
    (hu := fun n => (hJ _ (hL n) _).trans (mul_le_mul_of_nonneg_left (hb _ (hL n)) hD))
  intro y
  rw [homogeneousPhysicalCLM_Schwartz]
  have hp := tendsto_schwartz_periodization ψ y L hL hLinf
  apply hp.congr'
  filter_upwards [eventually_expandingCutoff_one L hL hLinf χ ρ ‖y‖ hρ hχ] with n hn
  change (∑' m : frequencyLattice, ψ (y + (2 * Real.pi * L n) • (m : E))) =
    homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousLocalizationCLM a k (L n) ha ha1 hk (hL n) χ
        (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel ψ))) y
  rw [homogeneousLocalization_physical, expandingPhysicalLocalization,
    hn y le_rfl, one_mul, schwartzTorusSample_physical a k (L n) ha ha1 hk (hL n)]

theorem schwartzSample_finite_coordinate_limit {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ ψ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (π : HomogeneousY a k →L[ℝ] F) :
    Tendsto (fun n => π (homogeneousLocalizationCLM a k (L n) ha ha1 hk (hL n) χ
      (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel ψ))))
      atTop (𝓝 (π (homogeneousSchwartzEmbedding a k ha ha1 hk ψ))) := by
  exact tendsto_finite_coordinates_of_weak π _ _
    (schwartzSample_localized_weak_limit a k ha ha1 hk χ ψ ρ hρ hχ L hL hLinf)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteOperatorConvergence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise convergence of operators with finite-dimensional domain -/

open Filter Topology

namespace DefocusingNLS

theorem tendsto_finite_domain_operator_of_basis {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Fintype ι] (b : Module.Basis ι ℝ E)
    (A : ℕ → E →L[ℝ] F) (B : E →L[ℝ] F)
    (h : ∀ i, Tendsto (fun n => A n (b i)) atTop (𝓝 (B (b i)))) :
    Tendsto A atTop (𝓝 B) := by
  classical
  obtain ⟨C, hC, hbound⟩ := b.exists_opNorm_le (F := F)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply (tendsto_order.2 ⟨?_, ?_⟩)
  · intro ε hε
    exact Filter.Eventually.of_forall (fun n => hε.trans_le (norm_nonneg _))
  · intro ε hε
    have he : 0 < ε / (2 * C) := div_pos hε (by positivity)
    have hh : ∀ᶠ n in atTop, ∀ i, ‖A n (b i) - B (b i)‖ < ε / (2 * C) := by
      apply eventually_all.mpr
      intro i
      exact (tendsto_iff_norm_sub_tendsto_zero.mp (h i)).eventually
        (eventually_lt_nhds he)
    filter_upwards [hh] with n hn
    have hb : ‖A n - B‖ ≤ C * (ε / (2 * C)) :=
      hbound he.le (fun i => (hn i).le)
    have hc : C * (ε / (2 * C)) = ε / 2 := by field_simp
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_SampledSchwartzFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem sampledSchwartzFrame_basis (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (B : F →ₗ[ℝ] 𝓢(E, ℂ)) (L : Radius) (i : Fin (Module.finrank ℝ F)) :
    sampledSchwartzFrame a k ha1 hk B L ((Module.finBasis ℝ F) i) =
      schwartzTorusSample a k L.1 ha1 hk L.2
        (radianFourierKernel (B ((Module.finBasis ℝ F) i))) := by
  exact (Module.finBasis ℝ F).constr_basis ℝ _ i

theorem sampledSchwartzFrame_uniform_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (B : F →ₗ[ℝ] 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Radius, ‖sampledSchwartzFrame a k ha1 hk B L‖ ≤ C := by
  classical
  let b := Module.finBasis ℝ F
  choose C hC hb using fun i => exists_schwartzTorusSample_norm_bound a k ha1 hk
    (radianFourierKernel (B (b i)))
  obtain ⟨D, hD, hDb⟩ := b.exists_opNorm_le (F := FourierL2)
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨D * ∑ i, C i, mul_nonneg hD.le hsum, fun L => hDb hsum (fun i => ?_)⟩
  rw [sampledSchwartzFrame_basis]
  exact (hb i L.1 L.2).trans (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))

theorem sampledSchwartzFrame_coordinate_limit (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (π : HomogeneousY a k →L[ℝ] F) (B : F →ₗ[ℝ] 𝓢(E, ℂ))
    (hB : ∀ v, π (homogeneousSchwartzEmbedding a k ha ha1 hk (B v)) = v)
    (L : ℕ → Radius) (hLinf : Tendsto (fun n => (L n).1) atTop atTop) :
    Tendsto (fun n => (expandingCoordinates a k ha ha1 hk χ π (L n)).comp
      (sampledSchwartzFrame a k ha1 hk B (L n))) atTop
      (𝓝 (ContinuousLinearMap.id ℝ F)) := by
  apply tendsto_finite_domain_operator_of_basis (Module.finBasis ℝ F)
  intro i
  have h := schwartzSample_finite_coordinate_limit a k ha ha1 hk χ
    (B ((Module.finBasis ℝ F) i)) ρ hρ hχ (fun n => (L n).1)
    (fun n => (L n).2) hLinf π
  rw [hB] at h
  simpa only [ContinuousLinearMap.comp_apply, sampledSchwartzFrame_basis,
    expandingCoordinates_apply, ContinuousLinearMap.id_apply] using h

theorem sampledSchwartzFrame_coordinate_approximation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (π : HomogeneousY a k →L[ℝ] F) (B : F →ₗ[ℝ] 𝓢(E, ℂ))
    (hB : ∀ v, π (homogeneousSchwartzEmbedding a k ha ha1 hk (B v)) = v) :
    ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
      ‖(expandingCoordinates a k ha ha1 hk χ π L).comp
        (sampledSchwartzFrame a k ha1 hk B L) - ContinuousLinearMap.id ℝ F‖ < ε := by
  classical
  intro ε hε
  by_contra hn
  push Not at hn
  choose L hL hbad using fun n : ℕ => hn (n : ℝ)
  have hLinf : Tendsto (fun n => (L n).1) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  have h := tendsto_iff_norm_sub_tendsto_zero.mp
    (sampledSchwartzFrame_coordinate_limit a k ha ha1 hk χ ρ hρ hχ π B hB L hLinf)
  obtain ⟨n, hn⟩ := (h.eventually (eventually_lt_nhds hε)).exists
  exact (not_lt_of_ge (hbad n)) hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ContinuousSampledFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous sampled frames and their finite coordinate matrices -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

attribute [local irreducible] sampledSchwartzFrame expandingCoordinates homogeneousLocalizationCLM

theorem continuous_sampledSchwartzFrame (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (B : F →ₗ[ℝ] 𝓢(E, ℂ)) : Continuous (sampledSchwartzFrame a k ha1 hk B) := by
  classical
  apply continuous_clm_apply.mpr
  intro v
  have he (L : Radius) : sampledSchwartzFrame a k ha1 hk B L v =
      ∑ i, (Module.finBasis ℝ F).repr v i •
        schwartzTorusSample a k L.1 ha1 hk L.2
          (radianFourierKernel (B ((Module.finBasis ℝ F) i))) := by
    conv_lhs => rw [← (Module.finBasis ℝ F).sum_repr v]
    simp only [map_sum, map_smul, sampledSchwartzFrame_basis]
  simp_rw [he]
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_const : Continuous (fun _ : Radius => (Module.finBasis ℝ F).repr v i)).smul
      (continuous_schwartzTorusSample a k ha1 hk _))

theorem continuous_sampledSchwartzFrame_coordinates (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (π : HomogeneousY a k →L[ℝ] F) (B : F →ₗ[ℝ] 𝓢(E, ℂ)) :
    Continuous (fun L : Radius => (expandingCoordinates a k ha ha1 hk χ π L).comp
      (sampledSchwartzFrame a k ha1 hk B L)) := by
  apply continuous_clm_apply.mpr
  intro v
  have hv : Continuous (fun L : Radius => sampledSchwartzFrame a k ha1 hk B L v) :=
    (continuous_sampledSchwartzFrame a k ha1 hk B).clm_apply continuous_const
  exact (continuous_expandingCoordinates_apply a k ha ha1 hk χ π).comp
    (continuous_id.prodMk hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphReconstruction
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem stableFrameProjection_coordinate (ζ : F →L[ℝ] E) (π : E →L[ℝ] F)
    (hπζ : ∀ u, π (ζ u) = u) (x : E) : π (stableFrameProjection ζ π x) = 0 := by
  change π (x - ζ (π x)) = 0
  rw [map_sub, hπζ, sub_self]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_StableGraphFrameBounds
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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

theorem stableNormalized_rightInverse (K : ℝ) (hK : K ≠ 0)
    (ζ : F →L[ℝ] E) (π : E →L[ℝ] F) (hπζ : ∀ v, π (ζ v) = v) (v : F) :
    stableNormalizedCoordinate K π (stableNormalizedFrame K ζ v) = v := by
  simp only [stableNormalizedCoordinate, stableNormalizedFrame, smul_apply,
    map_smul, hπζ, smul_smul, inv_mul_cancel₀ hK, one_smul]

theorem stableNormalized_projection (K : ℝ) (hK : K ≠ 0)
    (ζ : F →L[ℝ] E) (π : E →L[ℝ] F) :
    stableFrameProjection (stableNormalizedFrame K ζ) (stableNormalizedCoordinate K π) =
      stableFrameProjection ζ π := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [stableFrameProjection, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, stableNormalizedFrame, stableNormalizedCoordinate,
    smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hK, one_smul]

theorem stableNormalizedFrame_norm_le (K C : ℝ) (hK : 0 < K)
    (ζ : F →L[ℝ] E) (hζ : ‖ζ‖ ≤ C) : ‖stableNormalizedFrame K ζ‖ ≤ C / K := by
  rw [stableNormalizedFrame, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hK), div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left hζ (inv_pos.mpr hK).le).trans_eq (mul_comm _ _)

theorem stableNormalizedCoordinate_norm_le (K C : ℝ) (hK : 0 ≤ K)
    (π : E →L[ℝ] F) (hπ : ‖π‖ ≤ C) : ‖stableNormalizedCoordinate K π‖ ≤ K * C := by
  rw [stableNormalizedCoordinate, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left hπ hK

theorem stableNormalized_defect (K : ℝ) (π₀ π₁ : E →L[ℝ] F)
    (A : E →L[ℝ] E) (D : F →L[ℝ] F) :
    (stableNormalizedCoordinate K π₁).comp A - D.comp (stableNormalizedCoordinate K π₀) =
      K • (π₁.comp A - D.comp π₀) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [stableNormalizedCoordinate, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_smul, smul_sub]

theorem stableNormalized_defect_norm_le (K τ : ℝ) (hK : 0 ≤ K)
    (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E) (D : F →L[ℝ] F)
    (he : ‖π₁.comp A - D.comp π₀‖ ≤ τ) :
    ‖(stableNormalizedCoordinate K π₁).comp A -
      D.comp (stableNormalizedCoordinate K π₀)‖ ≤ K * τ := by
  rw [stableNormalized_defect, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left he hK

theorem stableProjectedBlock_norm_le (ζ₀ ζ₁ : F →L[ℝ] E)
    (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E)
    (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hπζ : ∀ v, π₀ (ζ₀ v) = v) (hP : ‖stableFrameProjection ζ₀ π₀‖ ≤ C)
    (hstable : ∀ v, π₀ v = 0 → ‖stableFrameProjection ζ₁ π₁ (A v)‖ ≤ c * ‖v‖) :
    ‖stableProjectedBlock ζ₀ ζ₁ π₀ π₁ A‖ ≤ c * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc hC)
  intro v
  calc
    _ ≤ c * ‖stableFrameProjection ζ₀ π₀ v‖ :=
      hstable _ (stableFrameProjection_coordinate ζ₀ π₀ hπζ v)
    _ ≤ c * (C * ‖v‖) := mul_le_mul_of_nonneg_left
      (((stableFrameProjection ζ₀ π₀).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hP (norm_nonneg v))) hc
    _ = (c * C) * ‖v‖ := by ring

theorem stableMixedBlock_norm_le (ζ₀ ζ₁ : F →L[ℝ] E)
    (π₁ : E →L[ℝ] F) (A : E →L[ℝ] E)
    (Cₚ Cₐ Cζ : ℝ) (hCₚ : 0 ≤ Cₚ) (hCₐ : 0 ≤ Cₐ) (hCζ : 0 ≤ Cζ)
    (hP : ‖stableFrameProjection ζ₁ π₁‖ ≤ Cₚ) (hA : ‖A‖ ≤ Cₐ) (hζ : ‖ζ₀‖ ≤ Cζ) :
    ‖stableMixedBlock ζ₀ ζ₁ π₁ A‖ ≤ Cₚ * Cₐ * Cζ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCₚ hCₐ) hCζ)
  intro v
  calc
    _ ≤ ‖stableFrameProjection ζ₁ π₁‖ * ‖A (ζ₀ v)‖ :=
      (stableFrameProjection ζ₁ π₁).le_opNorm _
    _ ≤ Cₚ * (Cₐ * (Cζ * ‖v‖)) := by
      apply mul_le_mul hP _ (norm_nonneg _) hCₚ
      exact (A.le_opNorm _).trans (mul_le_mul hA
        ((ζ₀.le_opNorm v).trans (mul_le_mul_of_nonneg_right hζ (norm_nonneg v)))
          (norm_nonneg _) hCₐ)
    _ = (Cₚ * Cₐ * Cζ) * ‖v‖ := by ring

theorem stableNormalized_mixed_norm_le (K Cₚ Cₐ Cζ : ℝ)
    (hK : 0 < K) (hCₚ : 0 ≤ Cₚ) (hCₐ : 0 ≤ Cₐ) (hCζ : 0 ≤ Cζ)
    (hlarge : 16 * (Cₚ * Cₐ * Cζ) ≤ K)
    (ζ₀ ζ₁ : F →L[ℝ] E) (π₁ : E →L[ℝ] F) (A : E →L[ℝ] E)
    (hP : ‖stableFrameProjection ζ₁ π₁‖ ≤ Cₚ) (hA : ‖A‖ ≤ Cₐ) (hζ : ‖ζ₀‖ ≤ Cζ) :
    ‖stableMixedBlock (stableNormalizedFrame K ζ₀) (stableNormalizedFrame K ζ₁)
      (stableNormalizedCoordinate K π₁) A‖ ≤ 1 / 16 := by
  have hP' : ‖stableFrameProjection (stableNormalizedFrame K ζ₁)
      (stableNormalizedCoordinate K π₁)‖ ≤ Cₚ := by
    rw [stableNormalized_projection K hK.ne']
    exact hP
  apply (stableMixedBlock_norm_le _ _ _ _ Cₚ Cₐ (Cζ / K) hCₚ hCₐ
    (div_nonneg hCζ hK.le) hP' hA (stableNormalizedFrame_norm_le K Cζ hK ζ₀ hζ)).trans
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hK).mpr
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_KernelOperatorBound
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Turning a unit-ball kernel estimate into a stable block estimate -/

namespace DefocusingNLS

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem linear_kernel_bound_of_unit_ball (A : E →L[ℝ] G) (π : E →L[ℝ] F)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v, ‖v‖ ≤ 1 → π v = 0 → ‖A v‖ ≤ c) :
    ∀ v, π v = 0 → ‖A v‖ ≤ c * ‖v‖ := by
  let B := A.comp π.ker.subtypeL
  have hB : ‖B‖ ≤ c := ContinuousLinearMap.opNorm_le_of_unit_norm hc (fun v hv =>
    h v (le_of_eq hv) v.property)
  intro v hv
  exact (B.le_opNorm ⟨v, hv⟩).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg v))

theorem stableProjectedBlock_of_kernel_bound
    (ζ₀ ζ₁ : F →L[ℝ] E) (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E)
    (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hπζ : ∀ v, π₀ (ζ₀ v) = v)
    (hP₀ : ‖stableFrameProjection ζ₀ π₀‖ ≤ C)
    (hP₁ : ‖stableFrameProjection ζ₁ π₁‖ ≤ C)
    (hstable : ∀ v, ‖v‖ ≤ 1 → π₀ v = 0 → ‖A v‖ ≤ c) :
    ‖stableProjectedBlock ζ₀ ζ₁ π₀ π₁ A‖ ≤ C * c * C := by
  apply stableProjectedBlock_norm_le ζ₀ ζ₁ π₀ π₁ A (C * c) C
    (mul_nonneg hC hc) hC hπζ hP₀
  intro v hv
  calc
    _ ≤ C * ‖A v‖ := ((stableFrameProjection ζ₁ π₁).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hP₁ (norm_nonneg _))
    _ ≤ C * (c * ‖v‖) := mul_le_mul_of_nonneg_left
      (linear_kernel_bound_of_unit_ball A π₀ c hc hstable v hv) hC
    _ = _ := (mul_assoc _ _ _).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_NearIdentityInverse
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A bounded inverse for a coordinate matrix close to the identity -/

namespace DefocusingNLS

theorem exists_nearIdentity_inverse {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : F →L[ℝ] F) (hA : ‖A - ContinuousLinearMap.id ℝ F‖ < 1 / 2) :
    ∃ D : F →L[ℝ] F, D.comp A = ContinuousLinearMap.id ℝ F ∧
      A.comp D = ContinuousLinearMap.id ℝ F ∧ ‖D‖ ≤ 2 := by
  have hsmall : ‖(1 : F →L[ℝ] F) - A‖ < 1 := by
    rw [norm_sub_rev]
    exact hA.trans (by norm_num)
  let U := Units.oneSub ((1 : F →L[ℝ] F) - A) hsmall
  have hU : (U : F →L[ℝ] F) = A := by
    simp only [U, Units.val_oneSub, sub_sub_cancel]
  let D : F →L[ℝ] F := ↑U⁻¹
  have hDA : D.comp A = ContinuousLinearMap.id ℝ F := by
    change U.inv * A = 1
    rw [← hU]
    exact U.inv_val
  have hAD : A.comp D = ContinuousLinearMap.id ℝ F := by
    change A * U.inv = 1
    rw [← hU]
    exact U.val_inv
  refine ⟨D, hDA, hAD, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun v => ?_)⟩
  have he : A (D v) = v := congrArg (fun T : F →L[ℝ] F => T v) hAD
  have hd : ((1 : F →L[ℝ] F) - A) (D v) = D v - v := by
    simp only [sub_apply, one_apply_eq_self, he]
  have hb := ((1 : F →L[ℝ] F) - A).le_opNorm (D v)
  rw [hd] at hb
  have hnorm : ‖(1 : F →L[ℝ] F) - A‖ = ‖A - ContinuousLinearMap.id ℝ F‖ :=
    norm_sub_rev _ _
  rw [hnorm] at hb
  have hmul := mul_le_mul_of_nonneg_right hA.le (norm_nonneg (D v))
  have ht := norm_add_le (D v - v) v
  rw [sub_add_cancel] at ht
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFrameNormalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One frame scale controls every mixed endpoint block -/

namespace DefocusingNLS

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem stableNormalized_projectedBlock (K : ℝ) (hK : K ≠ 0)
    (ζ₀ ζ₁ : F →L[ℝ] E) (π₀ π₁ : E →L[ℝ] F) (A : E →L[ℝ] E) :
    stableProjectedBlock (stableNormalizedFrame K ζ₀) (stableNormalizedFrame K ζ₁)
      (stableNormalizedCoordinate K π₀) (stableNormalizedCoordinate K π₁) A =
      stableProjectedBlock ζ₀ ζ₁ π₀ π₁ A := by
  unfold stableProjectedBlock
  rw [stableNormalized_projection K hK, stableNormalized_projection K hK]

theorem exists_uniform_frame_scale (CP CA Cζ : ℝ)
    (hCP : 0 ≤ CP) (hCA : 0 ≤ CA) (hCζ : 0 ≤ Cζ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ζ₀ ζ₁ : F →L[ℝ] E) (π₁ : E →L[ℝ] F) (A : E →L[ℝ] E),
      ‖stableFrameProjection ζ₁ π₁‖ ≤ CP → ‖A‖ ≤ CA → ‖ζ₀‖ ≤ Cζ →
      ‖stableNormalizedFrame K ζ₀‖ ≤ 1 ∧
        ‖stableMixedBlock (stableNormalizedFrame K ζ₀) (stableNormalizedFrame K ζ₁)
          (stableNormalizedCoordinate K π₁) A‖ ≤ 1 / 16 := by
  let K := 1 + Cζ + 16 * (CP * CA * Cζ)
  have hp : 0 ≤ CP * CA * Cζ := mul_nonneg (mul_nonneg hCP hCA) hCζ
  have hK : 0 < K := by dsimp [K] <;> positivity
  have hCK : Cζ ≤ K := by dsimp [K] <;> linarith
  have hlarge : 16 * (CP * CA * Cζ) ≤ K := by dsimp [K] <;> linarith
  refine ⟨K, hK, ?_⟩
  intro ζ₀ ζ₁ π₁ A hP hA hζ
  refine ⟨(stableNormalizedFrame_norm_le K Cζ hK ζ₀ hζ).trans ?_, ?_⟩
  · exact (div_le_one hK).mpr hCK
  · exact stableNormalized_mixed_norm_le K CP CA Cζ hK hCP hCA hCζ hlarge
      ζ₀ ζ₁ π₁ A hP hA hζ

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

theorem torusEndpointRadius_ge (T : ℝ≥0) (L : Radius) : L.1 ≤ (torusEndpointRadius T L).1 :=
  expandingRadius_ge L.1 T L.2 T.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusFrame
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous, uniformly bounded corrected torus frames -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem nearIdentity_ringInverse (A : F →L[ℝ] F)
    (hA : ‖A - ContinuousLinearMap.id ℝ F‖ < 1 / 2) :
    IsUnit A ∧ A.comp (Ring.inverse A) = ContinuousLinearMap.id ℝ F ∧
      (Ring.inverse A).comp A = ContinuousLinearMap.id ℝ F ∧ ‖Ring.inverse A‖ ≤ 2 := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨D, hDA, hAD, hD⟩ := exists_nearIdentity_inverse A hA
  let U : (F →L[ℝ] F)ˣ := ⟨A, D, hAD, hDA⟩
  have hi : Ring.inverse A = D := Ring.inverse_unit U
  exact ⟨⟨U, rfl⟩, hi ▸ hAD, hi ▸ hDA, hi ▸ hD⟩

theorem exists_continuous_boundedTorusFrame
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (π : HomogeneousY a k →L[ℝ] F) (hπ : Function.Surjective π) :
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℝ, ∃ ζ : Radius → F →L[ℝ] FourierL2,
      ContinuousOn ζ {L : Radius | L₀ ≤ L.1} ∧
      ∀ L : Radius, L₀ ≤ L.1 →
        (expandingCoordinates a k ha ha1 hk χ π L).comp (ζ L) =
          ContinuousLinearMap.id ℝ F ∧
        ‖ζ L‖ ≤ C ∧
        ‖stableFrameProjection (ζ L) (expandingCoordinates a k ha ha1 hk χ π L)‖ ≤ C := by
  classical
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨B, hB⟩ := exists_homogeneousSchwartz_frame a k ha ha1 hk π hπ
  obtain ⟨CB, hCB, hbound⟩ := sampledSchwartzFrame_uniform_bound a k ha1 hk B
  obtain ⟨L₀, hL₀⟩ := sampledSchwartzFrame_coordinate_approximation a k ha ha1 hk
    χ ρ hρ hχ π B hB (1 / 2) (by norm_num)
  let A := fun L : Radius => (expandingCoordinates a k ha ha1 hk χ π L).comp
    (sampledSchwartzFrame a k ha1 hk B L)
  have hA : Continuous A := continuous_sampledSchwartzFrame_coordinates a k ha ha1 hk χ π B
  have hAi (L : Radius) (hL : L₀ ≤ L.1) := nearIdentity_ringInverse (A L) (hL₀ L hL)
  let ζ := fun L : Radius => (sampledSchwartzFrame a k ha1 hk B L).comp (Ring.inverse (A L))
  have hζc : ContinuousOn ζ {L : Radius | L₀ ≤ L.1} := by
    intro L hL
    obtain ⟨U, hU⟩ := (hAi L hL).1
    have hi : ContinuousAt (fun R => Ring.inverse (A R)) L := by
      exact (hU ▸ NormedRing.inverse_continuousAt U).comp hA.continuousAt
    exact (((continuous_sampledSchwartzFrame a k ha1 hk B).continuousAt).clm_comp hi).continuousWithinAt
  have hζb (L : Radius) (hL : L₀ ≤ L.1) : ‖ζ L‖ ≤ CB * 2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hbound L) (hAi L hL).2.2.2 (norm_nonneg _) hCB)
  obtain ⟨CJ, hCJ, hJ⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  let CP := ‖π‖ * CJ
  have hCP : 0 ≤ CP := mul_nonneg (norm_nonneg _) hCJ
  let C := 1 + CB * 2 + CB * 2 * CP
  refine ⟨C, by dsimp [C] <;> positivity, L₀, ζ, hζc, ?_⟩
  intro L hL
  refine ⟨?_, (hζb L hL).trans (by
    have hp : 0 ≤ CB * 2 * CP := by positivity
    dsimp [C]
    linarith), ?_⟩
  · dsimp only [ζ]
    rw [← ContinuousLinearMap.comp_assoc]
    exact (hAi L hL).2.1
  · have hp : ‖expandingCoordinates a k ha ha1 hk χ π L‖ ≤ CP :=
      expandingCoordinates_norm_le a k CJ ha ha1 hk hCJ χ π hJ L
    calc
      _ ≤ ‖ContinuousLinearMap.id ℝ FourierL2‖ +
          ‖(ζ L).comp (expandingCoordinates a k ha ha1 hk χ π L)‖ := norm_sub_le _ _
      _ ≤ 1 + CB * 2 * CP := add_le_add ContinuousLinearMap.norm_id_le
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hζb L hL) hp (norm_nonneg _) (by positivity)))
      _ ≤ C := by dsimp [C] <;> linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusCoordinateData
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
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

theorem continuous_torusCoordinateData_of_frames (T : ℝ≥0) (A : Radius → FourierL2 →L[ℝ] FourierL2)
    (ζ : Radius → F →L[ℝ] FourierL2) (π : Radius → FourierL2 →L[ℝ] F)
    (D R : F →L[ℝ] F) (hinv : ∀ v, D (R v) = v) (hR : ‖R‖ ≤ 1)
    (L₀ C Cπ CA : ℝ) (hC : 0 ≤ C) (hCπ : 0 ≤ Cπ) (hCA : 0 ≤ CA)
    (hframe : ∀ L : Radius, L₀ ≤ L.1 →
      (∀ v, π L (ζ L v) = v) ∧ ‖ζ L‖ ≤ C ∧ ‖π L‖ ≤ Cπ ∧
      ‖stableFrameProjection (ζ L) (π L)‖ ≤ C)
    (hstable : ∀ L : Radius, L₀ ≤ L.1 →
      ‖stableProjectedBlock (ζ L) (ζ (torusEndpointRadius T L))
        (π L) (π (torusEndpointRadius T L)) (A L)‖ ≤ 1 / 8)
    (hA : ∀ L : Radius, ‖A L‖ ≤ CA)
    (hdefect : ∀ ε : ℝ, 0 < ε → ∃ Lε : ℝ, ∀ L : Radius, Lε ≤ L.1 →
      ‖(π (torusEndpointRadius T L)).comp (A L) - D.comp (π L)‖ ≤ ε)
    (hζc : ContinuousOn ζ {L : Radius | L₀ ≤ L.1})
    (hπc : Continuous (fun p : Radius × FourierL2 => π p.1 p.2)) :
    HasContinuousTorusCoordinateData (F := F) T A π := by
  obtain ⟨K, hK, hscale⟩ := exists_uniform_frame_scale (E := FourierL2) (F := F) C CA C hC hCA hC
  let ζ' := fun L => stableNormalizedFrame K (ζ L)
  let B := 1 + C + K * Cπ
  have hB : 0 < B := by dsimp [B] <;> positivity
  refine ⟨K, hK, B, hB, L₀, ζ', D, R, hinv, hR, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL v
    exact stableNormalized_rightInverse K hK.ne' (ζ L) (π L) (hframe L hL).1 v
  · intro L hL
    have hLR := hL.trans (torusEndpointRadius_ge T L)
    obtain ⟨_, hζ, hπ, hP⟩ := hframe L hL
    obtain ⟨_, _, _, hPR⟩ := hframe (torusEndpointRadius T L) hLR
    obtain ⟨hζ', hmixed⟩ := hscale (ζ L) (ζ (torusEndpointRadius T L))
      (π (torusEndpointRadius T L)) (A L) hPR (hA L) hζ
    refine ⟨hζ', ?_, ?_, ?_, hmixed⟩
    · exact (stableNormalizedCoordinate_norm_le K Cπ hK.le (π L) hπ).trans (by dsimp [B] <;> linarith)
    · change ‖stableFrameProjection (stableNormalizedFrame K (ζ L))
        (stableNormalizedCoordinate K (π L))‖ ≤ B
      rw [stableNormalized_projection K hK.ne']
      exact hP.trans (by dsimp [B] <;> nlinarith [mul_nonneg hK.le hCπ])
    · change ‖stableProjectedBlock (stableNormalizedFrame K (ζ L))
        (stableNormalizedFrame K (ζ (torusEndpointRadius T L)))
        (stableNormalizedCoordinate K (π L))
        (stableNormalizedCoordinate K (π (torusEndpointRadius T L))) (A L)‖ ≤ 1 / 8
      rw [stableNormalized_projectedBlock K hK.ne']
      exact hstable L hL
  · intro ε hε
    obtain ⟨Lε, hεL⟩ := hdefect (ε / K) (div_pos hε hK)
    refine ⟨max L₀ Lε, le_max_left _ _, ?_⟩
    intro L hL
    apply (stableNormalized_defect_norm_le K (ε / K) hK.le (π L)
      (π (torusEndpointRadius T L)) (A L) D
      (hεL L ((le_max_right _ _).trans hL))).trans_eq
    exact mul_div_cancel₀ ε hK.ne'

  · change ContinuousOn (fun L => (K⁻¹ : ℝ) • ζ L) {L : Radius | L₀ ≤ L.1}
    exact (continuousOn_const : ContinuousOn (fun _ : Radius => (K⁻¹ : ℝ))
      {L : Radius | L₀ ≤ L.1}).smul hζc
  · change Continuous (fun p : Radius × FourierL2 => (K : ℝ) • π p.1 p.2)
    exact continuous_const.smul hπc


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileEndpoint
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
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

theorem cutoffProfileEndpoint_uniform_bound (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius, ‖cutoffProfileCoefficient a k ha1 hk χ hχ Qp hQp L‖ ≤ Q)
    (T : ℝ≥0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ L : Radius,
      ‖cutoffProfileEndpoint a b k ha ha1 hk m χ hχ Qp hQp Q hQ hqb T L‖ ≤ C := by
  obtain ⟨K, hK, hb⟩ := exists_expandingProfileTrajectory_bound a b k ha ha1 hk m Q hQ
  refine ⟨(K + 1) * Real.exp ((K + 1) * T), by positivity, ?_⟩
  intro L
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  rw [cutoffProfileEndpoint_apply]
  exact ((expandingProfileTrajectory a b k L.1 T ha ha1 hk L.2 T.2 m Q hQ
    (sampledCutoffProfilePath a k L.1 T ha ha1 hk L.2 χ hχ Qp hQp)
    (fun t => hqb (expandingRadiusCurve L.1 T L.2 t)) f).norm_coe_le_norm ⟨T, T.2, le_rfl⟩).trans
      (hb L.1 T L.2 T.2 _ _ f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_DiagonalRealCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real coordinate images inside the diagonal symmetry coordinates -/

namespace DefocusingNLS

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem diagonalRealCoordinates_zero_iff (π : H →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2) (u : H) :
    diagonalRealCoordinates π G hspan hspec u = 0 ↔ π u = 0 := by
  change (symmetryCoordinateEquiv G hspan hspec).symm (π u) = 0 ↔ π u = 0
  exact (symmetryCoordinateEquiv G hspan hspec).symm.map_eq_zero_iff

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_ContinuousTorusCoordinateTransfer
attribute [-simp] _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_zero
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

theorem continuous_torusCoordinateData_of_transfer {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (ρ : ℝ) (hρ : 0 < ρ)
    (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (π : HomogeneousY a k →L[ℝ] F)
    (A : ℝ≥0 → Radius → FourierL2 →L[ℝ] FourierL2)
    (hkernel : ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ T : ℝ≥0, T₀ ≤ T → ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
        ∀ f : FourierL2, ‖f‖ ≤ 1 →
          π (homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f) = 0 → ‖A T L f‖ < β)
    (hcoord : ∀ T, HasContractingTorusCoordinateTransfer a k ha ha1 hk χ π T (A T))
    (hA : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ L, ‖A T L‖ ≤ C) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ T : ℝ≥0, T₀ ≤ T →
      HasContinuousTorusCoordinateData (F := π.range) T (A T)
        (expandingCoordinates a k ha ha1 hk χ π.rangeRestrict) := by
  have hsurj : Function.Surjective π.rangeRestrict := by
    rintro ⟨v, u, hu⟩
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨C, hC, Lf, ζ, hζc, hζ⟩ := exists_continuous_boundedTorusFrame
    a k ha ha1 hk χ ρ hρ hχ π.rangeRestrict hsurj
  obtain ⟨T₀, hT₀, hT⟩ := hkernel ((1 / 8) / (C * C)) (by positivity)
  refine ⟨T₀, hT₀, ?_⟩
  intro T hTT
  obtain ⟨Lk, hLk⟩ := hT T hTT
  obtain ⟨D, R, hDR, hR, hdefect⟩ := hcoord T
  obtain ⟨CA, hCA, hAb⟩ := hA T
  obtain ⟨CJ, hCJ, hJ⟩ := exists_homogeneousLocalization_bound a k ha ha1 hk χ
  let Cπ := ‖π.rangeRestrict‖ * CJ
  have hCπ : 0 ≤ Cπ := mul_nonneg (norm_nonneg π.rangeRestrict) hCJ
  apply continuous_torusCoordinateData_of_frames T (A T) ζ
    (expandingCoordinates a k ha ha1 hk χ π.rangeRestrict) D R hDR hR
    (max Lf Lk) C Cπ CA hC.le hCπ hCA
  · intro L hL
    obtain ⟨he, hz, hp⟩ := hζ L ((le_max_left _ _).trans hL)
    exact ⟨fun v => congrArg (fun B : π.range →L[ℝ] π.range => B v) he, hz,
      expandingCoordinates_norm_le a k CJ ha ha1 hk hCJ χ π.rangeRestrict hJ L, hp⟩
  · intro L hL
    have hLf : Lf ≤ L.1 := (le_max_left _ _).trans hL
    have hLR : Lf ≤ (torusEndpointRadius T L).1 := hLf.trans (torusEndpointRadius_ge T L)
    have hb := stableProjectedBlock_of_kernel_bound (ζ L) (ζ (torusEndpointRadius T L))
      (expandingCoordinates a k ha ha1 hk χ π.rangeRestrict L)
      (expandingCoordinates a k ha ha1 hk χ π.rangeRestrict (torusEndpointRadius T L))
      (A T L) C ((1 / 8) / (C * C)) hC.le (by positivity)
      (fun v => congrArg (fun B : π.range →L[ℝ] π.range => B v) (hζ L hLf).1)
      (hζ L hLf).2.2 (hζ _ hLR).2.2
    have hunit : ∀ f : FourierL2, ‖f‖ ≤ 1 →
        expandingCoordinates a k ha ha1 hk χ π.rangeRestrict L f = 0 →
        ‖A T L f‖ ≤ (1 / 8) / (C * C) := by
      intro f hf hz
      have he : π (homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f) = 0 :=
        congrArg (fun v : π.range => (v : F)) hz
      exact (hLk L ((le_max_right _ _).trans hL) f hf he).le
    apply (hb hunit).trans_eq
    field_simp
  · exact hAb
  · exact hdefect
  · apply hζc.mono
    intro L hL
    exact (le_max_left Lf Lk).trans hL
  · exact continuous_expandingCoordinates_apply a k ha ha1 hk χ π.rangeRestrict

theorem continuous_diagonalCoordinateData_of_transfer {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ))
    (ρ : ℝ) (hρ : 0 < ρ) (hχ : ∀ y : E, ‖y‖ ≤ ρ → χ y = 1)
    (π : HomogeneousY a k →L[ℝ] V) (G : V →L[ℂ] V)
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : V), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (A : ℝ≥0 → Radius → FourierL2 →L[ℝ] FourierL2)
    (hkernel : ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ T : ℝ≥0, T₀ ≤ T → ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
        ∀ f : FourierL2, ‖f‖ ≤ 1 →
          π (homogeneousLocalizationCLM a k L.1 ha ha1 hk L.2 χ f) = 0 → ‖A T L f‖ < β)
    (hcoord : ∀ T, HasContractingTorusCoordinateTransfer a k ha ha1 hk χ
      (diagonalRealCoordinates π G hspan hspec) T (A T))
    (hA : ∀ T, ∃ C : ℝ, 0 ≤ C ∧ ∀ L, ‖A T L‖ ≤ C) :
    HasContinuousDiagonalCoordinateData a k ha ha1 hk π G hspan hspec χ A := by
  let : FiniteDimensional ℝ (SymmetryCoordinates G) :=
    FiniteDimensional.trans ℝ ℂ (SymmetryCoordinates G)
  unfold HasContinuousDiagonalCoordinateData
  apply continuous_torusCoordinateData_of_transfer a k ha ha1 hk χ ρ hρ hχ
    (diagonalRealCoordinates π G hspan hspec) A
  · intro β hβ
    obtain ⟨T₀, hT₀, hT⟩ := hkernel β hβ
    refine ⟨T₀, hT₀, fun T hTT => ?_⟩
    obtain ⟨L₀, hL₀⟩ := hT T hTT
    refine ⟨L₀, fun L hL f hf hz => ?_⟩
    exact hL₀ L hL f hf ((diagonalRealCoordinates_zero_iff π G hspan hspec _).mp hz)
  · exact hcoord
  · exact hA

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffCoordinateLinearData
attribute [-simp] _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual cutoff linear data retaining the diagonal coordinates -/

open scoped SchwartzMap ContDiff NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

attribute [local irreducible] homogeneousStableCoordinates diagonalRealCoordinates
  homogeneousComplexLinearizedStep cutoffProfileEndpoint HasContinuousTorusCoordinateData HasContinuousDiagonalCoordinateData
  homogeneousLocalizationCLM cutoffProfileCoefficient homogeneousPhysicalCLM

theorem cutoffProfile_continuous_coordinate_steps_oai (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 10 < k) (m : ℕ)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Qp : E → ℂ) (hQp : ContDiff ℝ ∞ Qp) (q : HomogeneousY a k)
    (hq : ∀ y, homogeneousPhysicalCLM a k ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) q y = Qp y)
    (Q : ℝ) (hQ : 0 ≤ Q)
    (hqb : ∀ L : Radius,
      ‖cutoffProfileCoefficient a k ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) χ hχ Qp hQp L‖ ≤ Q)
    (P : (HomogeneousY a k × HomogeneousY a k) →L[ℂ] (HomogeneousY a k × HomogeneousY a k))
    [FiniteDimensional ℂ P.range]
    (hcomm : ∀ t, Commute (homogeneousComplexLinearizedStep a b k ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) m q t) P)
    (G : P.range →L[ℂ] P.range)
    (hG : ∀ t, projectionSemigroupRestriction
      (homogeneousComplexLinearizedStep a b k ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) m q) P hcomm t =
        NormedSpace.exp ((t : ℝ) • G))
    (hspan : (⨆ lam : ℂ, Module.End.eigenspace G.toLinearMap lam) = ⊤)
    (hspec : ∀ (lam : ℂ) (v : P.range), v ≠ 0 → G v = lam • v →
      lam = 0 ∨ lam = 1 ∨ lam = 1 / 2)
    (hkernel : ∀ β : ℝ, 0 < β → ∃ T₀ : ℝ, 0 ≤ T₀ ∧
      ∀ T : ℝ≥0, T₀ ≤ T → ∃ L₀ : ℝ, ∀ L : Radius, L₀ ≤ L.1 →
        ∀ f : FourierL2, ‖f‖ ≤ 1 →
          homogeneousStableCoordinates a k ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) P
            (homogeneousLocalizationCLM a k L.1 ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) L.2 χ f) = 0 →
          ‖cutoffProfileEndpoint a b k ha ha1 (show (8 : ℝ) < k from lt_trans (by norm_num) hk) m χ hχ Qp hQp Q hQ hqb T L f‖ < β) :
    HasContinuousDiagonalCoordinateData a k ha ha1
      (show 8 < k from lt_trans (by norm_num) hk)
      (homogeneousStableCoordinates a k ha ha1 (show 8 < k from lt_trans (by norm_num) hk) P)
      G hspan hspec χ
      (cutoffProfileEndpoint a b k ha ha1 (show 8 < k from lt_trans (by norm_num) hk)
        m χ hχ Qp hQp Q hQ hqb) := by
  have hk8 : 8 < k := by linarith
  apply continuous_diagonalCoordinateData_of_transfer a k ha ha1 hk8 χ (1 / 2)
    (by norm_num) hχone (homogeneousStableCoordinates a k ha ha1 hk8 P)
    G hspan hspec
    (cutoffProfileEndpoint a b k ha ha1 hk8 m χ hχ Qp hQp Q hQ hqb) hkernel
  · exact fun T => cutoffProfile_diagonal_coordinate_transfer a b k ha ha1 hk m χ hχ hχzero hχone
      Qp hQp q hq Q hQ hqb P hcomm G hG hspan hspec T
  · exact fun T => cutoffProfileEndpoint_uniform_bound a b k ha ha1 hk8 m χ hχ Qp hQp Q hQ hqb T

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps_oai := @OAI.DefocusingNLS.cutoffProfile_continuous_coordinate_steps_oai
